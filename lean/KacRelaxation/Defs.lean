-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

section

open Set Real MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation

/-- There are n+2 particles. This indexing includes the two-particle system. -/
abbrev Idx (n : ℕ) := Fin (n + 2)

abbrev V := EuclideanSpace ℝ (Fin 3)

abbrev Gas (n : ℕ) := Idx n → V

abbrev Count (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)

abbrev Kernel := ℝ → ℝ

def energy {n : ℕ} {X : Type*} [Norm X] (v : Idx n → X) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

def center {n : ℕ} (x : Gas n) : Gas n :=
  fun i => x i - (Count n)⁻¹ • ∑ j, x j

def gasRadial {n : ℕ} (x : Gas n) : Gas n :=
  fun i => (√(3 * Count n) / √(energy (center x))) • center x i

/-- Uniform shell with zero momentum, by orthogonal projection followed by normalization. -/
def πN (n : ℕ) : Measure (Gas n) :=
  (Measure.pi (fun _ : Idx n => stdGaussian V)).map gasRadial

def angular : Measure V := (stdGaussian V).map (fun v => ‖v‖⁻¹ • v)

def law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (F x))

structure Density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ᵐ x ∂μ, 0 ≤ F x
  mass : ∫ x, F x ∂μ = 1

/-- Symmetry of a density, up to null sets. -/
def Symmetric {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Idx n), ∀ᵐ v ∂μ, F (v ∘ e) = F v

def Bdd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop :=
  ∃ B : ℝ, ∀ᵐ x ∂μ, F x ≤ B

def Capped {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (K : ℝ) : Prop :=
  ∀ᵐ x ∂μ, F x ≤ exp (K * Count n)

def FiniteH {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop :=
  Integrable (fun v => F v * log (F v)) μ

def H {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : ℝ :=
  ∫ v, F v * log (F v) ∂μ

def h {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) : ℝ := H μ F / Count n

def moment {n : ℕ} {X : Type*} [Norm X] [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (k : ℝ) : ℝ :=
  ∫ v, ‖v 0‖ ^ (2 * k) * F v ∂μ

def diss (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then ∞
  else ENNReal.ofReal ((x-y) * (log x - log y))

def post (v w u : V) : V := (1 / 2 : ℝ) • (v + w + ‖v-w‖ • u)

def changePair {n : ℕ} (i j : Idx n) (v : Gas n) (u : V) : Gas n :=
  Function.update (Function.update v i (post (v i) (v j) u)) j (post (v i) (v j) (-u))

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- The angular profile is a function of the cosine. It may take infinite values. -/
abbrev Profile := ℝ → ℝ≥0∞

inductive Model
  | jump (b : Profile)
  | landau

/-- This is fixed before any of the lower bounds' constants are chosen. -/
inductive Data
  | grazing (b₁ θ₀ ν : ℝ)
  | diffusion

def Valid : Data → Prop
  | .grazing m a ν => 0 < m ∧ 0 < a ∧ a ≤ π / 2 ∧ 0 < ν ∧ ν < 2
  | .diffusion => True

def Matches : Data → Model → Prop
  | .grazing m a ν, .jump b => Measurable b ∧
      ∀ θ ∈ Ioc (0 : ℝ) a, ENNReal.ofReal (m * θ ^ (-2 - ν)) ≤ b (cos θ)
  | .diffusion, .landau => True
  | _, _ => False

def Range (d : Data) (γ : ℝ) : Prop :=
  Valid d ∧ γ ≤ 0 ∧ (match d with | .grazing .. => -4 ≤ γ | .diffusion => -3 ≤ γ)

variable {n : ℕ}

def cosine (v ω : V) : ℝ := inner ℝ (‖v‖⁻¹ • v) ω

def weight (γ r : ℝ) : ℝ≥0∞ := (ENNReal.ofReal r) ^ γ

/-- A common speed scale s ≥ 0. On a triple with internal
energy e the coordinates are centered at the mean and s = sqrt(e/9). -/
def jumpPair (b : Profile) (γ s : ℝ) (F : Gas n → ℝ) (i j : Idx n) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ ω, weight γ (s * ‖x i - x j‖) *
    b (cosine (x i - x j) ω) * diss (F x) (F (changePair i j x ω)) ∂angular ∂πN n

def tangent (a v : V) := v - inner ℝ a v • a

/-- Norm squared of the tangential derivative in the unit outgoing direction.
Here u is a smooth ambient extension. -/
def gradSq (u : Gas n → ℝ) (i j : Idx n) (x : Gas n) : ℝ :=
  let z := x i - x j
  let a := ‖z‖⁻¹ • z
  let T := fderiv ℝ (fun ω => u (changePair i j x ω)) a
  ∑ k : Fin 3, (T (tangent a (EuclideanSpace.single k 1))) ^ 2

def angularForm (γ s ε : ℝ) (u : Gas n → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ x,
    ENNReal.ofReal (((s * ‖x i - x j‖)^2 + ε) ^ (γ/2) * gradSq u i j x) ∂πN n

def squareError (u v : Gas n → ℝ) := ∫⁻ x, ENNReal.ofReal ((u x - v x)^2) ∂πN n

/-- Lower semicontinuous relaxation of the smooth form in L². The infimum
over an empty set is infinity. The regularized coefficients are bounded
above and below for fixed positive ε on the compact shell. -/
def closedForm (γ s ε : ℝ) (u : Gas n → ℝ) : ℝ≥0∞ :=
  ⨆ δ : ℝ, ⨆ (_ : 0 < δ), ⨅ v : Gas n → ℝ, ⨅ (_ : ContDiff ℝ (⊤ : ℕ∞) v),
    ⨅ (_ : squareError u v < ENNReal.ofReal δ), angularForm γ s ε v

/-- Unnormalized production. In diffusion take the supremum over ε ∈ (0,1]
after closure. When γ ≤ 0 this is the limit at zero. -/
def raw (m : Model) (γ s : ℝ) (F : Gas n → ℝ) : ℝ≥0∞ :=
  match m with
  | .jump b => (∑ i, ∑ j ∈ Finset.Ioi i, jumpPair b γ s F i j) / 2
  | .landau => 8 * ⨆ ε : ℝ, ⨆ (_ : ε ∈ Ioc (0 : ℝ) 1),
      closedForm γ s ε (fun x => √(F x))

/-- Per-particle normalization. N = n+2. -/
def production (m : Model) (γ : ℝ) (F : Gas n → ℝ) :=
  ENNReal.ofReal (2 / (Count n * (Count n - 1))) * raw m γ 1 F

/-- Both entropy bounds include a finiteness assertion whenever the right
hand side is finite. A density may have infinite entropy. -/
def Three (d : Data) (A B C : ℝ) : Prop :=
  ∀ m, Matches d m → ∀ G : Gas 1 → ℝ, Density (πN 1) G →
    raw m 0 1 G ≠ ∞ → FiniteH (πN 1) G ∧
      H (πN 1) G ≤ A * log (1 + (raw m 0 1 G).toReal) + B ∧
      H (πN 1) G ≤ C * (raw m 0 1 G).toReal

def Rescaled (d : Data) (A B C : ℝ) : Prop :=
  ∀ m, Matches d m → ∀ γ e : ℝ, γ ≤ 0 → 0 < e → ∀ G : Gas 1 → ℝ,
  Density (πN 1) G → let D := raw m γ (√(e/9)) G
  D ≠ ∞ → FiniteH (πN 1) G ∧ H (πN 1) G ≤ C * (2*e)^(|γ|/2) * D.toReal ∧
    H (πN 1) G ≤ A * D.toReal + |γ| * A / 2 * log (2*e+1) + B + A * log 2

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def α (γ : ℝ) := 1 + |γ| / 2

def δ (γ k : ℝ) := α γ / (k-1)

def power (k : ℝ) (v : V) := ‖v‖ ^ (2*k)

def expo (β a : ℝ) (v : V) := exp (a * ‖v‖ ^ β)

def eta (x : ℝ) := x * log x - x + 1

def psi (w : V → ℝ) (x : Gas n) := (∑ i, w (x i)) / Count n

def avg (F : Gas n → ℝ) (w : V → ℝ) := ∫ x, w (x 0) * F x ∂πN n

def weighted (F : Gas n → ℝ) (w : V → ℝ) :=
  (∫ x, eta (F x) * psi w x ∂πN n) / Count n

def uk (F : Gas n → ℝ) (k : ℝ) := weighted F (fun v => 1 + power k v)

def polySize (F : Gas n → ℝ) (k : ℝ) := uk F k + moment (πN n) F k

def expSize (F : Gas n → ℝ) (β a : ℝ) :=
  weighted F (expo β a) + avg F (expo β a)

def high (L : ℝ) (v : V) := if L < ‖v‖^2 then ‖v‖^2 else 0

def bad (L : ℝ) (n : ℕ) := {x : Gas n | 3/2 < psi (high L) x}

def outsideH (L : ℝ) (F : Gas n → ℝ) :=
  (∫ x in bad L n, F x * log (F x) ∂πN n) / Count n

def expFactor (β a : ℝ) := (4 / (a * β * exp 1))^(2/β)

def logLoss (γ β a K W z : ℝ) := (1 + 2/a * log (K * W / z))^((2+|γ|)/β)

def Good (F : Gas n → ℝ) := Density (πN n) F ∧ Symmetric (πN n) F

/-- Proposition 3.2. The logarithmic integral over the bad set is signed. -/
def Master (d : Data) (γ C : ℝ) :=
  ∀ m, Matches d m → ∀ n, 2 ≤ n → ∀ F : Gas n → ℝ, Good F → FiniteH (πN n) F →
    production m γ F ≠ ∞ → ∀ L : ℝ, 48 ≤ L →
    h (πN n) F ≤ outsideH L F + C * L^(α γ) * (production m γ F).toReal +
      C * avg F (high (L/3))

/-- The seven bounds in Theorem 3.3, on the finite production branch.
The loss constants are chosen before the model and particle count.
At zero entropy the optimized right sides are taken to be zero. -/
def Static (d : Data) (γ C c : ℝ) (ck : ℝ → ℝ) (B : ℝ → ℝ → ℝ) :=
  ∀ m, Matches d m → ∀ n, 1 ≤ n → ∀ F : Gas n → ℝ, Good F → FiniteH (πN n) F →
    production m γ F ≠ ∞ →
    let H₀ := h (πN n) F
    let D := (production m γ F).toReal
    (∀ K : ℝ, 0 ≤ K → Capped (πN n) F K →
      (∀ L : ℝ, 48 ≤ L → H₀ ≤ C * L^(α γ) * D + C * (1+K) * avg F (high (L/3))) ∧
      (∀ k : ℝ, 1 < k → ck k * H₀^(1 + δ γ k) /
        ((1+K) * moment (πN n) F k)^(δ γ k) ≤ D) ∧
      (∀ β a : ℝ, β ∈ Ioc (0 : ℝ) 2 → 0 < a → 0 < H₀ →
        c * H₀ / logLoss γ β a (B β a) ((1+K)*avg F (expo β a)) H₀ ≤ D)) ∧
    (∀ k : ℝ, 1 < k →
      (∀ L : ℝ, 48 ≤ L → H₀ ≤ C * L^(α γ) * D +
        C * 3^(k-1) * L^(-(k-1)) * polySize F k) ∧
      ck k * H₀^(1 + δ γ k) / (polySize F k)^(δ γ k) ≤ D) ∧
    (∀ β a : ℝ, β ∈ Ioc (0 : ℝ) 2 → 0 < a →
      (∀ L : ℝ, 48 ≤ L → H₀ ≤ C * L^(α γ) * D +
        C * expFactor β a * exp (-(a/2)*(L/3)^(β/2)) * expSize F β a) ∧
      (0 < H₀ → c * H₀ / logLoss γ β a (B β a) (expSize F β a) H₀ ≤ D))

def Constants (C c : ℝ) (ck : ℝ → ℝ) (B : ℝ → ℝ → ℝ) :=
  1 ≤ C ∧ 0 < c ∧ (∀ k, 1 < k → 0 < ck k) ∧
    (∀ β a, β ∈ Ioc (0 : ℝ) 2 → 0 < a → 1 ≤ B β a)

/-- Corollary 3.4 also forces finite entropy when production is finite. -/
def Unconditional (d : Data) (γ c : ℝ) :=
  ∀ m, Matches d m → ∀ n, 1 ≤ n → ∀ F : Gas n → ℝ, Good F →
    production m γ F ≠ ∞ → FiniteH (πN n) F ∧
    c * Count n ^ (-(α γ)) * h (πN n) F ≤ (production m γ F).toReal

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def gaussian (v : V) : ℝ := (2*π)^(-3/2 : ℝ) * exp (-‖v‖^2/2)

def normed (f : V → ℝ) := Density volume f ∧
  Integrable (fun v => f v • v) ∧ (∫ v, f v • v) = 0 ∧
  (∫ v, ‖v‖^2 * f v) = 3

def finiteRelative (f : V → ℝ) := Integrable (fun v => f v * log (f v / gaussian v))

def relative (f : V → ℝ) := ∫ v, f v * log (f v / gaussian v)

def mean (f w : V → ℝ) := ∫ v, w v * f v

def hasMoment (f w : V → ℝ) := Integrable (fun v => w v * f v)

def jumpNL (b : Profile) (γ : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (∫⁻ v, ∫⁻ w, ∫⁻ ω, weight γ ‖v-w‖ * b (cosine (v-w) ω) *
    diss (f v * f w) (f (post v w ω) * f (post v w (-ω))) ∂angular) / 2

/-- Distributional gradient with local square integrability. The test
identity holds across the zero set as well as where f is positive. -/
def weakRoot (f : V → ℝ) (g : V → V) :=
  Measurable g ∧ LocallyIntegrable (fun x => ‖g x‖^2) volume ∧
    ∀ φ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ i : Fin 3,
      (∫ v, √(f v) * fderiv ℝ φ v (EuclideanSpace.single i 1)) =
        -(∫ v, g v i * φ v)

/-- Empty infimum is infinity. Distributional derivatives are unique a.e. -/
def diffusionNL (γ : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ⨅ g : V → V, ⨅ (_ : weakRoot f g), 2 * ∫⁻ v, ∫⁻ w,
    weight (γ+2) ‖v-w‖ * ENNReal.ofReal
      (‖tangent (‖v-w‖⁻¹ • (v-w)) (√(f w) • g v - √(f v) • g w)‖^2)

def nl (m : Model) (γ : ℝ) (f : V → ℝ) :=
  match m with
  | .jump b => jumpNL b γ f
  | .landau => diffusionNL γ f

/-- Theorem 3.5, with the positive entropy condition only needed to
evaluate the logarithmic loss. -/
def Nonlinear (d : Data) (γ C c : ℝ) (ck : ℝ → ℝ) (B : ℝ → ℝ → ℝ) :=
  ∀ m, Matches d m → ∀ f, normed f → finiteRelative f → nl m γ f ≠ ∞ →
    let H₀ := relative f
    let D := (nl m γ f).toReal
    (∀ L : ℝ, 48 ≤ L → mean f (high (L/6)) < 1/4 →
      H₀ ≤ C * L^(α γ) * D + C * mean f (high (L/18))) ∧
    (∀ k : ℝ, 1 < k → hasMoment f (power k) →
      ck k * H₀ * (min 1 H₀)^(δ γ k) / (mean f (power k))^(δ γ k) ≤ D) ∧
    (∀ β a : ℝ, β ∈ Ioc (0 : ℝ) 2 → 0 < a → hasMoment f (expo β a) → 0 < H₀ →
      c * H₀ / logLoss γ β a (B β a) (mean f (expo β a)) (min 1 H₀) ≤ D)

open Classical in

/-- Assign infinity in the absence of finite relative entropy. The entropy
inequality from time zero then implies finiteness at each later time. -/
def extended (f : V → ℝ) : ℝ≥0∞ :=
  if finiteRelative f then ENNReal.ofReal (relative f) else ∞

def Curve (m : Model) (γ : ℝ) (f : ℝ → V → ℝ) :=
  Measurable (Function.uncurry f) ∧ (∀ t, 0 ≤ t → normed (f t)) ∧ finiteRelative (f 0) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    extended (f t) + (∫⁻ r in Icc s t, nl m γ (f r)) ≤ extended (f s)

def Growth (f : ℝ → V → ℝ) (w : V → ℝ) (B p : ℝ) :=
  ∀ t, 0 ≤ t → hasMoment (f t) w ∧ mean (f t) w ≤ B * (1+t)^p

def PDEPolynomial (d : Data) (γ k p C : ℝ) :=
  ∀ m, Matches d m → ∀ f M, Curve m γ f → Growth f (power k) M p →
    ∀ t : ℝ, 0 ≤ t → finiteRelative (f t) ∧ relative (f t) ≤
      C * (1 + relative (f 0)) * M * (1+t)^(-(k-1-p*α γ)/α γ)

def PDEExponential (d : Data) (γ β a p C c : ℝ) :=
  ∀ m, Matches d m → ∀ f M, Curve m γ f → Growth f (expo β a) M p →
    ∀ t : ℝ, 0 ≤ t → finiteRelative (f t) ∧ relative (f t) ≤
      C * (1 + relative (f 0)) * (1+M) * exp (-c * t^(β/(β+2+|γ|)))

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def weakAngle : Model → Prop
  | .jump b => ∀ e : V, ‖e‖ = 1 →
      (∫⁻ ω, ENNReal.ofReal (1 - inner ℝ ω e) * b (inner ℝ ω e) ∂angular) ≠ ∞
  | .landau => True

/-- Dirichlet form with generator normalization 2/(N-1) in the jump model.
For γ ≤ 0 diffusion uses the monotone limit of regularized closed forms. -/
def form (m : Model) (γ : ℝ) (u : Gas n → ℝ) : ℝ≥0∞ :=
  match m with
  | .jump b =>
      ENNReal.ofReal (1/(Count n - 1)) * ∑ i, ∑ j ∈ Finset.Ioi i,
        ∫⁻ x, ∫⁻ ω, weight γ ‖x i - x j‖ * b (cosine (x i - x j) ω) *
        ENNReal.ofReal ((u x - u (changePair i j x ω))^2) ∂angular ∂πN n
  | .landau => ENNReal.ofReal (4/(Count n - 1)) *
      ⨆ ε : ℝ, ⨆ (_ : ε ∈ Ioc (0:ℝ) 1), closedForm γ 1 ε u

def squareClass (u : Gas n → ℝ) := Measurable u ∧ Integrable (fun x => u x ^ 2) (πN n)

/-- Evolution variational inequality for half the quadratic form in L².
The derivative concerns the full squared distance, so both halves cancel. -/
def heat (m : Model) (γ : ℝ) (u : ℝ → Gas n → ℝ) :=
  (∀ t, 0 ≤ t → squareClass (u t) ∧
    Tendsto (fun s => squareError (u s) (u t)) (𝓝[Ici (0 : ℝ)] t) (𝓝 0)) ∧
  ∀ t, 0 < t → form m γ (u t) ≠ ∞ ∧
    ∀ v : Gas n → ℝ, squareClass v → form m γ v ≠ ∞ →
      ∃ r : ℝ, HasDerivAt (fun s => (squareError (u s) v).toReal) r t ∧
        r + (form m γ (u t)).toReal ≤ (form m γ v).toReal

/-- L¹ extension for nonnegative data by convergence on truncations from above. -/
def Solution (m : Model) (γ : ℝ) (F : ℝ → Gas n → ℝ) :=
  (∀ t, 0 ≤ t → Measurable (F t) ∧ Integrable (F t) (πN n)) ∧
    ∃ U : ℕ → ℝ → Gas n → ℝ,
      (∀ k, heat m γ (U k) ∧ U k 0 =ᵐ[πN n] fun x => min (F 0 x) (k : ℝ)) ∧
      ∀ t, 0 ≤ t → Tendsto (fun k => ∫ x, |U k t x - F t x| ∂πN n) atTop (𝓝 0)

def ExistsFlow (m : Model) (γ : ℝ) :=
  ∀ n, 1 ≤ n → ∀ f : Gas n → ℝ, Good f → ∃ F, Solution m γ F ∧ F 0 = f

def polyRate (γ k : ℝ) := (k-2-|γ|/2) / α γ

def Polynomial (m : Model) (γ k r C : ℝ) :=
  ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution m γ F → Good (F 0) →
  ∀ t : ℝ, 0 ≤ t →
    (FiniteH (πN n) (F 0) → FiniteH (πN n) (F t) ∧
      h (πN n) (F t) ≤ C * polySize (F 0) k * (1+t)^(-r)) ∧
    ∀ K, 0 ≤ K → Capped (πN n) (F 0) K → FiniteH (πN n) (F t) ∧
      h (πN n) (F t) ≤ C * ((1+K)*moment (πN n) (F 0) k) * (1+t)^(-r)

def starA : ℝ := 1/2000

def Stretched (γ C c : ℝ) :=
  ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution .landau γ F → Good (F 0) →
  ∀ t : ℝ, 0 ≤ t →
    let R := exp (-c * t^(2/(4+|γ|)))
    (FiniteH (πN n) (F 0) → FiniteH (πN n) (F t) ∧
      h (πN n) (F t) ≤ C * expSize (F 0) 2 starA * R) ∧
    ∀ K, 0 ≤ K → Capped (πN n) (F 0) K → FiniteH (πN n) (F t) ∧
      h (πN n) (F t) ≤ C * ((1+K)*avg (F 0) (expo 2 starA)) * R

def cutoff (b : Profile) :=
  Measurable b ∧ (∀ u ∈ Icc (-1:ℝ) 1, b u ≠ ∞) ∧
    ∀ e : V, ‖e‖ = 1 → (∫⁻ ω, b (inner ℝ ω e) ∂angular) = 1

/-- The first marginal has Lebesgue density q and is close in L¹. -/
def Near (F : Gas n → ℝ) (ε : ℝ) :=
  ∃ q : V → ℝ, Density volume q ∧
    (law (πN n) F).map (fun x => x 0) = law volume q ∧
    (∫ v, |q v - gaussian v|) ≤ ε

def Initial (G : Gas n → ℝ) (k₀ : ℕ) (a ε : ℝ) :=
  Good G ∧ FiniteH (πN n) G ∧
  (∀ x, energy x = 3 * Count n → (∑ i, x i) = 0 → G x ≤ exp (Count n)) ∧
  1/2 - ε ≤ h (πN n) G ∧ Near G ε ∧
  avg G (expo 2 a) ≤ mean gaussian (expo 2 a) + ε ∧
  ∀ k : ℝ, k ∈ Icc (1 : ℝ) k₀ →
    moment (πN n) G k ≤ mean gaussian (power k) + ε ∧
    uk G k ≤ (1 + mean gaussian (power k))/2 + ε

/-- The constant, threshold and initial density are uniform over normalized
angular kernels. Only the subsequent evolution depends on the kernel. -/
def Failure (γ C : ℝ) :=
  ∀ R : ℝ, 4 ≤ R → ∀ k₀ : ℕ, 1 ≤ k₀ →
  ∀ a ε : ℝ, a ∈ Ioc 0 (1/4 : ℝ) → ε ∈ Ioo 0 1 →
  ∀ᶠ n : ℕ in atTop, ∃ G : Gas n → ℝ, Initial G k₀ a ε ∧
    ∀ b : Profile, cutoff b → ∃ F : ℝ → Gas n → ℝ, F 0 = G ∧ Solution (.jump b) γ F ∧
    jumpPair b γ 1 G 0 1 / 2 ≤ ENNReal.ofReal (C * R^γ) ∧
    ∀ t, 0 ≤ t → FiniteH (πN n) (F t) ∧
      1/2 * exp (-(C * R^γ)*t) - ε ≤ h (πN n) (F t)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def hit (B : Set V) (i : Idx n) := {x : Gas n | x i ∈ B}

def shellMean (n : ℕ) (w : V → ℝ) := ∫ x, w (x 0) ∂πN n

end KacRelaxation.Soft

end

section

open Set MeasureTheory Real Filter Topology

open scoped ENNReal

namespace KacRelaxation

def tripleEnergy {n : ℕ} (v : Gas n) : ℝ :=
  let m := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
  ‖v 0 - m‖^2 + ‖v 1 - m‖^2 + ‖v 2 - m‖^2

def outsideTriple (n : ℕ) : MeasurableSpace (Gas n) :=
  MeasurableSpace.comap (fun v : Gas n => fun i : {i : Idx n // 3 ≤ i.val} => v i.val)
    inferInstance

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def wedgeSq (a b c d : V) : ℝ :=
  ‖a‖^2 * ‖d‖^2 + ‖b‖^2 * ‖c‖^2 - 2 * inner ℝ a c * inner ℝ b d

/-- The square of the matrix (xi−xj)(g_i−g_k)ᵀ − (g_i−g_j)(x_i−x_k)ᵀ. -/
def minorSq (x g : Gas n) (i j k : Idx n) :=
  wedgeSq (x i - x j) (x i - x k) (g i - g j) (g i - g k)

def tripleMean (x : Gas n) : V := (1/3 : ℝ) • (x 0 + x 1 + x 2)

/-- Subtract both the mean and the radial component of the gradient.
The first three entries determine the means and radial coefficient.
The output uses the corresponding entries of both inputs at every index.
Only the first three output entries contribute to orbitSquare. -/
def angularGrad (x g : Gas n) : Gas n :=
  let p := fun i => x i - tripleMean x
  let z := fun i => g i - tripleMean g
  let d := (inner ℝ (p 0) (z 0) + inner ℝ (p 1) (z 1) + inner ℝ (p 2) (z 2)) / tripleEnergy x
  fun i => z i - d • p i

def tripleSq (g : Gas n) : ℝ := ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 + ‖g 2‖ ^ 2

def orbitSquare (x g : Gas n) : ℝ := tripleSq (angularGrad x g)

def centeredTangent (x g : Gas n) : Prop :=
  (∑ i, g i) = 0 ∧ (∑ i, inner ℝ (x i) (g i)) = 0

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Sphere

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- A representative taking values in [0,B] everywhere, so restriction to a
sphere can be used without choosing versions on every slice. -/
structure Boxed (f : Ω → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, f x ∈ Icc 0 B

end KacRelaxation.Sphere

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Triples

abbrev Field (n : ℕ) := Gas n → ℝ

abbrev Curve (n : ℕ) := ℝ → Field n

variable {n : ℕ}

def massLog (f : Field n) : Field n := fun x => f x * log (f x)

def weight (x : Gas n) : ℝ := 13 + tripleEnergy x

def stationary (w : Field n) : Curve n := fun _ => w

def logarithm (F : Curve n) : Curve n := fun t x => log (F t x)

def pairing (u v : Gas n) := ∑ i, inner ℝ (u i) (v i)

/-- Data for a calculus on the sphere of radius sqrt(3(n+2)) in the centered subspace.
The intended field is the tangential gradient in ambient coordinates.
The rules in Diffusion apply at positive times, almost everywhere on the shell. -/
structure Calculus (n : ℕ) where
  regular : Curve n → Prop
  dt : Curve n → Curve n
  lap : Field n → Field n
  grad : Field n → Gas n → Gas n
  heat : Field n → Curve n

def Positive (F : Curve n) :=
  ∀ t : ℝ, 0 < t → ∀ x, energy x = 3 * Count n → (∑ i, x i) = 0 → 0 < F t x

def HeatPath (C : Calculus n) (F : Curve n) : Prop :=
  C.regular F ∧ Positive F ∧ ∀ t : ℝ, 0 < t → C.dt F t =ᵐ[πN n] C.lap (F t)

structure Diffusion (C : Calculus n) : Prop where
  mul : ∀ F G, C.regular F → C.regular G → C.regular (F * G)
  sub : ∀ F G, C.regular F → C.regular G → C.regular (F - G)
  log : ∀ F, C.regular F → Positive F → C.regular (logarithm F)
  integ : ∀ F, C.regular F → ∀ t : ℝ, 0 < t → Integrable (F t) (πN n)
  dt_mul : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.dt (F * G) t x = C.dt F t x * G t x + F t x * C.dt G t x
  dt_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.dt (F - G) t x = C.dt F t x - C.dt G t x
  dt_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.dt (logarithm F) t x = C.dt F t x / F t x
  grad_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.grad ((F-G) t) x = C.grad (F t) x - C.grad (G t) x
  grad_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.grad (F t) x = F t x • C.grad (logarithm F t) x
  lap_mul : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.lap ((F*G) t) x = C.lap (F t) x * G t x + F t x * C.lap (G t) x +
      2 * pairing (C.grad (F t) x) (C.grad (G t) x)
  lap_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.lap ((F-G) t) x = C.lap (F t) x - C.lap (G t) x
  lap_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.lap (logarithm F t) x =
      C.lap (F t) x / F t x - energy (C.grad (logarithm F t) x)
  tangent : ∀ F, C.regular F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, centeredTangent x (C.grad (F t) x)
  grad_integrable : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    Integrable (fun x => F t x * energy (C.grad (G t) x)) (πN n)
  test_derivative : ∀ F w, C.regular F → C.regular (stationary w) →
    ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ∫ x, w x * F s x ∂πN n)
      (∫ x, w x * C.dt F t x ∂πN n) t
  green : ∀ F w, C.regular F → C.regular (stationary w) → ∀ t : ℝ, 0 < t →
    Integrable (fun x => w x * C.lap (F t) x) (πN n) ∧
    (∫ x, w x * C.lap (F t) x ∂πN n) = ∫ x, C.lap w x * F t x ∂πN n
  one : C.regular (stationary (fun _ => 1)) ∧ C.lap (fun _ => 1) =ᵐ[πN n] fun _ => 0
  size : 2 ≤ n
  affine : ∀ f g : Field n, C.regular (stationary f) → C.regular (stationary g) →
    ∀ c d : ℝ, C.regular (stationary (fun x => c*f x + d*g x)) ∧
      ∀ᵐ x ∂πN n, C.lap (fun y => c*f y + d*g y) x = c*C.lap f x + d*C.lap g x
  /-- Sum of the coordinate-square Laplacian on a centered sphere over the
  three spatial coordinates, for any zero-sum vector of coefficients. -/
  squares : ∀ a : Idx n → ℝ, (∑ i, a i) = 0 →
    let q := fun x : Gas n => ‖∑ i, a i • x i‖^2
    C.regular (stationary q) ∧ ∀ᵐ x ∂πN n,
      C.lap q x = 6 * (∑ i, (a i)^2) - 2 * (3*(Count n-1)) / (3*Count n) * q x

def logGrad (C : Calculus n) (f : Field n) := C.grad (fun x => Real.log (f x))

def cost (f g : Field n) (w : Field n) :=
  ∫ x, w x * (f x * (Real.log (f x) - Real.log (g x))) ∂πN n

def orbit (C : Calculus n) (f : Field n) (x : Gas n) :=
  f x * orbitSquare x (logGrad C f x)

def excess (C : Calculus n) (f g : Field n) (x : Gas n) :=
  f x * energy (logGrad C f x - logGrad C g x)

end KacRelaxation.Triples

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ}

/-- Pairing in the three positions. Components outside them are ignored. -/
def innerThree (g z : Gas n) :=
  inner ℝ (g 0) (z 0) + inner ℝ (g 1) (z 1) + inner ℝ (g 2) (z 2)

def vertical (x z : Gas n) := z 0 + z 1 + z 2 = 0 ∧ innerThree x z = 0

/-- Dual expression for the squared norm of the derivative on the fiber.
At radius zero the inequality multiplies the expression by zero. -/
def verticalSquare (x g : Gas n) :=
  sSup {a : ℝ | ∃ z, vertical x z ∧ a = 2 * innerThree g z - tripleSq z}

def verticalInfo (C : Calculus n) (f : Field n) (x : Gas n) :=
  f x * verticalSquare x (logGrad C f x)

/-- Basic heat regularization and its L¹ initial trace. -/
structure Trace (F : Curve n) : Prop where
  dens : ∀ t, 0 ≤ t → Density (πN n) (F t)
  cap : ∃ B : ℝ, 0 < B ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂πN n, F t x ≤ B
  init : Tendsto (fun t => ∫ x, |F t x - F 0 x| ∂πN n) (𝓝[>] (0:ℝ)) (𝓝 0)

/-- Smooth averaging on the sphere of the first three particles.
At time zero the second path agrees almost everywhere with the conditional
expectation. Both paths must satisfy the stated regularity and trace conditions. -/
structure HeatPair (C : Calculus n) (F G : Curve n) : Prop where
  path : HeatPath C F
  projected : HeatPath C G
  trace : Trace F
  traceQ : Trace G
  mean : Tendsto (fun t => H (πN n) (F t)) atTop (𝓝 0)
  cond : ∀ t, 0 ≤ t → G t =ᵐ[πN n] (πN n)[F t | outsideTriple n]
  symm : ∀ t, 0 < t → Symmetric (πN n) (F t)
  equivariant : ∀ t, 0 < t → ∀ e : Equiv.Perm (Idx n), ∀ᵐ x ∂πN n,
    logGrad C (F t) (x ∘ e) = logGrad C (F t) x ∘ e
  constant_on_fibers : ∀ t, 0 < t → ∀ᵐ x ∂πN n, ∀ z,
    vertical x z → innerThree (logGrad C (G t) x) z = 0

def Projection (n : ℕ) : Prop :=
  ∀ (f g : Field n), Density (πN n) f → Bdd (πN n) f →
    g =ᵐ[πN n] (πN n)[f | outsideTriple n] → ∀ r : ℝ → ℝ, Continuous r →
    let w := fun x => r (tripleEnergy x)
    Integrable (fun x => w x * (f x * (log (f x) - log (g x)))) (πN n) ∧
    cost f g w = (∫ x, w x * massLog f x ∂πN n) - ∫ x, w x * massLog g x ∂πN n ∧
    ((∀ u : ℝ, 0 ≤ u → 0 ≤ r u) → 0 ≤ cost f g w)

/-- Conditional Bakry–Émery inequality for heat pairs on five-dimensional spheres,
integrated against a continuous nonnegative function of the squared radius. -/
def OrbitLS (C : Calculus n) : Prop :=
  ∀ F G, HeatPair C F G → ∀ t, 0 < t → ∀ r : ℝ → ℝ, Continuous r →
    (∀ u, 0 ≤ u → 0 ≤ r u) →
    cost (F t) (G t) (fun x => r (tripleEnergy x)) ≤
      ∫ x, r (tripleEnergy x) * tripleEnergy x / 8 * verticalInfo C (F t) x ∂πN n

/-- Integrability on compact spheres at positive times. -/
structure Regularity (C : Calculus n) : Prop where
  minor : ∀ F, HeatPath C F → ∀ t, 0 < t → ∀ i j k,
    Integrable (fun x => F t x * minorSq x (logGrad C (F t) x) i j k) (πN n)
  orbit_int : ∀ F, HeatPath C F → ∀ t, 0 < t → ∀ r : ℝ → ℝ, Continuous r →
    Integrable (fun x => r (tripleEnergy x) * orbit C (F t) x) (πN n)
  extra : ∀ F G, HeatPair C F G → ∀ t, 0 < t →
    Integrable (fun x => weight x * excess C (F t) (G t) x) (πN n)

def Inputs : Prop :=
  ∀ n, 2 ≤ n → Projection n ∧ ∃ C : Calculus n,
    Diffusion C ∧ Regularity C ∧ OrbitLS C ∧
    ∀ f : Field n, Density (πN n) f → Symmetric (πN n) f → Bdd (πN n) f →
      C.heat f 0 = f ∧ ∃ G, HeatPair C (C.heat f) G

end KacRelaxation.Triples

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def scale (v : Gas n) := √(tripleEnergy v / 9)

def redraw (v : Gas n) (y : Gas 1) : Gas n :=
  let T := fun i => tripleMean v + scale v • y i
  fun i => if i = 0 then T 0 else if i = 1 then T 1 else if i = 2 then T 2 else v i

def average (f : Gas n → ℝ) (v : Gas n) := ∫ y, f (redraw v y) ∂πN 1

/-- Disintegration of the uniform sphere on fixing all coordinates
after the first three. -/
def TripleLaw : Prop :=
  ∀ n, 2 ≤ n → ∀ g : Gas n → ℝ, Measurable g → Integrable g (πN n) →
    (πN n)[g | outsideTriple n] =ᵐ[πN n] average g

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

/-- First velocity on a translated three-particle shell. For R > 0 the
density is zero outside the ball of radius R about its center. -/
def velocityDensity (m : V) (R : ℝ) (w : V) :=
  4 / (π ^ 2 * R ^ 3) * √(1 - ‖w-m‖^2 / R^2)

/-- Classical marginal formula for uniform surface measure on the five-sphere.
The coordinate projection on the zero-momentum plane has scale √(2/3). -/
def VelocityLaw : Prop :=
  ∀ (m : V) (E : ℝ), 0 < E → ∀ (g : V → ℝ) (M : ℝ), Boxed g M →
    Integrable g volume →
    (∫ y, g (m + √(E/9) • y 0) ∂πN 1) =
      ∫ w, g w * velocityDensity m (√(2 * E / 3)) w

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {R γ : ℝ} {f g : Gas n → ℝ}

/-- Disintegration in a single pair direction. -/
def RefreshLaw : Prop :=
  ∀ n, ∀ i j : Idx n, i ≠ j →
    MeasurePreserving (fun p : Gas n × V => changePair i j p.1 p.2)
      ((πN n).prod angular) (πN n)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {k γ : ℝ}

/-- Spherical Laplacian of a function of height on the unit two-sphere.
Here ‖a‖ = 1 and v, u are the first and second scalar derivatives. -/
def height (u v : ℝ → ℝ) (t : ℝ) (l a : V) :=
  u t * (‖l‖^2 - inner ℝ l a ^ 2) - 2 * v t * inner ℝ l a

def direct (v w : V) := ‖v-w‖⁻¹ • (v-w)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Main results to be proved. All model-independent constants are
chosen before the density, the number of particles and the time. -/
def ThreeGoal :=
  ∀ d, Valid d → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Three d a b c

def RescaledGoal :=
  ∀ d, Valid d → ∀ a b c, 0 < a → 0 < b → 0 < c → Three d a b c → Rescaled d a b c

def MasterGoal := ∀ d γ, Range d γ → ∃ C, 1 ≤ C ∧ Master d γ C

def StaticGoal := ∀ d γ, Range d γ →
  ∃ C c ck B, Constants C c ck B ∧ Static d γ C c ck B

def UnconditionalGoal := ∀ d γ, Range d γ → ∃ c, 0 < c ∧ Unconditional d γ c

def NonlinearGoal := ∀ d γ, Range d γ →
  ∃ C c ck B, Constants C c ck B ∧ Nonlinear d γ C c ck B

def sinBound (Λ : ℝ) : Model → Prop
  | .jump b => ∀ e : V, ‖e‖ = 1 →
      (∫⁻ ω, ENNReal.ofReal (1 - (inner ℝ ω e)^2) * b (inner ℝ ω e) ∂angular)
        ≤ ENNReal.ofReal Λ
  | .landau => True

def PolynomialGoal :=
  ∀ d γ k Λ, Valid d → γ ∈ Icc (-2:ℝ) 0 → 2 + |γ|/2 < k → 0 < Λ →
  ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∀ m, Matches d m → weakAngle m → sinBound Λ m →
    ExistsFlow m γ ∧ Polynomial m γ k (polyRate γ k) C ∧
    (γ = 0 → Polynomial m γ k (k-1) C₀)

def StretchedGoal :=
  ∀ γ, γ ∈ Icc (-2:ℝ) 0 → ExistsFlow .landau γ ∧
    ∃ C c, 0 < C ∧ 0 < c ∧ Stretched γ C c

def PDEGoal :=
  ∀ d γ, Range d γ →
    (∀ k p : ℝ, 1 < k → 0 ≤ p → p < (k-1) / α γ →
      ∃ C, 0 < C ∧ PDEPolynomial d γ k p C) ∧
    ∀ β a p : ℝ, β ∈ Ioc 0 2 → 0 < a → 0 ≤ p →
      ∃ C c, 0 < C ∧ 0 < c ∧ PDEExponential d γ β a p C c

def FailureGoal :=
  ∀ γ, γ ∈ Ioo (-3:ℝ) 0 → ∃ C, 0 < C ∧ Failure γ C

/-- The separate nonlinear cutoff example, Proposition 5.2. -/
def NonlinearFailure :=
  ∀ k : ℝ, 1 < k → ∃ B : ℝ, 0 < B ∧ ∀ γ ∈ Ioo (-3:ℝ) 0, ∃ C : ℝ, 0 < C ∧
    ∀ b, cutoff b → ∀ R : ℝ, 4 ≤ R → ∃ f, normed f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      hasMoment f (power k) ∧ mean f (power k) ≤ B ∧ finiteRelative f ∧
      relative f ∈ Icc 2 5 ∧ jumpNL b γ f ≤ ENNReal.ofReal (C * R^γ)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

abbrev Op := V →L[ℝ] V

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

/-- Test a probability-preserving flow on an arbitrary nonnegative datum.
The datum need not have mass one. -/
def pairing (w g : Gas n → ℝ) := ∫ x, w x * g x ∂πN n

def Positive (g : Gas n → ℝ) :=
  Measurable g ∧ (0 ≤ᵐ[πN n] g) ∧ Integrable g (πN n)

def Evolves (W J g : Gas n → ℝ) (X : ℝ → Gas n → ℝ) :=
  (∀ t, 0 ≤ t → Positive (X t) ∧ (∫ x, X t x ∂πN n) = ∫ x, g x ∂πN n) ∧
  (X 0 =ᵐ[πN n] g) ∧ ContinuousOn (fun t => pairing W (X t)) (Ici 0) ∧
  (∀ t, 0 < t → Integrable (fun x => J x * X t x) (πN n) ∧
    HasDerivAt (fun s => pairing W (X s)) (pairing J (X t)) t)

def App (S : ℝ → (Gas n → ℝ) → Gas n → ℝ) (W : Gas n → ℝ)
    (J : ℕ → Gas n → ℝ) :=
  ∀ g, Positive g → ∃ X : ℕ → ℝ → Gas n → ℝ, (∀ k, Evolves W (J k) g (X k)) ∧
    ∀ t, 0 ≤ t → Tendsto (fun k => pairing W (X k t)) atTop (𝓝 (pairing W (S t g)))

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

abbrev Operator (n : ℕ) := ℝ → (Gas n → ℝ) → Gas n → ℝ

structure Markov (S : Operator n) : Prop where
  positive : ∀ g, Positive g → ∀ t, 0 ≤ t → Positive (S t g)
  mass : ∀ g, Positive g → ∀ t, 0 ≤ t →
    (∫ x, S t g x ∂πN n) = ∫ x, g x ∂πN n
  jensen : ∀ g, Positive g → ∀ u : ℝ → ℝ, ConvexOn ℝ (Ici 0) u →
    Positive (u ∘ g) → ∀ t, 0 ≤ t → ∀ᵐ x ∂πN n, u (S t g x) ≤ S t (u ∘ g) x

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry

variable {d : Data} {b : Profile} {Λ : ℝ}

def boundedProfile (b : Profile) (j : ℕ) (θ : ℝ) :=
  (min (b (cos θ)) (ENNReal.ofReal (j+1))).toReal

def stepSize (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

/-- The distribution of the angle with a uniform direction is independent
of the nonzero reference vector. -/
def Isotropy : Prop :=
  ∀ a z : V, a ≠ 0 → z ≠ 0 → angular.map (angle a) = angular.map (angle z)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {m : Model} {γ : ℝ}

/-- Symmetric Dirichlet form pairing with the derivative of a
regularized entropy. -/
def plus (ε : ℝ) (f : Gas n → ℝ) (x : Gas n) := f x + log (f x + ε)

def minus (ε : ℝ) (f : Gas n → ℝ) (x : Gas n) := f x - log (f x + ε)

def smoothed (ε : ℝ) (f : Gas n → ℝ) :=
  ∫ x, eta (f x + ε) ∂πN n

def clipped (f : Gas n → ℝ) (k : ℕ) (x : Gas n) := min (f x) (k:ℝ)

def SmoothedForm (E : (Gas n → ℝ) → ℝ≥0∞)
    (u : ℝ → Gas n → ℝ) (ε : ℝ) (g : ℝ → ℝ≥0∞) :=
  Measurable g ∧
  (∀ t, 0 < t →
    E (plus ε (u t)) ≠ ∞ ∧
    E (minus ε (u t)) + 4 * g t = E (plus ε (u t)) ∧
    4 * E (fun x => √(u t x + ε)) ≤ g t) ∧
  (∀ s t, 0 ≤ s → s ≤ t →
    ENNReal.ofReal (smoothed ε (u t)) + ∫⁻ r in Icc s t, g r ≤
      ENNReal.ofReal (smoothed ε (u s)))

/-- Positivity, mass preservation and Jensen's inequality, together with
upper bounds, preservation of particle permutation symmetry and convergence
on clipped nonnegative data. The
chain rule here concerns bounded data and a regularized entropy only.
The square root bound is the Stroock–Varopoulos inequality. -/
structure HeatCalculus (E : (Gas n → ℝ) → ℝ≥0∞) (S : Operator n)  : Prop extends Markov S where
  order : ∀ f, Positive f → ∀ t, 0 ≤ t → ∀ K, 0 ≤ K →
    (∀ᵐ x ∂πN n, f x ≤ K) → ∀ᵐ x ∂πN n, S t f x ≤ K
  symmetry : ∀ f, Positive f → Symmetric (πN n) f →
    ∀ t, 0 ≤ t → Symmetric (πN n) (S t f)
  monotone : ∀ f, Positive f → ∀ t, 0 ≤ t →
    ∀ᵐ x ∂πN n, (∀ k, S t (clipped f k) x ≤ S t f x) ∧
      Tendsto (fun k => S t (clipped f k) x) atTop (𝓝 (S t f x))
  chain : ∀ f, Positive f → Bdd (πN n) f →
    ∀ ε, 0 < ε → ∃ g, SmoothedForm E (fun t => S t f) ε g

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry

variable {n : ℕ}

def energyJump (b : Kernel) (W : Gas n → ℝ) (i j : Idx n) (x : Gas n) :=
  ∫ u, b (angle (x i-x j) u) * (W (changePair i j x u) - W x) ∂angular

def jumpAction (γ : ℝ) (b : Profile) (W : Gas n → ℝ) (k : ℕ) (x : Gas n) :=
  2 / (Count n - 1) * ∑ i, ∑ j ∈ Finset.Ioi i,
    (‖x i - x j‖^2 + stepSize k)^(γ/2) * energyJump (boundedProfile b k) W i j x

def diffAction (γ : ℝ) (H : Idx n → Idx n → Gas n → ℝ) (k : ℕ) (x : Gas n) :=
  4 / (Count n - 1) * ∑ i, ∑ j ∈ Finset.Ioi i,
    (‖x i - x j‖^2 + stepSize k)^(γ/2) * H i j x

def Derivatives (φ u v : ℝ → ℝ) :=
  (∀ t, 0 ≤ t → HasDerivAt φ (v t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt v (u t) t) ∧ ContinuousOn u (Ici 0)

/-- Eigenvalue 2 for a height coordinate on S², and squared tangential
gradient equal to the squared length minus the squared height. -/
def HeightTest (W : Gas n → ℝ) (H : Idx n → Idx n → Gas n → ℝ) :=
  ContDiff ℝ 2 W ∧ (∀ i j, Continuous (H i j)) ∧
  ∀ i j, i ≠ j → ∀ x : Gas n, x i ≠ x j →
    ∃ (φ u v : ℝ → ℝ) (m c C : ℝ) (l : V), Derivatives φ u v ∧
    (∀ a : V, ‖a‖ = 1 → 0 ≤ m + inner ℝ l a ∧ 0 ≤ m - inner ℝ l a ∧
      W (changePair i j x a) = c + C * (φ (m + inner ℝ l a) + φ (m - inner ℝ l a))) ∧
    H i j x = C * (height u v (m + inner ℝ l (direct (x i) (x j))) l (direct (x i) (x j)) +
      height u v (m - inner ℝ l (direct (x i) (x j))) (-l) (direct (x i) (x j)))

/-- Backward equation tested against continuous functions for bounded jumps
and against the C² functions satisfying HeightTest for diffusion. -/
def Approximation (m : Model) (γ : ℝ) (S : Operator n) :=
  match m with
  | .jump b => ∀ W, Continuous W → App S W (jumpAction γ b W)
  | .landau => ∀ W H, HeightTest W H → App S W (diffAction γ H)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {m : Model} {γ : ℝ} {f : Gas n → ℝ} {F : ℝ → Gas n → ℝ}

structure Canonical (m : Model) (γ : ℝ) (S : Operator n) : Prop
    extends HeatCalculus (form m γ) S where
  zero : ∀ g, S 0 g = g
  evi : ∀ g, Positive g → Bdd (πN n) g → heat m γ (fun t => S t g)
  unique : ∀ g, Positive g → Bdd (πN n) g → ∀ u, heat m γ u → u 0 =ᵐ[πN n] g →
    ∀ t, 0 ≤ t → u t =ᵐ[πN n] S t g

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ : ℝ}

def radialKernel (γ : ℝ) (k : ℕ) (r : ℝ) :=
  (r^2 + stepSize k)^(γ/2)

def jumpKernel (γ : ℝ) (b : Profile) (k : ℕ) (r a : ℝ) :=
  ENNReal.ofReal (radialKernel γ k r) * min (b a) (ENNReal.ofReal (k+1))

def JumpConvergence (γ : ℝ) (b : Profile) :=
  ∀ r : ℝ, 0 < r → ∀ a : ℝ, Monotone (fun k => jumpKernel γ b k r a) ∧
    Tendsto (fun k => jumpKernel γ b k r a) atTop (𝓝 (weight γ r * b a))

def DiffConvergence (γ : ℝ) :=
  (∀ r : ℝ, Monotone (fun k => radialKernel γ k r)) ∧
  (∀ t : ℝ, 0 < t → ∃ k, stepSize k ≤ t) ∧
  (∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ r, r^2 ≤ R → ∀ k, radialKernel γ k r * r^2 ≤ C)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ : ℝ} {b : Profile}

def KernelSymmetry (n : ℕ) :=
  ∀ i j : Idx n, i ≠ j →
    ∀ W : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry W) →
    ∀ g : Gas n → Gas n → ℝ≥0∞, Measurable (Function.uncurry g) →
    (∫⁻ x, ∫⁻ u, W ‖x i-x j‖ (cosine (x i-x j) u) * g x (changePair i j x u) ∂angular ∂πN n) =
    ∫⁻ x, ∫⁻ u, W ‖x i-x j‖ (cosine (x i-x j) u) * g (changePair i j x u) x ∂angular ∂πN n

def SmoothDomain (n : ℕ) (m : Model) (γ : ℝ) :=
  ∀ f : Gas n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → form m γ f ≠ ∞

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ : ℝ}

def pairingSphere (f g : V → ℝ) (a : V) :=
  ∑ k : Fin 3, fderiv ℝ f a (tangent a (EuclideanSpace.single k 1)) *
    fderiv ℝ g a (tangent a (EuclideanSpace.single k 1))

/-- Green's formula on the unit sphere and a pointwise Laplacian formula
for C² tests of the form c + C (φ(m + ⟨l,a⟩) + φ(m − ⟨l,a⟩)) there. The scalar derivative hypotheses apply to every
nonnegative argument. -/
structure UnitSphereCalculus (L : (V → ℝ) → V → ℝ) : Prop where
  green : ∀ f g : V → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    (∫ a, pairingSphere f g a ∂angular) = -(∫ a, L f a * g a ∂angular)
  heights : ∀ (f : V → ℝ), ContDiff ℝ 2 f →
    ∀ (φ u v : ℝ → ℝ) (m c C : ℝ) (l : V), Derivatives φ u v →
    (∀ a : V, ‖a‖ = 1 → 0 ≤ m + inner ℝ l a ∧ 0 ≤ m - inner ℝ l a ∧
      f a = c + C * (φ (m + inner ℝ l a) + φ (m - inner ℝ l a))) →
    ∀ a, ‖a‖ = 1 → L f a =
      C * (height u v (m + inner ℝ l a) l a + height u v (m - inner ℝ l a) (-l) a)

def fiberEnergy (f : V → ℝ) :=
  ∫⁻ a, ENNReal.ofReal (pairingSphere f f a) ∂angular

def Separate (n : ℕ) := ∀ i j : Idx n, i ≠ j → ∀ᵐ x ∂πN n, x i ≠ x j

def FiberIdentity (n : ℕ) :=
  ∀ f : Gas n → ℝ, ContDiff ℝ 2 f → ∀ γ ε : ℝ,
    angularForm γ 1 ε f =
    ∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ x,
      ENNReal.ofReal ((‖x i-x j‖^2 + ε)^(γ/2)) *
        fiberEnergy (f ∘ changePair i j x) ∂πN n

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ : ℝ} {W : Gas n → ℝ}

/-- Approximation in C¹ on a compact set in a finite dimensional space. -/
def CompactApproximation :=
  ∀ n, ∀ W : Gas n → ℝ, ContDiff ℝ 2 W →
    ∀ A : Set (Gas n), IsCompact A → ∀ δ : ℝ, 0 < δ →
      ∃ f : Gas n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
        ∀ x ∈ A, |W x - f x| ≤ δ ∧ ‖fderiv ℝ (W-f) x‖ ≤ δ

def InDiffDomain (γ : ℝ) (W : Gas n → ℝ) :=
  ∃ f : ℕ → Gas n → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) ∧
    Tendsto (fun k => squareError W (f k)) atTop (𝓝 0) ∧
    ∀ ε ∈ Ioc (0:ℝ) 1, Tendsto (fun k => angularForm γ 1 ε (W-f k)) atTop (𝓝 0)

variable {i j : Idx n} {H : Idx n → Idx n → Gas n → ℝ}

def TestedGenerator (γ : ℝ) (W : Gas n → ℝ) (H : Idx n → Idx n → Gas n → ℝ) :=
  ContDiff ℝ 2 W ∧ (∀ i j, Continuous (H i j)) ∧ InDiffDomain γ W ∧
  ∀ k : ℕ, ∀ f : Gas n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
    (∫ x, diffAction γ H k x * f x ∂πN n) =
      -(4/(Count n-1)) * ∑ i, ∑ j ∈ Finset.Ioi i, ∫ x,
        radialKernel γ k ‖x i-x j‖ *
          (∫ a, pairingSphere (W ∘ changePair i j x) (f ∘ changePair i j x) a ∂angular) ∂πN n

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {f : Gas n → ℝ} {γ ε : ℝ}

/-- Lower semicontinuity of the ordinary spherical Dirichlet integral
on smooth functions, for the L² topology. -/
def SphereLower :=
  ∀ F : V → ℝ, ContDiff ℝ 2 F → ∀ G : ℕ → V → ℝ, (∀ k, ContDiff ℝ 2 (G k)) →
    Tendsto (fun k => ∫⁻ y, ENNReal.ofReal ((F y - G k y)^2) ∂angular) atTop (𝓝 0) →
    fiberEnergy F ≤ liminf (fun k => fiberEnergy (G k)) atTop

def ClosedOnSmooth (n : ℕ) (γ : ℝ) :=
  ∀ f : Gas n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ ε ∈ Ioc (0:ℝ) 1,
    closedForm γ 1 ε f = angularForm γ 1 ε f

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f : Gas n → ℝ} {b : Profile} {i j : Idx n} {γ ε : ℝ}

def FormInvariant (n : ℕ) (m : Model) (γ : ℝ) :=
  ∀ (e : Equiv.Perm (Idx n)) (f : Gas n → ℝ), Measurable f →
    form m γ (fun x => f (x ∘ e)) = form m γ f

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

/-- Complement coordinates numbered with the first triple in place. -/
structure Frame (A : Finset (Idx n)) (k : ℕ) where
  inc : Idx k ↪ Idx n
  back : Idx n → Idx k
  outside : ∀ i, inc i ∉ A
  left : ∀ i, back (inc i) = i
  right : ∀ j, j ∉ A → inc (back j) = j
  size : k + 2 + A.card = n + 2
  start : inc 0 = 0 ∧ inc 1 = 1 ∧ inc 2 = 2

variable {k : ℕ} {r : Frame A k}

abbrev Data (A : Finset (Idx n)) := ↥A → V

def observed (a : Data A) := ∑ i, ‖a i‖ ^ 2

def offset (k : ℕ) (a : Data A) := -((Count k)⁻¹ • ∑ i, a i)

def used (k : ℕ) (a : Data A) := observed a + ‖∑ i, a i‖ ^ 2 / Count k

def variance (k : ℕ) (a : Data A) := (3 * Count n - used k a) / (3 * Count k)

def fill (r : Frame A k) (a : Data A) (y : Gas k) : Gas n :=
  fun i => if h : i ∈ A then a ⟨i,h⟩ else offset k a + √(variance k a) • y (r.back i)

def avg (r : Frame A k) (g : Gas n → ℝ) (a : Data A) :=
  ∫ y, g (fill r a y) ∂πN k

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

variable {ν : Measure (Data A)}

def dim (n : ℕ) := 3 * (Count n - 1)

def base (N M m : ℝ) :=
  log (Real.Gamma (3 * (N - 1) / 2)) - log (Real.Gamma ((3 * (N - 1) - m) / 2)) -
    m / 2 * log (π * (3 * N)) + 3 / 2 * log (N / M)

def logRef (k : ℕ) (a : Data A) :=
  base (Count n) (Count k) (3 * A.card) +
    (dim n - 3 * A.card - 2) / 2 * log (1 - used k a / (3 * Count n))

def reference (k : ℕ) (a : Data A) :=
  if used k a < 3 * Count n then exp (logRef k a) else 0

/-- Disintegration of surface probability with fixed momentum and energy.
The base variables are the velocities in A, in ordinary Lebesgue measure. -/
structure Polar (r : Frame A k) (ν : Measure (Data A)) : Prop where
  probability : IsProbabilityMeasure ν
  law : ν = volume.withDensity (fun a => ENNReal.ofReal (reference k a))
  formula : ∀ g : Gas n → ℝ, Measurable g → Integrable g (πN n) →
    Integrable (avg r g) ν ∧ (∫ v, g v ∂πN n) = ∫ a, avg r g a ∂ν

def ProjectionLaw : Prop :=
  ∀ {n k : ℕ} {A : Finset (Idx n)}, 2 ≤ k → ∀ r : Frame A k, ∃ ν, Polar r ν

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def cube {I : Type} (R : ℝ) : Set (I → V) := {x | ∀ i, ‖x i‖ ≤ R}

/-- Chain rule on a product of balls for a density bounded between two
strictly positive constants there and extended by zero outside. -/
def ChainRule : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (R : ℝ), 0 < R →
    ∀ (u : (I → V) → ℝ), Measurable u → Integrable u volume →
    (∃ b B : ℝ, 0 < b ∧ ∀ x ∈ cube R, u x ∈ Icc b B) →
    (∀ x ∉ cube R, u x = 0) →
    ∃ q : I → (I → V) → ℝ, (∀ i, Measurable (q i)) ∧ (∀ i x, 0 ≤ q i x) ∧
      (∃ M, ∀ i x, q i x ≤ M) ∧
      (∀ i x, Integrable (fun t : V => q i (Function.update x i t)) volume ∧
        (∫ t : V, q i (Function.update x i t)) ≤ 1) ∧
      (∀ᵐ x ∂volume, u x = (∫ y, u y) * ∏ i, q i x)

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

abbrev X := Gas 1

abbrev μ := πN 1

abbrev Edge := Equiv.Perm (Idx 1)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- A consequence of cylindrical cell decomposition for analytic graphs.
For each parameter, the compact variable set has a finite measurable cover
of uniformly bounded cardinality. Each member intersects each level set
in a connected or empty set.
Enclose the two compact sets in coordinate boxes. Order the coordinates
as parameter, value, variable. Cells have connected or empty fibers over
each (parameter,value). No regularity of the two compact sets is needed. -/
def FiberCells : Prop :=
  ∀ {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (g : P × H → H),
    (∀ p, AnalyticAt ℝ g p) → ∀ K : Set P, IsCompact K → ∀ T : Set H, IsCompact T →
    ∃ N : ℕ, ∀ p ∈ K, ∃ U : Fin N → Set H, (∀ i, MeasurableSet (U i)) ∧
      T ⊆ ⋃ i, U i ∧ ∀ i z, IsPreconnected (U i ∩ {t | g (p,t) = z})

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def skewMap : Op →ₗ[ℝ] Op :=
  (LinearMap.id : Op →ₗ[ℝ] Op) - (starL' ℝ (A := Op)).toContinuousLinearMap.toLinearMap

/-- Normalized Haar measure on SO(3) in rotation-vector coordinates.
The value of sinc at zero implements the continuous extension. -/
def axisMeasure : Measure V :=
  (volume.restrict (Metric.closedBall (0:V) π)).withDensity (fun v =>
    ENNReal.ofReal ((Real.sinc (‖v‖ / 2))^2 / (8 * π^2)))

/-- Classical axis-angle integration formula. J identifies a rotation
vector with its skew generator. Haar rotation sends every fixed direction
to the uniform direction. -/
def AxisAngleFormula : Prop :=
  ∃ J : V ≃ₗ[ℝ] LinearMap.range skewMap, ∀ v : V, ∀ g : V → ℝ≥0∞, Measurable g →
    (∫⁻ w, g (NormedSpace.exp (J w : Op) v) ∂axisMeasure) =
      ∫⁻ u, g (‖v‖ • u) ∂angular

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def ang (e : Edge) (x : X) (ω : V) :=
  Real.arccos (cosine (x (e 0) - x (e 1)) ω)

def turn3 (e : Edge) (x : X) (ω : V) := changePair (e 0) (e 1) x ω

def cap (e : Edge) (x : X) (r : ℝ) := {ω : V | ang e x ω ∈ Ioc 0 r}

/-- Surface disintegration into a uniform pair direction conditional on
its center and relative speed, including exchange of two independent
directions on the same fiber and the sphere cap area formula. -/
structure PairLaw : Prop where
  area : ∀ e r, 0 < r → r ≤ 1 → ∀ᵐ x ∂μ,
    angular (cap e x r) = ENNReal.ofReal ((1 - cos r)/2)
  exchange : ∀ e (f : X → X → ℝ≥0∞), Measurable (Function.uncurry f) →
    (∫⁻ x, ∫⁻ ω, f x (turn3 e x ω) ∂angular ∂μ) =
      ∫⁻ x, ∫⁻ ω, f (turn3 e x ω) x ∂angular ∂μ
  polar : ∀ e, ∀ᵐ x ∂μ, ∀ᵐ ω ∂angular, cos (ang e x ω) = cosine (x (e 0) - x (e 1)) ω
  order : ∀ (b : Profile), Measurable b → ∀ (G : X → ℝ), Measurable G → ∀ e : Edge,
    jumpPair b 0 1 G (e 0) (e 1) =
      jumpPair b 0 1 G (min (e 0) (e 1)) (max (e 0) (e 1))
  null : ∀ e (G : X → ℝ), Measurable G → 0 ≤ᵐ[μ] G →
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂angular, 0 ≤ G (turn3 e x ω)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Differences of two values on the unit two-sphere. -/
def chord (f : V → ℝ) (r : ℝ) :=
  ∫⁻ a, ∫⁻ w in {w : V | Real.arccos (inner ℝ a w) ∈ Ioc 0 r},
    ENNReal.ofReal ((f a - f w)^2) ∂angular ∂angular

def freeChord (f : V → ℝ) :=
  ∫⁻ a, ∫⁻ w, ENNReal.ofReal ((f a - f w)^2) ∂angular ∂angular

def surfaceD (f : V → ℝ) :=
  ∫⁻ a, ENNReal.ofReal (∑ k : Fin 3,
    (fderiv ℝ f a (tangent a (EuclideanSpace.single k 1))) ^ 2) ∂angular

def fullSq (e : Edge) (u : X → ℝ) :=
  ∫⁻ x, ∫⁻ w, ENNReal.ofReal ((u x - u (turn3 e x w))^2) ∂angular ∂μ

/-- Laplace representation of normalized Legendre polynomials on [−1,1]. -/
def leg (n : ℕ) (t : ℝ) := (∫ x in (0:ℝ)..π,
    (((t:ℂ) + Complex.I * ↑(Real.sqrt (1-t^2) * cos x)) ^ n).re) / π

def capMode (n : ℕ) (r : ℝ) := ∫ t in cos r..1, (1 - leg n t)

/-- Funk–Hecke and Parseval on S² with probability area. The identities require a nonnegative
sequence for the full squared difference, the cap integrals for radii in
(0,1] and, for smooth functions, the surface energy. Squared norms of
harmonic projections of degrees 1, 2, … give the intended sequence. -/
def SphereModes : Prop :=
  ∀ f : V → ℝ, Measurable f → Integrable (fun a => f a ^ 2) angular →
    ∃ m : ℕ → ℝ≥0∞, freeChord f = ∑' k : ℕ, 2 * m k ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      chord f r = ∑' k : ℕ, ENNReal.ofReal (capMode (k+1) r) * m k) ∧
    (ContDiff ℝ (⊤ : ℕ∞) f →
      surfaceD f = ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+1)*(k+2)) * m k)

/-- Markov's inequality for normalized Legendre polynomials on [−1,1]. -/
def LegendreMarkov : Prop :=
  ∀ n : ℕ, ∀ t ∈ Icc (-1:ℝ) 1, |leg n t - 1| ≤ (n:ℝ)^2 * (1 - t)

/-- Unit directions and nondegenerate relative speed. -/
def UnitDirections : Prop :=
  (∀ᵐ w ∂angular, ‖w‖ = 1) ∧ ∀ e : Edge, ∀ᵐ x ∂μ, x (e 0) ≠ x (e 1)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- The uniform collision case of Carlen–Geronimo–Loss, Theorem 1.1,
at three particles. The sum counts each pair twice. -/
def UniformGap : Prop :=
  ∀ u : X → ℝ, Measurable u → Integrable (fun x => u x ^ 2) μ →
    ENNReal.ofReal (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ) ≤
      ENNReal.ofReal (1/4) * ∑ e : Edge, fullSq e u

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)

variable {n : ℕ} {γ M : ℝ} {m : Model} {d : Data} {f : Gas n → ℝ}

structure SurfaceInputs : Prop where
  refresh : RefreshLaw
  heat : Triples.Inputs
  triples : Peel.TripleLaw
  marginal : Peel.VelocityLaw
  chain : Peel.ChainRule
  projection : Peel.ProjectionLaw

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

abbrev Frame := V × ℝ

def physical (y : Frame) (x : Gas n) : Gas n := fun i => y.1 + y.2 • x i

def near (δ : ℝ) := {y : Frame | ‖y.1‖ ≤ δ ∧ |y.2 - 1| ≤ δ}

def sample (f : V → ℝ) (v : Gas n) := ∏ i, f (v i)

def sectionF (f : V → ℝ) (y : Frame) (x : Gas n) := sample f (physical y x)

def other (f : V → ℝ) (i j : Idx n) (v : Gas n) :=
  ∏ k ∈ (Finset.univ.erase i).erase j, f (v k)

def two (f : V → ℝ) (q : V → V → ℝ≥0∞) (i j : Idx n) (v : Gas n) :=
  ENNReal.ofReal (other f i j v) * q (v i) (v j)

def expectation (ρ : Measure Frame) (n : ℕ) (f : V → ℝ) (P : Set (Frame × Gas n)) :=
  ∫⁻ y, ∫⁻ x, P.indicator (fun p => ENNReal.ofReal (sectionF f p.1 p.2)) (y,x)
    ∂πN n ∂ρ

def averageEvent (n : ℕ) (u : V → ℝ) (c : ℝ) :=
  {p : Frame × Gas n | c < psi u (physical p.1 p.2)}

def macroEvent (n : ℕ) (δ : ℝ) := {p : Frame × Gas n | p.1 ∈ near δ}

def LipTest (φ : V → ℝ) (K : ℝ) :=
  0 < K ∧ (∀ v, |φ v| ≤ K) ∧ (∀ v w, |φ v - φ w| ≤ K * ‖v-w‖) ∧
  Measurable φ ∧ mean gaussian (fun v => exp (φ v)) ≤ 1

/-- Lower approximation of finite relative entropy by bounded Lipschitz tests. -/
def EntropyDual :=
  ∀ f, normed f → finiteRelative f → ∀ h : ℝ, h < relative f →
    ∃ φ K, LipTest φ K ∧ h < mean f φ

/-- Independent samples written in center, thermal speed and uniform
direction coordinates. The radial measure includes the Jacobian. -/
structure PolarVolume (n : ℕ) (ρ : Measure Frame) : Prop where
  positive : ∀ᵐ y ∂ρ, 0 < y.2
  coords : MeasurePreserving (fun p : Frame × Gas n => physical p.1 p.2)
    (ρ.prod (πN n)) volume
  pair : ∀ f : V → ℝ, Density volume f → ∀ i j : Idx n, i ≠ j →
    ∀ q : V → V → ℝ≥0∞, Measurable (Function.uncurry q) →
    (∫⁻ v : Gas n, two f q i j v) = ∫⁻ v, ∫⁻ w, q v w
  product : ∀ f : V → ℝ, Density volume f →
    (∫⁻ v : Gas n, ENNReal.ofReal (sample f v)) = 1
  one : ∀ f : V → ℝ, Density volume f → ∀ u : V → ℝ, Measurable u →
    (∀ v, 0 ≤ u v) → hasMoment f u →
    (∫⁻ v : Gas n, ENNReal.ofReal (u (v 0) * sample f v)) = ENNReal.ofReal (mean f u)

/-- Weak law of large numbers in the same coordinates. -/
def SampleLLN (ρ : ℕ → Measure Frame) :=
  ∀ f : V → ℝ, normed f →
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n => expectation (ρ n) n f (macroEvent n δ))
      atTop (𝓝 1)) ∧
    ∀ u : V → ℝ, Measurable u → hasMoment f u → ∀ c, c < mean f u →
      Tendsto (fun n => expectation (ρ n) n f (averageEvent n u c)) atTop (𝓝 1)

/-- Probability laws on frames concentrating near (0,1).
The Gaussian sample mean and thermal speed give one such family. For N ≥ 4 the exponential
moment of a sum of bounded measurable one-particle tests factors. -/
structure GaussianPolar (ν : ℕ → Measure Frame) : Prop where
  probability : ∀ n, IsProbabilityMeasure (ν n)
  typical : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => ν n (near δ)) atTop (𝓝 1)
  factor : ∀ φ : V → ℝ, Measurable φ → (∃ K : ℝ, ∀ v, |φ v| ≤ K) →
    ∀ n, 2 ≤ n → (∫⁻ y, ∫⁻ x, ENNReal.ofReal (exp (∑ i, φ (physical y x i)))
      ∂πN n ∂ν n) = (ENNReal.ofReal (mean gaussian (fun v => exp (φ v))))^(n+2)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

/-- Smooth approximation in local H¹ on Euclidean space. After extraction
the functions and their derivatives converge pointwise almost everywhere
under a single locally square-integrable bound. -/
def Mollification :=
  ∀ f : V → ℝ, Density volume f → ∀ g, weakRoot f g →
    ∃ a : ℕ → V → ℝ, ∃ b : ℕ → V → V, ∃ B : V → ℝ,
      Measurable B ∧ (∀ v, 0 ≤ B v) ∧ LocallyIntegrable (fun v => B v ^ 2) volume ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ Measurable (b k) ∧
        ∀ v z, fderiv ℝ (a k) v z = inner ℝ (b k v) z) ∧
      (∀ᵐ v, √(f v) ≤ B v ∧ Tendsto (fun k => a k v) atTop (𝓝 (√(f v))) ∧
        Tendsto (fun k => b k v) atTop (𝓝 (g v)) ∧
        ∀ k, |a k v| ≤ B v ∧ ‖b k v‖ ≤ B v)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {d : Data} {γ C c L : ℝ} {f : V → ℝ} {m : Model}

structure ProductInputs where
  ρ : ℕ → Measure Frame
  ν : ℕ → Measure Frame
  sigma : ∀ n, SigmaFinite (ρ n)
  polar : ∀ n, 2 ≤ n → PolarVolume n (ρ n)
  normal : GaussianPolar ν
  weak : SampleLLN ρ
  mollify : Mollification
  dual : EntropyDual
  mass : (∫ v, gaussian v) = 1

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Evolution laws motivated by closed forms. The hypotheses below give
a canonical evolution with regularized entropy control for bounded
nonnegative data. Approximation concerns individual test pairings.
For diffusion, each tested generator has the App property for its
observable and action. The approximating curves may depend on the test
and the nonnegative integrable datum. -/
structure FormTheory : Prop where
  jump : ∀ n, 1 ≤ n → RefreshLaw → Separate n → KernelSymmetry n →
    ∀ (γ : ℝ) (b : Profile), γ ≤ 0 → Measurable b →
    JumpConvergence γ b → SmoothDomain n (.jump b) γ → FormInvariant n (.jump b) γ →
    ∃ S : Operator n, Canonical (.jump b) γ S ∧ Approximation (.jump b) γ S
  diffusion : ∀ n, 1 ≤ n → RefreshLaw → Separate n → FiberIdentity n →
    ∀ γ : ℝ, γ ≤ 0 → DiffConvergence γ → SmoothDomain n .landau γ →
    ClosedOnSmooth n γ → FormInvariant n .landau γ →
    ∃ S : Operator n, Canonical .landau γ S ∧
      ∀ W H, TestedGenerator γ W H → App S W (diffAction γ H)

def SphericalCalculus := (∃ L, UnitSphereCalculus L) ∧ SphereLower ∧ CompactApproximation

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ D : ℝ} {B : Set V} {b : Profile} {S : Operator n}

/-- Scalar Laplace representation of the autocorrelation of a nonnegative unit vector
in the form domain. The first moment is the quadratic form. -/
def SpectralMeasure (E : (Gas n → ℝ) → ℝ≥0∞) (S : Operator n) :=
  ∀ u, Positive u → Integrable (fun x => u x ^ 2) (πN n) →
    (∫ x, u x ^ 2 ∂πN n) = 1 → E u ≠ ∞ →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      Integrable (fun x => x) μ ∧ (∫ x, x ∂μ) = (E u).toReal ∧
      ∀ t, 0 ≤ t → (∫ x, u x * S t u x ∂πN n) = ∫ x, exp (-x*t) ∂μ

/-- The EVI on bounded positive functions and the Markov maximum principle. -/
structure BoundedHeat (m : Model) (γ : ℝ) (S : Operator n) : Prop extends Markov S where
  zero : ∀ g, S 0 g = g
  evi : ∀ g, Positive g → Bdd (πN n) g → heat m γ (fun t => S t g)
  bounded : ∀ g, Positive g → Bdd (πN n) g → ∀ t, 0 ≤ t → Bdd (πN n) (S t g)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def ballPower (a b : ℝ) := (max 0 (1-b))^a

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def remainingMean (n : ℕ) (w : V) := (-(Count n - 1)⁻¹) • w

def temperature (n : ℕ) (w : V) :=
  (3*Count n - ‖w‖^2 - ‖w‖^2 / (Count n-1)) / (3 * (Count n-1))

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def project (a s c : ℝ) (m v : V) :=
  c * ballPower a (s * ‖v-m‖^2 / a)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Integral on the unit ball, finite for γ > −3. -/
def localSpeed (γ : ℝ) := ∫⁻ v in Metric.ball (0:V) 1, weight γ ‖v‖

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n k₀ : ℕ} {B : Set V} {w : V → ℝ} {C a ε : ℝ}

/-- Gaussian normalization and integrability, and local power integrability for γ > −3. -/
structure GaussianIntegrals : Prop where
  mass : (∫ v, gaussian v) = 1
  finite : ∀ c : ℝ, 0 < c → Integrable (fun v : V => exp (-‖v‖^2/c))
  localPower : ∀ γ > (-3:ℝ), localSpeed γ ≠ ∞

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {C ε : ℝ}

def shape (n : ℕ) := (3 * Count n - 8) / 2

def scaleFactor (n : ℕ) := shape n / (3*(Count n-1))

def spherMarginal (c : ℕ → ℝ) (n : ℕ) :=
  project (shape n) (scaleFactor n) (c n) 0

def spherConditional (c : ℕ → ℝ) (n : ℕ) (w : V) :=
  project (shape (n-1)) (scaleFactor (n-1) / temperature n w)
    (c (n-1) / (temperature n w)^(3/2 : ℝ)) (remainingMean n w)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {D γ C ε : ℝ} {B : Set V} {c : ℕ → ℝ}

def firstLaw (n : ℕ) := (πN n).map (fun x => x 0)

/-- Coordinate projections of centered surface probability, used for large N.
After conditioning on one coordinate the other coordinates are on a translated,
rescaled sphere with one fewer coordinate. The last two fields are the
disintegration formula in real and nonnegative integral conventions. -/
structure ProjectionLaw (n : ℕ) (c : ℕ → ℝ) : Prop where
  mass : (∫ v, spherMarginal c n v) = 1
  marginal : ∀ A : Set V, MeasurableSet A →
    (firstLaw n).real A = ∫ v in A, spherMarginal c n v
  test : ∀ w : V → ℝ, Measurable w → Integrable (fun x : Gas n => w (x 0)) (πN n) →
    shellMean n w = mean (spherMarginal c n) w
  slice : ∀ B : Set V, MeasurableSet B → ∀ i : Idx n, i ≠ 0 → ∀ w : V → ℝ, Measurable w →
    Integrable (fun x : Gas n => w (x 0)) (πN n) →
    Integrable (fun v => mean (spherConditional c n v) w) (firstLaw n) ∧
    (∫ x in hit B i, w (x 0) ∂πN n) =
      ∫ v in B, mean (spherConditional c n v) w ∂firstLaw n
  pair : ∀ B : Set V, MeasurableSet B → ∀ i j : Idx n, i ≠ j →
    ∀ f : V → V → ℝ≥0∞, Measurable (Function.uncurry f) →
    (∫⁻ x in hit B i, f (x i) (x j) ∂πN n) =
      ∫⁻ v in B, ∫⁻ w, f v w * ENNReal.ofReal (spherConditional c n v w) ∂volume ∂firstLaw n

def ProjectionFormula := ∃ c, ∀ᶠ n in atTop, ProjectionLaw n c

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {b : Profile} {γ : ℝ} {i j : Idx n}

/-- For N ≥ 4 the relative velocity of two different particles is a
three-dimensional projection with bounded density. -/
def DifferenceProjection : Prop :=
  ∀ n, 2 ≤ n → ∀ i j : Idx n, i ≠ j →
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (πN n).map (fun x => x i - x j) ≤ c • volume

/-- Dirichlet form theorem for finite jump measures with absolutely continuous
marginals. Here the finite family of jump measures is parametrized by maps
preserving the reference measure before weighting. Only the symmetrization
matters in the squared difference integral. -/
def FiniteJumpTheory : Prop :=
  ∀ (n : ℕ) (m : Model) (γ r : ℝ), 0 < r →
    ∀ (T : Idx n → Idx n → Gas n → V → Gas n) (K : Idx n → Idx n → Gas n → V → ℝ≥0∞),
    (∀ i j, i < j → MeasurePreserving (Function.uncurry (T i j)) ((πN n).prod angular) (πN n)) →
    (∀ i j, i < j → Measurable (Function.uncurry (K i j))) →
    (∀ i j, i < j → (∫⁻ x, ∫⁻ u, K i j x u ∂angular ∂πN n) ≠ ∞) →
    (∀ f : Gas n → ℝ, form m γ f =
      ENNReal.ofReal r * ∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ x, ∫⁻ u,
        K i j x u * ENNReal.ofReal ((f x - f (T i j x u))^2) ∂angular ∂πN n) →
    ∃ S : Operator n, BoundedHeat m γ S ∧ SpectralMeasure (form m γ) S

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Gaussian with mean u and scalar variance t > 0. -/
def bell (u : V) (t : ℝ) (v : V) :=
  (2 * π * t)^(-3/2 : ℝ) * exp (-‖v-u‖^2/(2*t))

def bellH (u : V) (t : ℝ) := (‖u‖^2 + 3*t - 3 - 3*log t)/2

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Basic normal integrals, in dimension three and with scalar variance.
The final field is the distribution of the difference of independent
normals, written with a reflected centered normal. -/
structure BellLaw : Prop where
  density : ∀ u t, 0 < t → Density volume (bell u t)
  center : ∀ u t, 0 < t →
    Integrable (fun v => bell u t v • v) ∧ (∫ v, bell u t v • v) = u
  energy : ∀ u t, 0 < t →
    Integrable (fun v => ‖v‖^2 * bell u t v) ∧ (∫ v, ‖v‖^2 * bell u t v) = ‖u‖^2+3*t
  entropy : ∀ u t, 0 < t → finiteRelative (bell u t) ∧ relative (bell u t) = bellH u t
  moment : ∀ k : ℝ, 1 < k → ∃ A : ℝ, 0 < A ∧ ∀ u t, t ∈ Ioc (0:ℝ) 2 →
    hasMoment (bell u t) (power k) ∧ mean (bell u t) (power k) ≤ A * (1 + ‖u‖^(2*k))
  difference : ∀ (u w : V) (t s : ℝ), 0 < t → 0 < s →
    ∀ φ : V → ℝ≥0∞, Measurable φ →
    (∫⁻ v, ∫⁻ z, φ (v-z) * ENNReal.ofReal (bell u t v * bell w s z)) =
      ∫⁻ z, φ (u-w-z) * ENNReal.ofReal (bell 0 (t+s) z)

end KacRelaxation.Soft

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

abbrev PairSpace := V × V

def scatter (z : PairSpace) (a : V) : PairSpace :=
  (post z.1 z.2 a,post z.1 z.2 (-a))

/-- Polar coordinates in the relative velocity, with the center fixed. -/
def PolarRefresh : Prop :=
  MeasurePreserving (Function.uncurry scatter)
    (((volume : Measure V).prod volume).prod angular) ((volume : Measure V).prod volume)

end KacRelaxation.Soft

end

namespace KacRelaxation

def rate (γ : ℝ) (b : Kernel) (v w u : V) : ℝ :=
  ‖v-w‖ ^ γ * b (InnerProductGeometry.angle (v-w) u)

def Angular (b : Kernel) : Prop :=
  Measurable b ∧ ∀ θ ∈ Icc (0 : ℝ) π, 0 ≤ b θ

def Lower (b : Kernel) (a m : ℝ) : Prop :=
  0 < a ∧ a ≤ π ∧ 0 < m ∧ ∀ θ ∈ Ioc 0 a, m ≤ b θ

def Upper (b : Kernel) (B : ℝ) : Prop :=
  ∀ θ ∈ Ioc (0 : ℝ) π, b θ ≤ B

def Cutoff (b : Kernel) : Prop :=
  Angular b ∧ (∃ a m, Lower b a m) ∧ ∃ B, Upper b B

/- The following propositions specify the goals. Definitions alone make no proof claim. -/

end KacRelaxation

end
