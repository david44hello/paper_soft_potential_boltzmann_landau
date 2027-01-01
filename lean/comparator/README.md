# Comparison settings

The standard comparison uses Lean 4.37.1 and nanoda. A further comparison ran the Lean default kernel, leanchecker-paranoid, lean4lean, con-leche, con-ron and two versions of nanoda (the bundled version and 0.4.32) on the solution export. All seven runs accepted it. These are runs on the same formal statements, with two runs of one checker family. The additional comparison used external checker commands with four workers for con-leche and con-ron. The exported challenge and solution were byte-identical across the two comparisons.

Comparator tests the types of the eleven named declarations and checks the definitions they use. It passes the solution export to each configured kernel for proof checking. These programs process the same logical evidence. In particular, agreement between them does not establish the truth of a hypothesis supplied as an argument.

The standard command in the [project instructions](../README.md) uses the supplied comparator configuration. To repeat the additional run, install the named programs for Lean 4.37.1. Use a copy of that configuration, remove `enable_nanoda`, retain the default kernel and supply this `external_kernels` object.

```json
{
  "leanchecker-paranoid": ["leanchecker-paranoid", "--from-export"],
  "lean4lean": ["lean4lean", "--import"],
  "nanoda": ["nanoda_bin"],
  "con-leche": ["con-leche", "--jobs=4"],
  "con-ron": ["con-ron", "--jobs=4"],
  "nanoda0432": ["nanoda-0.4.32/nanoda_bin"]
}
```

Set the last executable path to the separate 0.4.32 installation. Place the selected toolchain's bin directory first on PATH. From the project directory use `lake --no-cache comparator --config=PATH_TO_COPY`. Check the acceptance line for each kernel and the final successful exit.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See [LICENSE](../../LICENSE).
