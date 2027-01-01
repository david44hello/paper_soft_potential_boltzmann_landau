#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the reported dependencies of the compared theorems in the library."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
BANNED = re.compile(r"\b(?:axiom|sorry|admit|sorryAx|unsafe|native_decide|implemented_by|extern|"
                    r"csimp|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b")
REPORT = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.M)


def targets():
    config = json.loads((ROOT / "comparator.json").read_text())
    names = config["theorem_names"]
    if not names or len(names) != len(set(names)) or set(config["permitted_axioms"]) != STANDARD:
        raise ValueError("Invalid comparison targets or permitted axioms")
    with (ROOT / "CLAIM_MAP.tsv").open(newline="") as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        listed = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    if listed != names:
        raise ValueError("Comparison targets differ from the claim map")
    return names


def scan(count):
    for path in ROOT.rglob("*.lean"):
        if {".lake", ".git"}.intersection(path.relative_to(ROOT).parts):
            continue
        source = path.read_text()
        if path == ROOT / "RegistryChallenge.lean":
            source, found = re.subn(r"^  sorry$", "", source, flags=re.M)
            if found != count:
                raise ValueError("Unexpected number of open statements")
        hit = BANNED.search(source)
        if hit:
            raise ValueError(f"{path} contains {hit.group()}")


def parse(names, text):
    matches = REPORT.findall(text)
    if [name for name, _ in matches] != names:
        raise ValueError("Missing, repeated or out-of-order axiom report")
    entries = []
    for name, listing in matches:
        used = {part.strip() for part in listing.split(",")}
        if used - STANDARD:
            raise ValueError(f"Unexpected axiom for {name} {sorted(used - STANDARD)}")
        entries.append(f"| `{name}` | {', '.join(sorted(used))} |")
    return entries


def audit(names):
    probe = (ROOT / "PrintAxioms.lean").read_text()
    if re.findall(r"^#print axioms (\S+)$", probe, re.M) != names:
        raise ValueError("PrintAxioms and comparison targets differ")
    result = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout)
    result.check_returncode()
    rows = parse(names, result.stdout)
    header = ["# Library axiom audit", "",
              "The guide names the hypotheses of each theorem. See [the guide](WHAT_TO_READ.md).",
              "", "| Theorem | Lean axioms |", "| --- | --- |"]
    return "\n".join([*header, *rows, ""])


def test():
    valid = "'test' depends on axioms: [propext,\n Quot.sound]"
    parse(["test"], valid)
    for broken in ("", valid + "\n" + valid, valid.replace("propext", "sorryAx")):
        try:
            parse(["test"], broken)
        except ValueError:
            continue
        raise AssertionError("An invalid axiom report passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    for flag in ("--test", "--scan", "--markdown"):
        group.add_argument(flag, action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
        return
    names = targets()
    scan(len(names))
    if args.scan:
        return
    report = audit(names)
    path = ROOT / "AUDIT.md"
    if args.markdown:
        path.write_text(report)
    elif report != path.read_text():
        raise ValueError("The axiom report differs from AUDIT.md")


if __name__ == "__main__":
    main()
