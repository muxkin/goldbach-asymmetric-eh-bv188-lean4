#!/usr/bin/env python3
"""
Deterministic kernel axiom audit for all 24 headline theorems in GoldbachAsymmetric.
Asserts every theorem depends strictly on a subset of the 3 standard Lean 4 / Mathlib axioms:
  {propext, Classical.choice, Quot.sound}
with zero sorryAx, zero Lean.ofReduceBool / native_decide, and zero custom axioms.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_COUNT = 24


def main() -> None:
    repo = Path(__file__).resolve().parent.parent
    cmd = ["lake", "env", "lean", "GoldbachAsymmetric/AxiomAudit.lean"]
    print("Running:", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=repo, text=True, capture_output=True)
    sys.stdout.write(proc.stdout)
    sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        raise SystemExit(f"FAIL: lean exited with code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
    no_ax_pattern = re.compile(r"'([^']+)' does not depend on any axioms")

    seen: dict[str, set[str]] = {}
    for m in pattern.finditer(combined):
        thm = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        seen[thm] = axs
    for m in no_ax_pattern.finditer(combined):
        seen[m.group(1)] = set()

    if len(seen) != EXPECTED_COUNT:
        raise SystemExit(f"FAIL: expected {EXPECTED_COUNT} audited theorems, parsed {len(seen)}")

    bad = {thm: sorted(axs - ALLOWED) for thm, axs in seen.items() if not axs.issubset(ALLOWED)}
    if bad:
        raise SystemExit(f"FAIL: disallowed axioms detected: {bad}")

    print(f"PASS: all {len(seen)}/{EXPECTED_COUNT} theorems verified clean (only {sorted(ALLOWED)}).")


if __name__ == "__main__":
    main()
