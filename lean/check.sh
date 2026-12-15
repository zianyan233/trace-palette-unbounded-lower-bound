#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./locked bash -ec '
  lean --version
  lake build
  lake env lean -DwarningAsError=true TracePalettes.lean
  lake env lean Audit.lean
' 2>&1 | tee build.log
python3 - <<'PY' | tee -a build.log
import pathlib
import re

log = pathlib.Path("build.log").read_text()
names = re.findall(r"^#print axioms (\S+)", pathlib.Path("Audit.lean").read_text(), re.M)
results = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log))
if not names or set(results) != set(names):
    raise SystemExit("Axiom reports incomplete")
for name, axioms in results.items():
    if set(map(str.strip, axioms.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected dependencies for {name}")
for source in pathlib.Path(".").glob("*.lean"):
    if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b", source.read_text()):
        raise SystemExit(f"Unexpected proof escape in {source}")
print(f"Checked {len(names)} declarations. Only standard axioms occurred.")
PY
