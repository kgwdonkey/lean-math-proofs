#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake env lean --version
lake env lean -DwarningAsError=true -o Erdos432Balance.olean Erdos432Balance.lean | tee "$work/axioms"
python3 - "$work/axioms" <<'PY'
import sys, re
from pathlib import Path
data = Path(sys.argv[1]).read_text()
names = re.findall(r'^#print axioms (\S+)$', Path('Erdos432Balance.lean').read_text(), re.M)
if len(set(names)) != 23:
    raise SystemExit("Unexpected number of declarations in the audit")
for name in names:
    report = re.search(re.escape(repr(name)) + r" depends on axioms:\s*\[([^\]]*)\]", data)
    if not report or not set(map(str.strip,report[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit("Unexpected axiom report for "+name)
PY
lake env lean --run Replay.lean
LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true Inspect.lean
