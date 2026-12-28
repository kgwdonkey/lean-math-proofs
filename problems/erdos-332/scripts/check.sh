#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake env lean --version
lake env lean -DwarningAsError=true -o Erdos332.olean Erdos332.lean | tee "$work/axioms"
python3 - "$work/axioms" <<'PY'
import sys,re,pathlib
data = pathlib.Path(sys.argv[1]).read_text()
for thm in ['erdos_332', 'erdos_332_iff', 'exact_radius', 'banach_iff', 'banach_all_iff', 'unrestricted_iff', 'sparse_thick', 'obstruction_iff', 'universal_words', 'countable_tests_fail', 'gaps_iff', 'gaps_sharp', 'covers_perturb', 'bounded_perturb_iff', 'universal_perturbation', 'perturbation_sharp', 'original_target', 'qualitative_iff', 'of_not_null', 'jump_threshold', 'perturbation_threshold', 'saw_syndetic', 'saw_sparse']:
    match = re.search(r"'Erdos332\."+thm+r"' depends on axioms:\s*\[([^\]]*)\]", data)
    if not match or set(map(str.strip,match[1].split(','))) != {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected axiom report: '+thm)
PY
lake env lean --run Replay.lean
