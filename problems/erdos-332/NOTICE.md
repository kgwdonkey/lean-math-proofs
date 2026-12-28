# Statement provenance and reuse

The definitions `D_A`, `HasBoundedGaps` and the requested type of `erdos_332` come from [Formal Conjectures, ErdosProblems/332.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/332.lean), Copyright 2025 The Formal Conjectures Authors. The [Apache 2.0 licence](docs/LICENSE-FormalConjectures.txt) accompanies that material.

The local file uses standalone Mathlib imports and plain Lean declarations. It fills the open answer slot with a predicate constructed solely from colourings, translates, eventual membership and counts. It supplies the proofs and additional results. It omits upstream metadata attributes and the independent two-progression section. It does not import an upstream conjecture or use its proof placeholder. Do not import both files into one Lean namespace without renaming.

The project does not assign human authorship, affiliation or a repository-wide licence for the new material. The eventual publisher should settle those details with the owner. No upstream endorsement is implied.
