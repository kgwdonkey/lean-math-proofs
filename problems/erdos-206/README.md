# Prescribing failures of greedy Egyptian underapproximation

An AI-assisted Lean 4 research artifact inspired by [Erdős problem 206](https://www.erdosproblems.com/206). The original almost-everywhere question was answered negatively by Vjekoslav Kovač; this project studies a separate strengthening. It does **not** claim to solve an open Erdős problem or establish priority. The mathematical interpretation and novelty have not received independent expert review.

## Result

For a real number x and a nonnegative integer k, `Egyptian.Best x k y` says that y is the largest sum strictly below x of k distinct positive unit fractions. A greedy step starts from a representation of the kth optimum and adds the smallest unused positive denominator that keeps the sum below x. Index 0 is the empty sum.

**Theorem (`Egyptian.prescribed_failures`).** For every set F of positive integers containing no two consecutive integers, there is a Liouville (hence transcendental) number 0 < x < 1 such that all kth optima exist and:

* If k is outside F, the same least denominator extends **every** optimal k-term representation to an optimal (k+1)-term representation.
* If k is in F, the difference between the (k+1)th and kth optimal values is not any unit fraction. Thus no optimal representation admits a greedy extension at that step.

The theorem provides a sufficient condition; it does not decide whether adjacent failures can occur. `Egyptian.prescribed_pattern` gives a construction `target` indexed by admissible Boolean sequences; `Egyptian.injective_target` proves distinct admissible sequences yield distinct reals. The example `Egyptian.not_eventually_greedy` fails at every odd step, with initial values checked by `Egyptian.first_failure`. See the [Chinese explanation and proof sketch](README.zh-CN.md) and the Lean declarations for the exact hypotheses and statements.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and Git, then run in the repository root:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true -o PrescribedFailures.olean PrescribedFailures.lean
lake env lean --run Replay.lean
```

The project pins Lean 4.19.0 and mathlib v4.19.0. `Replay.lean` rechecks the module's safe, non-partial declarations in a fresh environment with its dependencies loaded. It uses the same Lean kernel and does not replay all of mathlib. The supplied [verification record](verification.txt) reports a successful earlier Linux run, the source hash, and the five main declarations' axiom dependencies (`propext`, `Classical.choice`, `Quot.sound`). That run used an existing mathlib search path, not a fresh Lake installation. The record is an input artifact, not evidence of an independent reproduction. Lean checking verifies the formal statements relative to their dependencies; it does not by itself verify the intended informal interpretation or literature priority.

## Prior work and scope

* V. Kovač, [On eventually greedy best underapproximations by Egyptian fractions](https://arxiv.org/abs/2406.07218), *Journal of Number Theory* 268 (2025), 39–48: the original almost-everywhere assertion is false.
* Y. Shi, [A computable transcendental number without eventually greedy best Egyptian underapproximations](https://doi.org/10.5281/zenodo.23283007), with [Lean artifact](https://github.com/yuhangshi888/erdos-206-explicit-counterexample): an explicit example.
* [Erdős Problems #206](https://www.erdosproblems.com/206) and its [discussion](https://www.erdosproblems.com/forum/thread/206).

This artifact was produced with assistance from GPT Astra 6.3 Pro, as identified by the project owner, and is shared as research in progress for scrutiny. We welcome corrections concerning the formalization, interpretation, related work, and priority. No claim of independent mathematical review is made.
