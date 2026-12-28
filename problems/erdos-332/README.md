# When do recurring differences have bounded gaps?

A proposed answer to [Erdős problem 332](https://www.erdosproblems.com/332), with a Lean 4 proof. The problem asks for sufficient conditions on a set of natural numbers. This repository gives a necessary and sufficient condition for arbitrary sets, an exact covering radius formula, and a separate sharp criterion for increasing sequences.

**Status on 28 December 2026.** The proofs below have passed local Lean checking and kernel replay. The interpretation of an open-ended problem requires mathematical review. No claim of priority, editorial acceptance, or prize eligibility is made. [Sources and scope](docs/STATUS.md) lists earlier sufficient conditions and the limits of the novelty check. This work was produced with AI assistance from GPT Astra 6.3 Pro, as identified by the project owner.

## Main result

Let $D(A)$ consist of the integer differences that occur for infinitely many ordered pairs of elements of $A$. Colour the nonnegative integers red or blue. Write $C_i$ for the nonnegative shifts $t$ such that all but finitely many elements of $A+t$ have colour $i$.

**The two-colour criterion.** The following are equivalent.

1. $D(A)$ has bounded gaps.
2. Every colouring satisfies $d^*(C_0)+d^*(C_1)\le 1$, where $d^*$ is upper Banach density.
3. The same inequality holds for all colourings whose blue class has natural density zero.

If the first statement fails, a **single** colouring with blue density zero makes both $C_i$ contain arbitrarily long intervals, so the sum is 2. Even an arbitrary fixed countable list of colourings can miss this obstruction.

For the quantitative version take two independently placed integer intervals $I,J$ of the same length $L$ in the nonnegative integers. The minimum covering radius of $D(A)$ in the integers is the least nonnegative $R$ for which every colouring and every such pair satisfy

$$
|C_0\cap I|+|C_1\cap J|\le L+R.
$$

Here the quantitative formula uses **all** colourings. When the covering radius is infinite no finite $R$ works.

## A direct test on the sequence

Write $A=\{a_0<a_1<\cdots\}$ and $g_i=a_{i+1}-a_i$. Assume that the upward jumps $g_{i+1}-g_i$ are bounded above, or that the downward jumps are. Then $D(A)$ has bounded gaps exactly when $\liminf g_i<\infty$.

The constant bound is sharp. For every nondecreasing unbounded $H$ with $H(1)\ge1$, there is a counterexample to the implication with $g_{i+1}\le g_i+H(g_i)$, even with infinitely many unit gaps. There is a downward counterpart.

For example, concatenate the gap lists $(1),(1,2),(1,2,3,4),\ldots$ whose lengths double. Every positive integer recurs as a gap. Every interval of length $m^2$ contains at most $6m$ points. This gives a zero-upper-Banach-density example covered by the direct test.

## Read or check

- [English proof](docs/PROOF.md) and [中文证明导读](docs/PROOF.zh-CN.md)
- [Single Lean source](Erdos332.lean) and [verification log](verification.txt)
- [Statement and provenance](NOTICE.md)

Install Lean through elan. Use a shell with Git, Python 3 and Bash. From the repository root run

```bash
lake update
lake exe cache get
bash scripts/check.sh
```

Lean and Mathlib are pinned to 4.19.0. The script compiles with warnings treated as errors, checks the axiom reports of 23 named results, and runs [Replay.lean](Replay.lean). Replay loads only the dependencies and asks the kernel to recheck the safe declarations of the compiled module. The script rejects extra axioms in the replay set. Local verification used a path manifest pointing to a preloaded Mathlib cache. The public Git dependency resolution and hosted CI still need a fresh run.

## Where to look in Lean

All public names below are in the namespace `Erdos332`.

| Theorem | Checked statement |
| --- | --- |
| `erdos_332`, `erdos_332_iff` | Original sufficient-condition implication and its converse, with an integer formulation of the test |
| `original_target` | Real-valued hypothesis and the fully expanded conclusion about infinitely many ordered pairs |
| `banach_iff`, `banach_all_iff` | Sparse and unrestricted upper Banach density tests |
| `exact_radius` | Exact test for every proposed covering radius |
| `universal_words`, `sparse_thick` | Simultaneous realisation with density-zero exceptional support |
| `countable_tests_fail` | No fixed countable family of tests suffices |
| `gaps_iff`, `gaps_sharp`, `jump_threshold` | Direct gap criterion and sharpness in both directions |
| `saw_syndetic`, `saw_sparse` | Explicit sparse example |
| `perturbation_sharp`, `universal_perturbation`, `perturbation_threshold` | Optimal loss of radius and the exact threshold for stability |
