# 1. Common upper bounds for fixed infinite pairs

> **Research draft.** [The proof guide](Verified.md) identifies the exact steps now checked in Lean and the remaining hypotheses. The entire analytic argument is still under review.

**Proposed argument for expert review.** The new draft spells out both comparison steps of the inverse sieve, the choice of scales between them, and the final arithmetic argument. It does not take the main theorem of the [Everglaise preprint](https://hexagonmath.org/2612.04483v1) as an established black box. That theorem assumes at most $(p+1)/2$ classes at **each** small odd prime. This is stronger than the averaged information available here. The comparison and recovery sections adapt internal arguments of that manuscript and require scrutiny in their own right.

Let a pair of infinite positive integer sets be admissible if the distinct elements of $A+B$ are pairwise coprime. Denote the counts in $[1,X]$ by $A(X),B(X),S(X)$ as in the [repository overview](../README.md).

## Upper bound under review

For every fixed admissible pair and every fixed $K>0$, we propose
$$
 S(X)\le A(X)B(X)=o\!\left(\frac{X}{(\log X)^K}\right).
 \tag{U}
$$
Allowing zero in a summand changes its own count by at most one, and does not affect the product estimate since both counts diverge. The lower constructions use positive coordinates.

## Consequence under review

For an arbitrary positive function $h$ on the positive integers, consider the following three assertions.

1. Every fixed admissible pair satisfies $S(X)=o(h(X))$.
2. Every fixed admissible pair satisfies $S(X)=O_{A,B}(h(X))$.
3. Some fixed $K,c>0$ satisfy $h(X)\ge cX/(\log X)^K$ eventually.

The proposed proof gives equivalence. By (U), 3 implies 1, which implies 2. If 3 fails, the construction in Section 7 produces a **single** admissible pair with $\limsup S(X)/h(X)=\infty$. The same implications apply to $A(X)B(X)$. Section 7 also explains why no countable sequence of fixed admissible pairs could dominate all the others under eventual constant factors. This concerns common upper bounds. It does not characterize all the functions realized as $\Theta(S)$ by a single infinite pair, or rule out individual maximal elements under eventual domination.

## Proof and review order

1. [Sections 2–3](Front.md) work with the reflection of one summand so the local condition is about coincidences. Check the uniform large sieve bounds and the second application of the collision estimate to popular differences.
2. [Section 4](Head.md) constructs exact half-size residue sets by independent random choices and proves the fixed-depth Fourier comparison. The required order is to fix the sufficiently large depth first and pass to large $X$ afterwards. The most delicate steps are (C5), the simultaneous congruence tests at repeated compensation primes, and the replacement of one bulk residue at a time. The result is a bias on shifted quadratic characters at most primes by reciprocal weight in a specified range.
3. [Section 5](Bridge.md) chooses three scales and a separate auxiliary weight, showing how to obtain the positive moment (45). [Recovery](Tail.md) derives a common rational shift and a large single quadratic population on each side. Check the coefficient estimate (48) and the order of conditioning in the moving character average. The final amplifier uses orthogonality over complete periods.
4. [Section 6](Split.md) excludes the two populations. Its finite obstruction is formalized. The implication from the analytic estimates to its hypotheses is laid out in §6.4.
5. [Section 7](Peaks.md) deals with arbitrary prescribed scales. Its [fixed-stage input](Lower.md) uses the published Polymath sieve theorems. This argument keeps the number of shifts fixed during each limiting estimate.
6. [Finite extremal estimates](Finite.md) distinguish the case of a prescribed smaller count from the case of two unbounded counts. The [explicit bound](Explicit.md) is fully formalized through formula (1). It supplies a lower bound with a choice of pair for each cutoff and cannot replace the single-pair argument in Section 7.

Only the statements in the [Lean file](../Erdos432Balance.lean) have kernel certificates. The paper arguments were developed and cross-checked with AI assistance. Independent human verification of the analytic chain remains outstanding.
