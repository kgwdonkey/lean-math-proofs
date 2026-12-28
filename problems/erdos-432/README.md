# Balance and additive energy in coprime sumsets

**Partial results toward [Erdős problem 432](https://www.erdosproblems.com/432) in Lean 4.19.0.** The unrestricted growth problem remains unresolved in this repository. No claim of priority or independent review is made.

Read [the Chinese handoff](docs/Overview.zh-CN.md) or [the proof guide](docs/Verified.md). The file [Erdos432Balance.lean](Erdos432Balance.lean) includes all the proofs and imports only Mathlib. The drafts in [the analytic notes](docs/README.md) contain further arguments offered for review. The only formal claims are the statements that Lean checks, with all of their hypotheses.

## Two unconditional results

Let $A,B$ be fixed infinite sets of natural numbers for which the **distinct values** of $A+B$ are pairwise coprime. Write $a,b$ for their counts in $[0,X]$ and $S(X)$ for the count of distinct sums in $[1,X]$.

* If for some $\delta>0$, at every sufficiently large cutoff either $\min(a,b)\le X^{1/2-\delta}$ or $\max(a,b)\ge X^{1/2+\delta}$, then $S(X)=o(X/(\log X)^m)$ for every fixed nonnegative integer $m$. The side witnessing the inequality can vary. **Large.force_balance** proves a sharper statement using powers of the logarithm. **Large.power_gap** gives this corollary.
* For all sufficiently large $X$, take any finite sets $U,V\subset[0,X]$ with the same coprimality condition. If $|V|\ge X^{0.4999999}$ then the number of ordered quadruples $u_1+u_2=u_3+u_4$ from $U$ is at most $|U|^2 X^{0.4999999}$. The cutoff is independent of the sets. See **Large.energy_saving**.

The names above omit the common prefix **Erdos432**. The combined theorem **Large.obstruction** gives a necessary property of any counterexample to the proposed universal bound. It does not rule out such a counterexample. Additional finite Fourier and averaging estimates appear in **Fourier.signed_local** and **Fourier.replace_cells**. The conditional lower-bound argument **Lower.l1_of_raw** still requires **Lower.RawSieve**.

## Reproduction and publication

Install elan, Python 3 and bash. In the extracted repository run

~~~sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
bash scripts/check.sh
~~~

The check script compiles with warnings treated as errors, audits 23 explicit axiom reports, and replays the module declarations in a fresh environment using Lean.Replay. [Inspect.lean](Inspect.lean) checks five signatures, including the expanded energy and sumset counts. See [verification.txt](verification.txt) for local results. The hosted workflow has not been run.

A suitable repository description is **Verified balance, energy and Fourier estimates for coprime sumsets**. This project was produced using GPT Astra 6.3 Pro, as identified by the project owner. Keep the partial status, attribution and review notes visible. [NOTICE.md](NOTICE.md) records provenance. The user has not assigned a general licence or author byline. The result is shared as a partial research artifact.
