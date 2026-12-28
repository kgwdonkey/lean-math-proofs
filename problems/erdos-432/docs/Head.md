# The fixed-depth Fourier comparison for the thinned residue sets

> **Research draft.** [The proof guide](Verified.md) identifies the exact steps now checked in Lean and the remaining hypotheses. The entire analytic argument is still under review.

This section derives the local bias conclusion starting from the distribution and energy bounds in [Front.md](Front.md). The transfer, the split into bulk, spectator and compensation primes, and the main estimates come from [Severin Everglaise, *On the inverse large sieve*, version 1, pp. 3–25](https://hexagonmath.org/pdf/2612.04483v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [submission record](https://hexagonmath.org/2612.04483v1) identifies it as primarily AI-generated with no human understanding declared. We give the argument here for the original, non-unit-variance functions, with explicit control of the substitutions in the two trees. The earlier comparison note in this project used other normalizations and restricted some sampling laws. This version uses the full bulk and log-cell laws. Selected finite estimates in A.0, E and F are now formalized. The full comparison remains a draft.

## A. Input and conclusion

Set $L=\log X$, $\ell=\log L$. Take odd primes with arbitrary fixed sets $R_p$ of size $h_p=(p+1)/2$. Write $e(t)=\exp(2\pi it)$, $e_d(t)=e(t/d)$,
$$
f_p(n)=\frac{p\mathbf1_{R_p}(n)-h_p}{p-h_p},\qquad
F_p(a)=p^{-1/2}\sum_{n\bmod p} f_p(n)e_p(-an).
$$
Then $F_p(0)=0$, $F_p(-a)=\overline{F_p(a)}$, $|f_p|\le 1+2/(p-1)$, $f_p^2=1+O(1/p)$ and $\mathbb E_a|F_p(a)|^2=J_p=(p+1)/(p-1)$.

**Claim.** For the lists defined below and sufficiently large fixed $k$, two conditions cannot hold along the same sequence $X\to\infty$.

1. The shifted Legendre means satisfy
   $$
   \delta_X=\max_{q\text{ spectator}}\max_{j\bmod q}
   |\mathbb E_{z\in R_q}\chi_q(z+j)|=o(1).
   $$
2. The smoothed moment of the half-list average $T$ below satisfies
   $$
   X^{-1/2}\sum_{n\in\mathbb Z}\Psi(n/X)T(n)^2\ge e^{-m}.
   $$

In particular no set of integers has to lie in all the $R_p$ for this claim. Applied with the deterministic realization in Section A.0, it rules out the failure of the local bias conclusion. Equivalently, for some fixed $\delta>0$ the reciprocal mass of primes in $L^{0.2}\le\log p\le L^{0.996}$ with $\max_j|\mathbb E_{n\in E}\chi_p(n+j)|<\delta$ is at most $10^{-5}\ell$ for all sufficiently large $X$ in that argument.

Take $k$ fixed throughout the limit. Constants denoted by $C$ in exponential bounds are absolute and may increase. Write
$$
m=2\lfloor k^4\ell/2\rfloor,\quad t=2\lfloor k^2\ell/2\rfloor,\quad
r_j=2^{j-1},\quad \Delta_0=30m\log k,\quad\Delta_j=80r_jm\log k,\quad
\log V_l=\sum_{i=0}^l\Delta_i+2^l\sqrt m .
$$

Use a smooth nonnegative cutoff $\phi_0$ supported in $[-1,1]$ with integer translates summing to one. A prime in a cell of centre $a$ has mass proportional to $\phi_0(\log p-a)/p$, with normalizing sum $(1+o(1))/a$ by the prime number theorem. Take independent labelled slots in each half-list.

* The $m/2$ bulk primes have mass proportional to $1/p$ on $L^{0.997}\le\log p\le L^{0.998}$. The normalizing sum is $\asymp\ell$ by Mertens.
* Each type $j=1,\ldots,k$ has $t/2$ spectator primes with mass proportional to $1/p$ on its own set, of reciprocal mass at least $10^{-7}\ell/k$. These sets are disjoint in $L^{0.2}\le\log p\le L^{0.996}$.
* One compensation prime per type has cell centre $w_j/2$. One large entry $x$ has law $\nu$, the product of two prime draws in separate cells with centres $G/2-2,G/2+2$.

Let $\Phi$ be the product of $\phi_0$ applied to the deviations of the sums of logarithms for the bulk and each spectator type from their respective centres $J/2$ and $D_i/2$. The centres from Section A.0 satisfy $6L^{0.998}\le J\ll m L^{0.998}$ and $0\le D_i\ll tL^{0.996}$. Use
$$
w_j=J+\sum_{i>j}(w_i+D_i)+\tfrac12\sum_{i<j}D_i-\Delta_j/r_j,\qquad
2G=L+\Delta_0-J-\sum_i(w_i+D_i).
$$
Then $w_j=(2^{k-j}+o(1))J$, $G=L/2+o(L)$, $U=e^G$, $x\asymp U$, $\nu(x)\ll L^2/U$. The ranges of all types are disjoint. Every prime exceeds $V_k=L^{O_k(1)}$. On the support of the group weights the product $R$ of two half-lists has $\log R=L+\Delta_0+O(k)$.

At $x=p_1p_2$ take $G_x(a)=F_{p_1}(a/p_2)F_{p_2}(a/p_1)$ if at least one factor has squared modulus at most $p_iX^{-\gamma}$, setting $G_x(a)=0$ elsewhere. Division modulo a prime or a composite always requires a unit denominator. Here $0<\gamma<10^{-3}$ is fixed as in Section A.0. Thus $G_x$ is supported on units, $G_x(-a)=\overline{G_x(a)}$ and $J_G(x)=\mathbb E_a|G_x(a)|^2\le J_{p_1}J_{p_2}$. The real half-list average is
$$
T(n)=\mathbb E\left[\Phi \left(x^{-1/2}\sum_{a\bmod x}G_x(a)e(an/x)\right)\prod_{p\ \mathrm{small}} f_p(n)\right].
$$
Small slots include all primes except the two large-entry factors, with multiplicities. Take a fixed real nonnegative Schwartz function $\Psi\ge\mathbf1_{[0,1]}$ with Fourier transform supported in $[-1,1]$. Such a function is obtained by squaring a suitably scaled real Schwartz function with compact Fourier support and nonzero value at zero. We take $\widehat\Psi(\xi)=\int_{\mathbb R}\Psi(u)e(-\xi u)\,du$.

### A.0. Checking the two inputs for the cleaned integer sets

We detail the random thinning and truncation so the use of the comparison can be checked without assuming either of the two principal propositions of the inverse-sieve draft. The following are the inputs from **Front.md**, with $B_0$ fixed. On either side translate the cleaned set $E$ into $[1,X]$ by an integer, translating its residue sets as well. The original intervals $[1,X]$ and $[-X,-1]$ each permit this with integral $X$.

* $N=|E|\ge\sqrt X/L^{B_0}$ and $\|\mathbf1_E*\mathbf1_E\|_2^2\le N^2X^{1/2-c_0}$, with $c_0>0$ fixed.
* For all odd $p\le Y=X^{1/4}/L^{B_0+10}$ we have $E\bmod p\subseteq S_p$. Write $s_p=|S_p|/p$, $u_p$ for the uniform probability on $S_p$, and $\mu_{p,E}$ for the empirical distribution of $E$ modulo $p$.
* With $w(p)=\log p/p$, we have
  $$
  \sum_{2<p\le Y} w(p)\big((s_p-1/2)^2+\|\mu_{p,E}-u_p\|_1^2\big)\ll_{B_0}\ell .
  $$
  This follows from (3) of **Front.md** by $\|v\|_1^2\le p\|v\|_2^2$ and $1/s+1/(1-s)-4=(2s-1)^2/(s(1-s))$. For the opposite side interchange the roles of the two sets before taking the complements and cleaning.

Suppose the local bias conclusion fails. For thresholds $1/i$ tending to zero choose a sequence of increasingly large counterexamples. Remove from the bad primes those with $|s_p-1/2|>\ell^{-3}$ or $\|\mu_{p,E}-u_p\|_1>\ell^{-1}$. Their reciprocal cost in the stated range is $O_{B_0}(\ell^7/L^{0.2})$. Hence there remains reciprocal mass at least $10^{-6}\ell$. Completing $S_p$ or taking a subset to get $R_p$ as described below costs at most $4|s_p-1/2|+2/p$ in $\ell^1$ distance of the two uniform laws. Thus condition 1 holds uniformly for all such choices on this remaining set. Form the $k$ disjoint spectator sets greedily, the overshoot in each group being at most $\exp(-L^{0.2})$.

Call only the primes violating $|s_p-1/2|\le\ell^{-3}$ irregular. Their total $w$-weight through $Y$ is $O_{B_0}(\ell^7)$. Choose each spectator centre $D_i/2$ by averaging the corresponding cutoff over integer translates. The sum of expectations is one and there are $O(tL^{0.996})$ possible translates. Each chosen expectation can therefore be taken at least $L^{-2}$. Set $J=2a$ and let $W_a$ denote the bulk cutoff. For $a\ge3L^{0.998}$ the sum of its expectations is $\gg\ell^{-4}$ because four initial logs exceeding $0.9L^{0.998}$ suffice. The normalizer of the upper tenth of the log range is bounded below by a constant by Mertens. For each $a$, $\mathbb E W_a\ll L^{-0.997}$ by conditioning on all but one slot and using the prime number theorem on a log interval of length two. There are $O(mL^{0.998})$ centres to consider.

The following deletions cost $o(\ell^{-4})$ in this sum of expectations.

* Centres with $\mathbb E W_a<L^{-2}$ cost $O(mL^{-1.002})$.
* If the probability of any irregular bulk draw after weighting by $W_a/\mathbb E W_a$ exceeds $\ell^{-2}$, weight lost over such centres is bounded by $\ell^2$ times the original probability of any irregular draw. This costs $O_{B_0}(m\ell^9/L^{0.997})$ by the partition of unity.
* Reject any centre where a compensation or large-entry cell gives irregular primes probability exceeding $\ell^{-2}$. For each such cell, at least $\gg\ell^{-2}$ of irregular $w$-weight is used, by its normalizer and $\phi_0\le1$. Each compensation cell centre is affine in $a$ with slope $2^{k-j}$, and both large-factor centres have slope $-2^{k-1}$. These follow by descending substitution for $w_j$. In each family a prime occurs in only $O(1)$ cells. Compensation logs are $O_k(mL^{0.998})=o(L)$, and $G/2+3\le L/4-L^{0.998}$ for large $X$, so the entire calculation lies below $\log Y$. Therefore only $O_{B_0,k}(\ell^9)$ centres fail this test, costing $O_{B_0,k}(\ell^9 L^{-0.997})$.

Fix a surviving centre. Set $Z=\mathbb E\Phi\ge L^{-2(k+1)}$. Under the temporary normalized law with weight $\Phi/Z$ the small slots contain an irregular prime with probability $o(1)$ by the preceding choices. Repetitions also cost $o(1)$ by the union bound over $O_k(\ell^2)$ pairs, the maximum atom $\ll_k\exp(-L^{0.2})$ and $1/Z\le L^{2(k+1)}$.

Choose the $R_p$ independently, completing small sets deterministically and thinning larger ones uniformly. For $n\in E$ the expected value of $f_p(n)$ is $1$ if $|S_p|\le h_p$, and $h_p(p-|S_p|)/(|S_p|(p-h_p))$ otherwise. For regular primes it is $1-O(\ell^{-3})$. For a repeated prime the expectation of its power is still constant on $E$ and bounded in modulus by the corresponding power of $1+2/(p-1)$. Thus the small-slot product averaged over the thinning and the normalized law is a constant $1+o(1)$ on $E$, since there are $O_k(\ell)$ slots. The average of the untruncated product at the two large factors is also $1+o(1)$ on $E$.

For clarity, write $\widehat\mu(\theta)=N^{-1}\sum_{n\in E}e(n\theta)$ and let $\mathcal D_x$ contain the discarded unit frequencies. At each prime at most $2X^\gamma$ coordinates can exceed the cutoff by Parseval. Thus $\sum_{x\in\operatorname{supp}\nu}|\mathcal D_x|\ll UX^{2\gamma}$. The additive large sieve on $\mathbf1_E*\mathbf1_E$ gives
$$
\sum_{x\in\operatorname{supp}\nu}\sum_{a\bmod x}^{*}|\widehat\mu(a/x)|^4
\ll (X+U^2)\|\mathbf1_E*\mathbf1_E\|_2^2/N^4
\le X^{1/2-c_0+o(1)} ,
$$
where the star selects units, hence distinct reduced fractions. At each $x$ the absolute loss in the mean over $E$ is bounded by $2(\sum_{a\in\mathcal D_x}|\widehat\mu(a/x)|^2)^{1/2}$ by normalized Parseval and Cauchy–Schwarz. Averaging over $\nu$ and applying Cauchy–Schwarz twice bounds the loss by
$$
2\|\nu\|_\infty^{1/2}
\left(\sum_x|\mathcal D_x|\right)^{1/4}
\left(\sum_x\sum_{a\bmod x}^{*}|\widehat\mu(a/x)|^4\right)^{1/4}
\le X^{-(c_0-2\gamma)/4+o(1)}=o(1)
$$
when $0<\gamma<\min(c_0/10,10^{-3})$. This is uniform over the thinning.

The two large-prime ranges are disjoint from the small primes. The large factor is therefore independent of the small-slot average under both the list draws and the thinning. Since the latter average is constant on $E$, we can extract it before using the mean truncation bound. Consequently $\mathbb E_R\mathbb E_{n\in E}T(n)=(1+o(1))Z$. There exists one fixed realization with mean at least $Z/2$, still satisfying condition 1. By Cauchy–Schwarz and $\Psi\ge\mathbf1_{[0,1]}$,
$$
X^{-1/2}\sum_n\Psi(n/X)T(n)^2
\ge N Z^2/(4\sqrt X)\ge\tfrac14 L^{-B_0-4(k+1)}\ge e^{-m}.
$$
The last step holds for fixed $k$ large in terms of $B_0$. This is condition 2. All estimates from this point on use the original independent priors with $\Phi$ left unnormalized.

### A.1. Discrepancy of the large entry

For $\rho=\gamma/200$, outside a set of $y$ of $\nu$-mass $O(X^{-\rho})$,
$$
U^{-1}\!\sum_{\substack{x\in I,\ x\equiv a\bmod M\\(x,y)=1}}
 |G_y(b/x)|^2
=J_G(y)\frac{|I|}{UM}+O(X^{-\rho}).
\tag{C1}
$$
Here $I\subset[e^{-5}U,e^5U]$ is an interval, $M\le X^\rho$ and $b$ is a nonzero rational of height at most $X^\rho$. For every $y$ the left side is bounded absolutely by a bounded number of complete periods.

To see this, put $\lambda_p(u)=|F_p(u)|^2/p$ and
$$
T_p(z)=\sum_{\substack{u\ne 0\bmod p\\\lambda_p(u)\le X^{-\gamma}}}
 \lambda_p(u)e_p(z/u).
$$
Orthogonality gives $\mathbb E_z|T_p(z)|^2\le J_pX^{-\gamma}$. Split retained frequencies by the first of the two factors satisfying the cutoff. On each part, say $y=pD$ with passing prime $p$, the two restrictions are independent in the Chinese remainder coordinates. With $u=t/D\bmod p$, the $p$-part of $e_y(z/t)$ is $e_p(z/(uD^2))$. Thus this part of the sum of $|G_y(t)|^2e_y(z/t)/y$ over unit $t$ is bounded in modulus by $J_D|T_p(z/D^2)|$. For fixed nonzero rational $z$ of height at most $X^{10\rho}$, its numerator and denominator are units at both factors. Since $U/p\asymp p$, summing over all integers $D\asymp U/p$ coprime to $p$ and using the at-most-two-to-one map $D\mapsto z/D^2\bmod p$ per period gives
$$
\sum_p\sum_{D\asymp U/p,\ (p,D)=1}|T_p(z/D^2)|^2
\ll U X^{-\gamma}\sum_p p^{-1}\ll U X^{-\gamma}.
$$
Here $p$ ranges over its cell. By $\nu(y)\ll L^2/U$, Markov and a union bound, both such terms are $\le X^{-11\rho}$ simultaneously for all these $z$ outside mass $O(L^2X^{42\rho-\gamma})$.

Push the measure $|G_y(t)|^2/y$ on units to $M^{-1}(b/t-a)\bmod y$. Its Fourier coefficients of orders $1\le |h|\le X^{4\rho}$ are bounded by $O(X^{-11\rho})$ by taking $z=hb/M$, with an irrelevant unit complex phase. The Erdős–Turán inequality gives interval discrepancy $O(X^{-3\rho})$ for this bounded mass measure. Apply it to the consecutive integers $n$ satisfying $x=a+Mn\in I$, covering at most $O(1)$ periods, and multiply by $y/U\asymp1$. The number of integers is $|I|/M+O(1)$. This proves (C1).

### A.2. Initialization

Expand the moment in condition 2 with two independent half-lists. If a prime repeats, the product of the distinct primes is below $X$ since even the smallest prime exceeds $\exp(\Delta_0+O(k))$. Poisson summation leaves only the complete mean. This vanishes if any prime appears only once, because each transform has only unit frequencies. For any nonzero contribution both large moduli must therefore coincide. The complete mean is $O(1)$ by Parseval at the large modulus and $\prod_{\text{small slots}}(1+2/(p-1))\le 2$ for large $X$. For a singleton from one large entry, every retained frequency has nonzero projection onto that coordinate, so its complete mean also vanishes. Put $b_0=m+kt+2k+2$. With the large modulus counted as a single slot, the prior of an ordered list is at most
$R^{-1}\ell^{-m-kt}\exp(Cm+O_k(1))$
by the bounds on the priors. Indeed $kt\log(Ck)=O(m)$ and $k\log L=O(m)$. If $Q$ is the product of distinct entries then $R^{-1}\le R^{-1/2}/Q$. The sum of $1/Q$ over all such lists is at most $\sum_{i\le b_0} i^{b_0}(C\ell)^i/i!\le b_0^{b_0}e^{C\ell}$ since all available entries have total reciprocal mass $O(\ell)$. Poisson summation of the constant mode contributes $\sqrt X\,\widehat\Psi(0)$, and its product with $R^{-1/2}$ is $O(\exp(-\Delta_0/2+O(k)))$. The total repeated contribution is at most
$\exp(-\Delta_0/2+(4+4/k)m\log k+Cm+o_k(m))=o(e^{-m})$.

For lists with pairwise coprime entries use the transform
$\mathcal F_R(s)=\prod_{a\in R}\mathcal F_a(s/(R/a))$,
where a list also denotes its product. Here the factors are $G_a$ at a large entry, $F_a$ at an active small prime, and $1$ at an inactive prime. All are active initially. At all stages incompatible lists are given weight zero, without changing their sampling law. Poisson summation gives

$$
\eta_l=\mathbb E\sum_{0<|s|\le V_l}\mathcal F_R(s) A_l(s),\qquad
A_0(s)=\sqrt{X/R}\,\widehat\Psi(-sX/R)\Phi_1\Phi_2,\qquad
|\eta_0|\ge e^{-2m}.
\tag{C2}
$$

Here for $l=0$ the two half-lists are taken together. The cutoff follows from $R/X\le V_0$ and the zero frequency vanishes. The definitions for subsequent $l$ follow next.

## B. Recursion

At level $j-1$ there are two large entries $x,y$. The other slots and their target log products are as follows, with rows indexed by $i$ interpreted separately for each type.

| Slots | Number | Target |
| --- | ---: | ---: |
| Bulk | $r_jm$ | $r_j J$ |
| Compensation $i\ge j$ | $2r_j$ | $r_j w_i$ |
| Active spectators $i\ge j$ | $r_jt$ | $r_jD_i$ |
| Inactive spectators $i<j$ | $r_jt/2$ | $r_jD_i/2$ |

For a group of small primes, a letter denotes both the labelled tuple and its product according to context. Each row has error $O(r_j)$ on the group cutoffs. Let $d$ be the type $j$ spectators and $u$ the type $j$ compensation primes. Write $P=xu$ and let $H$ consist of all other entries including $y$, excluding $d,P$. Then $R=dPH$, and

$$
\log u=r_j w_j+O(r_j),\qquad
\log H=T_j+O(kr_j),\qquad T_j=G+r_jw_j+\Delta_j .
$$

The last identity follows from the choice of $w_j$. We allow arbitrary positive integers as large entries in coefficients, requiring every list at every node to be pairwise coprime and both its large entries to be units modulo every frequency in its subtree. These tests are automatic for actual large samples as far as the frequency restriction is concerned. No large transform is required at a substituted integer.

For fixed $d,x,u$ group the terms of $\eta_{j-1}$ according to $a=v/H\bmod P$. Write

$$
B_a=\mathbb E_H\sum_{\substack{0<|v|\le V_{j-1}\\v\equiv aH\bmod P}}
 \mathcal F_H(v/(Pd))\,\mathcal F_d(v/(PH))\,A_{j-1}(v;d,x,u,H).
$$

Thus $\eta_{j-1}=\mathbb E_{d,x,u}\sum_a\mathcal F_P(a/d)B_a$. By the Chinese remainder theorem the mean square in $a$ of the first factor equals $J_G(x)\prod_{p\mid u}J_p\le 2$ for compatible actual samples. The implied absolute constant in (C3) absorbs the two. Take a nonnegative smooth $\psi$ supported in $[-4,4]$ and one on $[-3,3]$. Jensen and Cauchy–Schwarz followed by $x\nu(x)\le CL^2\psi(\log x-G)$ give

$$
(CL^2)^{-1}|\eta_{j-1}|^2
\le\mathbb E_{d,u}\sum_{x\ge1}u\,\psi(\log x-G)\sum_{a\bmod xu}|B_a|^2
=\mathcal D_j+\eta_j .
\tag{C3}
$$

To see the equality expand the square with child frequencies $v,w$ and lists $H_+,H_-$. Expanding only after replacing the positive outer measure is essential. The congruence is $vH_-\equiv wH_+\pmod{xu}$. Integer equality defines the nonnegative diagonal $\mathcal D_j$, a sum of absolute squares indexed by the exact fractions. Since the fractions are reduced, equality requires $v=w$ and $H_+=H_-$ as products. Otherwise

$$
vH_- -wH_+=s x u,\qquad 0<|s|\le 2V_{j-1}e^{\Delta_j+O(kr_j)}\le V_j .
$$

A common prime of $H_+,H_-$ would be bigger than $V_j$, coprime to $xu$ and divide $s$, impossible. Reduction modulo the two products gives $v/(Pd)=s/(dH_-)$ modulo $H_+$ and $-w/(Pd)=s/(dH_+)$ modulo $H_-$. By conjugate symmetry the minus sign converts the conjugated transform on $H_-$ to its unconjugated form. Thus the two corresponding transforms combine to give $\mathcal F_{dH_+H_-}(s)$ with $d$ now inactive. The parent list is $(d,H_+,H_-)$. Its coefficient is

$$
A_j(s)=\sum_{v,w}\mathbb E_u
 u\,\psi(\log x-G)\,
 \mathcal F_d(v/(xuH_+))\,\overline{\mathcal F_d(w/(xuH_-))}
 A_{j-1}(v;d,x,u,H_+)\overline{A_{j-1}(w;d,x,u,H_-)} ,
\tag{C4}
$$

where $0<|v|,|w|\le V_{j-1}$ and $x=(vH_- -wH_+)/(su)$ must be a positive integer. This is an exact reindexing since each quotient specifies a unique $x$ and a unique common $a$. At this stage the two new large entries are actual samples, so imposing the subtree frequency conditions at their new root removes no terms. Conversely the child tests enforce precisely the old restrictions on $x,u,d,H_\pm$. The bound on $s$ uses $\log(V_j/V_{j-1})=\Delta_j+r_j\sqrt m$. Use the tests stated above on every recursive term. The same $u$ occurs in both children, with independent internal choices in the two coefficient expansions. The table follows by induction since $H$ doubles, $u$ disappears and $d$ occurs once with the old cutoffs on the same labels. There are $2^l$ leaves for a level $l$ expansion. Each bulk slot belongs to one leaf. Each inactive spectator contributes one pair of local transforms at its own level. Inside $\mathcal F_d$ in (C4) the old active status is used. After this split in the expansion downwards the primes of $d$ remain active in both children.

## C. Comparison and its application

Fix level $l$ and let $r=2^l$. Write the two large entries as $x,y$, the product of top small primes as $C_s$ and its inactive spectator part as $D$. The subscript on $C_s$ means small. Use the measure $U^{-1}\psi(\log x-G)$ on integers $x$ and the original independent priors elsewhere. Compare two assignments of the top values to the labels. There are two cases.

* At $l=k$ permute the bulk slots only. Take $\mathcal A$ to consist of all bulk slots and put $K=1$.
* At $l=j-1$ in the diagonal case keep $x,u,d,y$ fixed and permute the small slots in $H$ within their types. Let $\mathcal A$ consist of the active small primes in $H$ and the primes in $d$. Take $K=e^{T_j-r_j w_j}u/H$.

Put
$$
\mathcal W=\mathbf1_{(x,y)=1}|G_y(s/(xC_s))|^2
\prod_{a\in\mathcal A}|F_a(s/(xy(C_s/a)))|^2 .
$$
Impose coprimality of the list. Two assignments match if the induced relabelling carries each entire bulk leaf to an entire leaf. The estimates to be proved are

$$
\begin{aligned}
\mathbb E\sum_{0<|s|\le V_l}\mathcal WK |A_l^{(1)}(s)|^2
 &\le \exp(r\Delta_0+Crm+o_k(m)),\\
\left|\mathbb E\sum_{0<|s|\le V_l}\mathcal WK A_l^{(1)}(s)\overline{A_l^{(2)}(s)}\right|
 &\ll_{k,N}L^{-N}\quad\text{for unmatched assignments}.
\end{aligned}
\tag{C5}
$$

The second inequality permits a multiplier of modulus at most one depending on nonbulk top values except $x$. The exponent constant in the first is independent of $k$. We first deduce the contradiction from (C5).

For the diagonal in (C3), equality of the products $H$ forces equal large moduli and permutations within types, by disjoint ranges and unique factorization. For a given first list, each permuted second list has probability $c_H/H$, where
$$
c_H\le L^2 (CL)^{O(kr)}(C/\ell)^{rm}(Ck/\ell)^{n_s},
\qquad n_s\le krt
$$
and $n_s$ counts spectators in $H$. The bulk portion of $c_H$ is a constant since the bulk law on its support is proportional to $1/p$. The normalized $c_H$ is an allowed multiplier. Switching the outer $x$ sum to the measure in (C5) gives $Uu/H=e^{-\Delta_j}K$. The transform of $xu$ has disappeared. The remaining common squared transform is precisely $\mathcal W$. For unmatched assignments the sum costs $O_{k,N}(L^{-N})$ for any desired $N$, by initially increasing $N$ in (C5). Indeed $(rm)!\ell^{-rm}$ and $n_s!(Ck/\ell)^{n_s}$ are $L^{O_k(1)}$. For matches there are at most $r!(m!)^r n_s! O_k(1)$ permutations. By Cauchy–Schwarz and the first estimate,

$$
\mathcal D_j\le
\exp(-\Delta_j+r\Delta_0+(4\log k+C)rm+o_k(m))+O_{k,N}(L^{-N}).
$$

Here $(m!)^r(C/\ell)^{rm}\le e^{(4\log k+C)rm}$ and $n_s!(Ck/\ell)^{n_s}\le e^{Crm}$ since $\log r\le k\log2$ and $kt\ll m/k$. Taking $k$ sufficiently large and then $N$ large gives $\mathcal D_j\le e^{-12r_jm}$. From (C3) and (C2), inductively
$-\log|\eta_l|\le2^l 2m+(2^l-1)\log(2CL^2)<4\cdot 2^l m$.

At the last level randomly permute all $rm$ bulk entries. This leaves the joint law and regular transform invariant, so $A_k$ can be replaced by its permutation average. Apply Cauchy–Schwarz to the expectation and sum, with just the transform of $x$ in the first factor. Its second moment costs $O(L^2 V_k)$ by bounding the $y$ prior by $CL^2/U$ and using complete periods in $y$ and Parseval, since $s$ and $C_s$ are units at $x$. In the second factor bound the $x$ prior by $CL^2$ times the measure of (C5) before expanding the square. Two independent assignments match with probability $r!(m!)^r/(rm)!\le\exp(-rm\log r+rm+O_k(1))$. Hence
$$
|\eta_k|^2\ll L^4V_k\exp(-rm\log r+r\Delta_0+Crm+o_k(m))+O_{k,N}(L^{-N}).
$$
The leading exponent after including $L^4 V_k$ and dividing by $rm$ is at most $-k\log 2+140\log k+C+o_k(1)$. For sufficiently large fixed $k$ this contradicts the propagated lower bound. It remains to prove (C5).

## D. Averaging the integer at the top

Fix the two assignments and all frequencies in the expansions (C4). Use independent internal draws in the two expansions, also when evaluating a norm. There are $2lr$ internal compensation slots in total. Group their equal values into classes with distinct representatives $b$ and multiplicities $n_b$. Values of different types cannot coincide, and within one node the compensation primes must be distinct. The number of allowed equality patterns is $O_k(1)$. No internal type is present in the top compensation slots. Put $F$ equal to the product of all absolute frequencies in the two trees, counting the common root twice, and $Q=F^2=L^{O_k(1)}$.

At each split write $X_+,X_-$ for its two large entries, $M_+,M_-$ for the two bulk products and $C_+,C_-$ for the remaining small parts of $H_\pm$. Then the entry restored as the first large entry of both children is
$$
p=\frac{N_0}{su},\qquad N_0=vX_-C_-M_- -wX_+C_+M_+ .
\tag{C6}
$$
The second large entry in a child is $X_+$ or $X_-$. Thus all large entries are rational linear forms in $x,y$. Here $p$ need not be prime.

Write $P=(P_1,\ldots,P_{rm})$ for the bulk values and $\xi=(\log P_i)_i$. Let $\Omega(z,\xi)$ be $K$ times all the leaf coefficients and internal smooth cutoffs in the two expansions with the required conjugations. Evaluate (C6) in real numbers with $x=Uz$ and put the weight zero when a restored entry is nonpositive. The outer $\psi(\log z)$ stays separate. For $e^{-4}\le z\le e^4$,
$$
\|\Omega\|_\infty\le A_*=\exp(-r\Delta_0+O(kr)),\qquad
\|\partial_z\Omega\|_\infty+\max_i\|\partial_{\xi_i}\Omega\|_\infty\le B_*=L^{O_k(1)}.
\tag{C7}
$$
Indeed each of $2r$ leaves contributes $\sqrt{X/R}=\exp(-\Delta_0/2+O(k))$ and $K\le\exp(O(kr))$ on support. For derivatives divide each large entry by $U$. The coefficients in (C6) and their first log derivatives are $O(V_{j-1}\exp(\Delta_j+O(kr_j)))$ at a level $j$ node, since the small-product cutoffs alone give $\log(C_\pm M_\pm/u)=\Delta_j+O(kr_j)$. No slot occurs twice in one child bulk product. There are at most $k$ substitutions along a path. On the cutoffs all normalized entries are bounded above and away from zero. The same support bounds apply to derivatives of the cutoffs. This proves (C7) by the product and chain rules, including smooth extension by zero.

The remaining restrictions, apart from $(x,y)=1$ and distinctness of the top small primes, are residue tests in $x$ of modulus
$$
M_* = Q C_s\prod_b b^2.
$$
All the displayed factors, with $C_s$ split into primes, are pairwise coprime. Require $(x,C_s)=1$ at the start. At each node test the two large entries for coprimality to all frequencies below and including that node. At every split also test

1. $s\mid N_0$.
2. $b\mid N_0$ and $b^2\nmid N_0$ for each $b\mid u$ prime.
3. $p\not\equiv0\bmod q$ for every prime $q\mid d$.

These suffice by induction. Given a coprime parent list, $H_+,H_-$ are coprime, $(v,H_+)=(w,H_-)=1$, and hence $(N_0,H_+H_-)=1$. The first two tests ensure integrality, $(p,u)=1$ and $(pu,H_+H_-)=1$. The third gives $(p,d)=1$ and the remaining conditions follow by inheritance or disjoint types. Conversely every test is forced by the recursion. For frequency tests the modulus $Q$ supplies twice the total valuations of all frequencies. Along a path only division by $s$ can lose those digits and at most half the supply is used. Before testing an internal $b$ no ancestor denominator uses $b$. At spectator primes all denominators are units. Thus the three groups of tests make sense separately on their respective coordinates. The test $s\mid N_0$ and the frequency unit tests give an indicator $I_f$ depending on $x\bmod Q$. For the third test combine the indicator with its pair of transforms in (C4), denoted $h_{i,q}$ for history $i$ and set to zero at failure. Include the internal conjugations but keep the outer conjugation of the second history separate.

All of $M_*$, $\prod b^{n_b}$ and the maximum absolute value of the periodic factors except $|G_y|^2$ are $X^{o(1)}$ by the prime ranges and $|F_a|\le 2\sqrt a$. Apply (C1) with modulus $M_*$ and rational $s/C_s$ to integrate against $\psi(\log z)\Omega(z,\xi)$ by partial summation in each residue class. Averaging over $y$ gives total error $O(X^{-\rho+o(1)})$, including exceptional $y$ by the uniform bound in (C1). The total remains negligible after restoring the explicit factors, averaging all priors and summing $L^{O_k(1)}$ choices of frequencies. In the main term the measure becomes $J_G(y)\psi(\log z)\,dz$ and the residue coordinates of $x$ are independent uniform. Each active top prime in $\mathcal A$ contributes exactly $J_a$ by the unit restriction, vanishing at zero and Parseval. Indeed the transform argument is a unit constant times $1/x$ there. The product over all such nonbulk primes is at most two, and the bulk product is $1+O(rm\exp(-L^{0.997}))$. An active prime outside $\mathcal A$ contributes $1-1/a$. Each $q\mid D$ contributes the average of $h_{1,q}\overline{h_{2,q}}$ on units with factor $1-1/q$. We keep the average of $I_f$ modulo $Q$.

Consider a compensation representative $b$. Each occurrence requires the exact valuation one for a linear form $\alpha_i x+\beta_i y$ at $b$. Its row is nonzero modulo $b$ because the earlier substitutions (C6) are invertible as two-by-two matrices there. Their nonzero first-row entries are units since all other compensation types, top small entries and frequencies are prime to $b$. The second row selects one coordinate. Repetitions of the same compensation value can occur across two histories or different nodes at the same level. They cannot lie on a common root-to-leaf path, since types are disjoint and occur at one level only. The numerator at the node also has two unit coefficients before the substitutions. Since $y$ is a unit, the simultaneous probability is therefore
$$
 b^{-1}\theta_b(1-\delta_b),\qquad 0\le\delta_b\le n_b/b,
$$
where $\theta_b$ requires all $\alpha_i$ nonzero and all row minors zero modulo $b$. Indeed these conditions give a common class modulo $b$, with at most one forbidden lift per occurrence modulo $b^2$. Combining with $b^{n_b}$ and priors $\mu_i$ gives weight $b^{n_b-1}\prod_i\mu_i(b)\le(CL)^{n_b-1}\mu_1(b)$. Thus absolute errors may be averaged over independent representative priors for a cost $\exp(Ckr\ell+O_k(1))$.

For fixed nonbulk choices and frequencies, $\alpha_i$ and the minors are polynomials in the labelled $P_i$ over $\mathbb F_b$ of degree $O_k(m)$ from (C6). Replace each zero test by the test for the polynomial being identically zero, and each nonzero test by its negation. A nonzero polynomial of degree $d$ vanishes on independent draws of maximum atom $\lambda$ with probability at most $d\lambda$, by induction in the variables using its leading coefficient. Here reduction modulo $b$ is injective on bulk values, with $\lambda\ll\exp(-L^{0.997})$. We may therefore perform all these replacements, replace $1-\delta_b$ and the bulk $J$ product by one and allow repeated labelled bulk values. This does not require a decision that a particular minor is a nonzero polynomial. In either case the new indicator is independent of the bulk primes once the other data are fixed. The total error is $O_{k,N}(L^{-N})$ for all fixed $N$. In fact the collision probability is at most $(rm)^2\lambda$, $\log b\ge2L^{0.998}$, and even the trivial spectator bound $\prod_{q\mid D}16q^2\le\exp(O_k(mL^{0.996}))$ is absorbed. The residue expressions extend to coinciding bulk values without referring back to the recursion.

Consequently, after fixing $z$, $x\bmod Q$, the unit residues $x\bmod q$ for $q\mid D$, and the nonbulk data, the only remaining bulk average is
$$
\mathbb E_P \Omega(z,\log P)\ I_f(P\bmod Q)\
 \mathcal H_1(P\bmod D)\overline{\mathcal H_2(P\bmod D)},\qquad
\mathcal H_i=\prod_{q\mid D}h_{i,q}.
\tag{C8}
$$
The outside factors consist of $J_G(y)$, the nonbulk active-prime product, the unit proportions $1-1/q$, the compensation weights with their modified zero tests and possibly the bounded multiplier. The first three products are bounded by an absolute constant. For absolute errors we discard the modified zero tests, use the compensation domination above and integrate against the bounded mass $\psi(\log z)\,dz$. In particular this procedure leaves the original independent spectator priors with at most restrictions of distinctness, with no conditioning on survival of any test. In (C8) the joint indicator $I_f$ is the product of the two individual indicators. Each history uses its own $r$ leaf products in the residue factors. This follows directly from (C6).

## E. A local cancellation under ideal uniform residues

Give all bulk slots independent uniform unit residues modulo $D$, independently of all other data. The different primes then separate. For $q\mid D$, follow the branch containing $q$ until its unique split as part of $d$. Before this split one child product contains $q$ and the other does not, so the restored entry is a unit modulo $q$. At the split both child products are units. On the event $p\ne0\bmod q$, up to conjugation the local pair is $F_q(a)\overline{F_q(b)}$ with
$$
a=\frac{v}{(d/q)puH_+},\qquad b=\frac{w}{(d/q)puH_-},\qquad
a-b=\frac{s}{(d/q)H_+H_-}=\alpha,\qquad a/b=\frac{vH_-}{wH_+}.
$$
The ratio $1$ is invalid and gives pair value zero. At an ancestor where $q\mid H_+$, reduce $vH_- -wH_+=spu$ modulo $q$ and divide by $pu\,d(H_+/q)H_-$ to identify the positive-child argument with the parent argument. For $q\mid H_-$ the negative-child argument acquires a minus sign. Thus $\alpha$ is up to sign the top frequency divided by $xy(C_s/q)$, so it is uniform among units as the bulk values vary. This calculation requires no congruence or coprimality test at any other prime. Fix all bulk values outside this node and the total product inside it. The ancestor substitutions and $\alpha$ stay fixed. Multiplying one child product by $z$ and the other by $z^{-1}$ multiplies the ratio by $z^{-2}$. Hence for a uniform unit $z$ the ratio is uniform on a coset of squares.

For fixed $\alpha\ne0$ the ratio $\lambda\ne1$ gives $a=\alpha\lambda/(\lambda-1)$ and $b=a-\alpha$. Averaging on the coset gives
$$
\frac1{q-1}\sum_a (1\pm\chi_q(a)\chi_q(a-\alpha))
 F_q(a)\overline{F_q(a-\alpha)}.
$$
The zero terms at $a=0,\alpha$ follow from $F_q(0)=0$. For the term without characters orthogonality gives numerator $\sum_{z\bmod q} f_q(z)^2e_q(-\alpha z)=O(1)$ for $\alpha\ne0$. For the other put $g(a)=\chi_q(a)F_q(a)$ and $\widehat g(j)=\mathbb E_a g(a)e_q(-ja)$. A quadratic Gauss sum gives
$$
|\widehat g(j)|=\left|\mathbb E_z f_q(z)\chi_q(z+j)\right|
=J_q\left|\mathbb E_{z\in R_q}\chi_q(z+j)\right|\le J_q\delta_X.
$$
The correlation $c(\alpha)=\mathbb E_a g(a)\overline{g(a-\alpha)}$ has Fourier coefficients $|\widehat g(j)|^2$. Consequently
$$
\mathbb E_\alpha |c(\alpha)|^2=\sum_j|\widehat g(j)|^4
\le J_q^3\delta_X^2.
$$
Write $R_q(\alpha)$ for the sum of the absolute values of the two parts of the coset average. Including the conversion from $q$ to $q-1$ in the normalization gives $\mathbb E_{\alpha\ne0}R_q(\alpha)^2\ll q^{-2}+\delta_X^2$. This estimate permits the sign of the coset to depend on all the original residues. Also the second moment of one pair is $O(1)$. Indeed each valid pair $(a,b)$ fixes $\alpha$ and the ratio, giving probability at most $2/(q-1)^2$, and $\sum_a|F_q(a)|^2=qJ_q$. This last bound only requires independent uniform leaf products, since it uses one free child product conditional on its parent and the outside leaf products.

For an unmatched permutation two slots in one second-side leaf occur in different first-side leaves. Multiply their unit residues by $z,z^{-1}$. This preserves the ideal law, all second-side leaf products and the total product in the lowest common ancestor of the two first-side leaves. At each spectator of that ancestor's split it averages the first pair exactly as above while fixing the entire second pair. Thus by Cauchy–Schwarz the product of the two pairs has expectation of modulus $o(1)$ at that prime. In detail, averaging over the extra $z$ first bounds the absolute expectation by $\mathbb E[R_q(\alpha)|h_{2,q}|]$, then Cauchy–Schwarz uses the two preceding bounds without conditioning $h_{2,q}$ on $\alpha$. Even if $q$ is placed at another node on the second side, all its local arguments are fixed by its own leaf products. There are at least $t$ such primes among $n_D=ltr/2$ inactive spectators. By independence,
$$
\mathbb E|\mathcal H_1\mathcal H_2|\le C^{n_D},\qquad
|\mathbb E\mathcal H_1\overline{\mathcal H_2}|\le C^{n_D}\epsilon_X^t
\quad\text{if unmatched},\qquad \epsilon_X=o(1).
\tag{C9}
$$
These estimates concern the ideal residues only. We now compare that law with the sampled primes.

## F. Replacing residues for the signed estimate

Let $Z_i$ for $i=0,1$ be $\exp(L^{0.997})$ and $\exp(L^{0.998})$, respectively, and put $M=DQ$. Then $\log M=o(\log Z_0)$. For $N=M$ or $D$ and any unit class $a$ modulo $N$, one bulk draw has
$$
\Pr(P_i\equiv a\bmod N)
\ll \ell^{-1}(Z_0^{-1}+N^{-1}\log(Z_1/Z_0))\le CL/\phi(N)
$$
by summing the reciprocal weights even over all integers of that class. For either individual history fix all but one slot per leaf. Its leaf products modulo $N$ are dominated by $(CL)^r$ times independent uniform units.

Consider a modified slot which keeps the actual $\log P_i$ and residue modulo $Q$ but uses an independent uniform unit residue modulo $D$. With any subset modified, fix a single slot at arbitrary allowed coordinates. Each leaf of either assignment still has one free slot since $m\ge2$. Using the preceding domination for $N=D$ and the single-pair second moment from Section E separately on each assignment gives, by Cauchy–Schwarz,
$$
\mathbb E_{\rm rest}|\mathcal H_1\mathcal H_2|\le K_0=(CL)^r C^{n_D}.
$$

For one slot partition the log range into at most $\exp(2\ell^2)$ intervals of length at most $\epsilon=\exp(-\ell^2)$. On a cell with left endpoint $\log Z$ let $w_p$ be the original unconditional bulk weight restricted to that cell, zero elsewhere. All primes of the bulk range are allowed regardless of regularity. Write $\lambda_N$ for its pushforward to residues modulo $N$ for $N=M,Q$. The modified residue weights are
$\lambda'_M(a)=\mathbf1_{(a,D)=1}\lambda_Q(a\bmod Q)/\phi(D)$.
The uniform lift $\widetilde\lambda_M(a)=\lambda_Q(a\bmod Q)/D$ has distance to $\lambda'_M$ at most its distance to $\lambda_M$, since $\lambda_M$ is supported on units modulo $D$ and the three masses agree. The lift preserves exactly the additive characters factoring through $Q$. Thus by Cauchy–Schwarz and Parseval,
$$
\|\lambda_M-\lambda'_M\|_1^2\le
4\sum_{b\bmod M,\ D\nmid b}\left|\sum_p w_pe(bp/M)\right|^2 .
$$

Average this bound over the independent spectator draws with the indicator that their values are distinct. A reduced fraction $a/d$ in the sum has $d\le M\le Z^{1/3}$, and $d/(d,Q)>1$ divides $D$. Fix any prime factor of $d/(d,Q)$. It must occur in one of the spectator slots and be at least $\exp(L^{0.2})$. The union bound using the spectator prior gives occurrence probability at most $\exp(-0.9L^{0.2})$ for large $X$. Each fraction occurs at most once for a fixed $M$. The weights $w_p$ are independent of $D$, so we can sum over all reduced fractions of denominator at most $Z^{1/3}$. The additive large sieve bounds this sum of squares by
$O((Z+Z^{2/3})\sum w_p^2)=O(1)$
since $\sum w_p\le1$ and $\max w_p\ll 1/Z$. Taking square roots and summing over cells bounds the expected total distance by $\exp(-0.4L^{0.2})$. For $D=1$ the distance is zero.

Replace the slots in (C8) one at a time. In each change freeze only its log coordinate in $\Omega$ at the left cell endpoint. By (C7) the error from freezing on both sides is at most $2\epsilon B_*K_0$, summed over cells using their total mass one. The remaining difference is at most $A_*K_0$ times the total cell distance. Thus the average error is at most
$$
rmK_0\big(2B_*\exp(-\ell^2)+A_*\exp(-0.4L^{0.2})\big).
$$
This is smaller than every fixed power of $L^{-1}$ even after the compensation costs and frequency sums, which are $L^{O_k(1)}$. With all slots modified, fix the actual primes. The smooth and frequency factors are fixed. The second part of (C9) gives $A_*C^{n_D}\epsilon_X^t$, also smaller than every fixed power of $L^{-1}$ because $t\sim k^2\ell$ and $\epsilon_X=o(1)$. The optional bounded multiplier did not depend on $x$ or any bulk slot. This proves the second estimate in (C5).

## G. Summing the frequency restrictions for the norm

The two assignments now coincide. The common root frequency is fixed, and the other frequencies and internal compensation draws are summed separately in each history. Take absolute values, replacing the smooth weight by $A_*$. Both histories use the same $r$ leaf products. By the domination for $N=M$ we may replace their residues by independent uniform units at cost $(CL)^r$. The Chinese remainder theorem separates $D$ and $Q$, costing at most $C^{n_D}$ at $D$ by the first part of (C9). At $Q$ we estimate the probability of the frequency tests.

Uniform leaf products are equivalent to independent uniform choices of the root product and the positive child product at every internal node. Given the latter and a parent product $M_0$, one recovers $M_-=M_0/M_+$. Expose the choices starting at the root and proceeding after each parent. The large entries at a node are determined to sufficient precision by the earlier choices, by the division count of Section D. Discard choices failing a required unit test once the tested entries are known. Before splitting, require $X_+,X_-$ to be units modulo $|s|$. The first history requires
$$
v X_- C_- M_-\equiv w X_+ C_+ M_+\pmod{|s|}.
$$
Thus $(v,s)=(w,s)=g=(s,v,w)$ or the probability is zero. For $a=|s|/g$ division by $g$ now specifies $M_+^2$ modulo $a$ in a unit class. A second history with $s',v',w'$ similarly defines $a'=|s'|/(s',v',w')$. The conditions either conflict or specify a unit square modulo $n=\operatorname{lcm}(a,a')\mid Q$. Therefore the conditional probability is at most
$$
P(n)=2^{1+\omega(n)}/\phi(n)
$$
by the number of square roots of a unit at prime powers. This uniform upper bound can be multiplied over all internal nodes, deferring tests involving newly restored entries until they are known. More precisely, after exposing the root product and the first $h-1$ positive-child products, the event of success through the preceding nodes is measurable. The $h$th positive-child product is still uniform. Failure of an ancestor unit test has already set the contribution to zero. Otherwise the required square class modulo $a$ is
$$
\frac{(v/g)X_- C_- M_0}{(w/g)X_+C_+}
$$
where every displayed factor is a unit modulo $a$. When $a=1$ no condition is imposed. The same holds in the other history. Discarding additional tests on restored entries can only increase this conditional upper bound. Iterating the conditional expectation inequality proves the product bound.

We sum these bounds after dropping equality of the two top frequencies. For any children fixed and any $V\ge1$,
$$
\sum_{0<|s|,|s'|\le V}\tau(|s|)\tau(|s'|)P(\operatorname{lcm}(a,a'))
\ll (1+\log V)^{16}\tau(|v|)\tau(|w|)\tau(|v'|)\tau(|w'|).
$$
Indeed for fixed $a$, $|s|=ag$ with $g\mid(v,w)$, so the sum of its divisor weights is at most $2\tau(a)\tau(|v|)\tau(|w|)$ since $\sum_{g\mid d}\tau(g)\le\tau(d)^2$ for $d=(v,w)$. Use the same bound at $a'$. The multiplicative identity
$\sum_{\operatorname{lcm}(a,a')=n}\tau(a)\tau(a')=\tau(n)^3$
follows at $n=p^e$ by differencing the squares of consecutive triangular numbers. Finally $\sum_{n\le V^2}\tau(n)^3P(n)\ll(1+\log V)^{16}$ by the Euler product with factors $1+16/p+O(p^{-2})$ after extracting the factor two.

Insert divisor weights at the top and sum the parents before their children. The bound passes the required weights down to both children. Each leaf frequency then costs $O(V_0(1+\log V_0))$. With $r-1$ internal nodes and $2r$ leaf frequencies across the two histories, this gives a total
$$
\big(C(1+\log V_l)^{16}\big)^{r-1}
\big(C V_0(1+\log V_0)\big)^{2r}
\le\exp(2r\Delta_0+o_k(m)).
$$
Although $Q$ varied, the numerical bounds being summed no longer depend on it. The case $l=0$ uses only the leaf bound. Multiplying by $A_*$, $(CL)^r C^{n_D}$ and $\exp(Ckr\ell+O_k(1))$ gives $\exp(r\Delta_0+Crm+o_k(m))$, since $n_D=ltr/2\ll rm$ and $k\ell\ll m$ with absolute constants. This proves the first estimate in (C5). The contradiction in Section C completes the claim, using only the two conditions of Section A and the listed sampling laws.

## Scope of this calculation

The proof uses the additive large sieve, Mertens' estimates, the prime number theorem, Poisson summation, Erdős–Turán, and elementary Fourier analysis and arithmetic. In particular, the incomplete bibliographic placeholder in the introductory discussion on p. 3 of the cited draft is unnecessary for the truncation estimate. Section A.1 proves the required discrepancy, and Section A.0 above treats the first-moment truncation by the energy bound. No step here assumes the proposed inverse theorem of that draft. This appendix addresses the Fourier comparison only. It does not certify the other parts of the proposed solution of Erdős #432.
