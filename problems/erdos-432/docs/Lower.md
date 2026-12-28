# Fixed-stage probability estimates for the lower construction

> **Research draft.** [The proof guide](Verified.md) identifies the exact steps now checked in Lean and the remaining hypotheses. The entire analytic argument is still under review.

This companion supplies the four estimates used in Section 7 of [the main argument](README.md). We follow the prescribed-residue and row-selection strategy of [Asaka-Astronage, Sections 2–6](https://github.com/Asaka-Astronage/erdos-432/blob/main/PAPER_EN.md), especially the targets (6)–(8) in Section 3. The grouped sieve idea is also used by [Tao and Ziegler, *Infinite partial sumsets in the primes*, Sections 3–4](https://arxiv.org/abs/2301.10303). Here we derive those targets using disjoint dyadic boxes and a simultaneous majorant for two prime coordinates. The only prime-sieve theorems needed are the published Polymath results below. The step from the raw estimates to the concentration bound is formalized. The existence of weights with the required prime estimates still needs verification.

## 1. The measure to be constructed

Fix an integer $I\ge1$. The shifts consist of pairwise disjoint sets $H_i$ of positive odd squares, $1\le i\le I$, with $|H_i|=J_i=2^{2^i}$. Put $H=\bigcup_i H_i$ and $k=|H|$. Let $Q_p$ be the residues of odd squares modulo $p$. In particular $Q_2=\{1\}$ and $|Q_p|=(p+1)/2$ for odd primes. We prove that for every sufficiently large integer $N$ there is a probability $\nu_N$ on $[N,2N]\cap\mathbb Z$ with

$$
\begin{aligned}
\Pr_{\nu_N}(n+r\in\mathbb P)&\ge c/J_i && (r\in H_i),\\
\Pr_{\nu_N}(n+r,n+s\in\mathbb P)&\le C/J_i^2 &&(r,s\in H_i,\ r\ne s),\\
-n\bmod p&\notin Q_p &&(n\in\operatorname{supp}\nu_N,\ p\le\log\log\log N),\\
\sum_n\nu_N(n)^2&\le N^{-1}(\log N)^{D_H}. &&
\end{aligned}
\tag{L1}
$$

Here $c,C>0$ are absolute, whereas $D_H$ and the required size of $N$ may depend on the whole stage. In particular the proof is valid on any preselected sequence $N\to\infty$.

Put $z=\log\log\log N$ and $W=\prod_{p\le z}p$. Choose $b\bmod W$ by setting $b=0\bmod2$ and choosing $-b$ a nonsquare modulo each odd $p\mid W$. Any $n\equiv b\bmod W$ then satisfies the third condition in (L1). Each $b+h$ is a unit modulo $W$, and the shift tuple is admissible at every prime since each $Q_p$ is a proper subset of its field.

## 2. The two classical sieve estimates

Use [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*, arXiv v4](https://arxiv.org/pdf/1407.4897v4). The numbering and pages below refer to that version. Write
$$
B=\frac{\phi(W)}W\log N,\qquad K=\frac{N}{W}B^{-k},\qquad
\lambda_g(m)=\sum_{d\mid m}\mu(d)\,g(\log d/\log N),
$$
where $\mu$ is the Möbius function. This uses the choices of $W,B$ on p. 9, (12), and the divisor weight (16). Let $\sum_n^*$ be over $N\le n\le2N$, $n\equiv b\bmod W$. For real smooth functions $g$ of compact support on the half-line let $S(g)$ be the right endpoint of support, with $S(0)=0$.

The first estimate is Theorem 3.6(i), p. 12, (27), (29)–(30). For fixed functions with $\sum_h(S(g_h)+S(\widetilde g_h))<1$,

$$
\sum_n^*\prod_{h\in H}\lambda_{g_h}(n+h)\lambda_{\widetilde g_h}(n+h)
=K\left(\prod_{h\in H}\langle g_h',\widetilde g_h'\rangle+o(1)\right).
\tag{L2}
$$

The inner products integrate over $[0,1]$. The second estimate uses Theorem 3.5(i), pp. 11–12, (23), (26), with exponent $1/3$ permitted by the Bombieri–Vinogradov theorem, Theorem 2.3 on p. 6. For $r\in H$, $\theta(m)=\mathbf1_{\mathbb P}(m)\log m$ and support sum over $h\ne r$ below $1/3$,

$$
\sum_n^* \theta(n+r)\prod_{h\ne r}\lambda_{g_h}(n+h)\lambda_{\widetilde g_h}(n+h)
=K\log N\left(\prod_{h\ne r}\langle g_h',\widetilde g_h'\rangle+o(1)\right).
\tag{L3}
$$

Indeed $K\log N=B^{1-k}N/\phi(W)$. These assertions allow the admissible residue class to depend on $N$. To see uniformity directly in [the proofs, Sections 4.1–4.2](https://arxiv.org/html/1407.4897v4#S4), once $z$ exceeds all nonzero shift differences in magnitude, the surviving least common multiples for different shifts are mutually coprime and coprime to $W$. The counting error in (L2) is an absolute $O(1)$ per progression, independent of its origin. In (L3) the resulting progression of $n+r$ is primitive, by the condition on $b$ and the shift differences. The prime error is estimated by the maximum discrepancy over primitive classes, see (45) on p. 21 and its subsequent bound. The main terms do not depend on $b$. Finitely many fixed choices of functions and distinguished shifts are sufficient at each stage.

## 3. A tensor weight for all the coordinates

Let $\sigma=1/10$. Consider a nonzero finite sum $F(t)=\sum_\alpha\prod_{h\in H} f_{\alpha h}(t_h)$ with real smooth compactly supported factors on $[0,\infty)$ such that $\sum_h S(f_{\alpha h})\le\sigma$ in **every** term. For a subset $T$ of coordinates define
$$
V_T(F)=\left\|\int F(t)\prod_{h\in T}dt_h\right\|_2^2,
$$
using Lebesgue measure on the nonnegative orthant in the remaining coordinates. In particular $V_\emptyset=\int F^2$.

Put $g_{\alpha h}(t)=\int_t^\infty f_{\alpha h}(u)\,du$ and on the permitted progression define
$$
w(n)=\left(\sum_\alpha\prod_{h\in H}\lambda_{g_{\alpha h}}(n+h)\right)^2,
$$
setting it to zero elsewhere. Since $g'_{\alpha h}=-f_{\alpha h}$, expanding the square and applying (L2) gives $Z:=\sum_n w(n)=K(V_\emptyset(F)+o(1))$. The doubled support sum is at most $2\sigma<1$. Thus $Z>0$ eventually, and we take $\nu_N=w/Z$.

Whenever $n+r$ is prime, its two possible divisors show that the corresponding factor is exactly $g_{\alpha r}(0)=\int f_{\alpha r}$ because $n+r>N$. Use these constants at $r$ and (L3) on the remaining coordinates, whose doubled support sum is at most $2\sigma<1/3$. The result after summing all cross terms is
$$
\sum_n w(n)\theta(n+r)=K\log N\,(V_{\{r\}}(F)+o(1)).
$$
On support $\log(n+r)=\log N+O_H(1)$, and $w$ is nonnegative. This proves
$$
\Pr_{\nu_N}(n+r\in\mathbb P)=V_{\{r\}}(F)/V_\emptyset(F)+o(1).
\tag{L4}
$$

For a distinct pair $r,s$ take a fixed smooth $G$ supported on $[0,\sigma]$ with $G(0)=1$. Write $C_G=\int_0^1|G'(t)|^2\,dt$. In the weight replace **both** $g_{\alpha r}$ and $g_{\alpha s}$ by their values at zero times $G$. This square agrees with $w$ if both shifts give primes, and is nonnegative everywhere. The support sum after squaring is at most $2(\sigma+2\sigma)=3/5<1$, so (L2) alone applies. At the two replaced coordinates the derivative inner products produce $C_G^2$ times the four values at zero. The other coordinates give the inner products of the $f$ factors. Summing the expansion therefore yields
$$
\Pr_{\nu_N}(n+r,n+s\in\mathbb P)
\le C_G^2 V_{\{r,s\}}(F)/V_\emptyset(F)+o(1).
\tag{L5}
$$
This step uses no distribution hypothesis for prime pairs. All errors in (L4)–(L5) are additive for each fixed stage.

## 4. Disjoint boxes with uniform integral bounds

Here is an explicit finite sum for a group of size $d=2^m$, $m\ge1$. Fix a nonnegative smooth bump $\psi$ compactly supported in $(1,2)$ with $\int\psi^2=1$, and let $c_\psi=\int\psi>0$. Put
$$
a=\frac{\sigma}{64dm},\qquad
f_j(t)=2^{-j}\psi(t/(a2^j)),\quad
b_j=2a2^j,\quad 0\le j<m,\qquad f=\sum_{j=0}^{m-1}f_j .
$$
The supports are disjoint, with upper bounds $b_j$. Thus
$$
\int f_j=c_\psi a,\qquad \int f_j^2=a2^{-j},\qquad
u=\int f=c_\psi am,\qquad v=\int f^2=a\sum_{j=0}^{m-1}2^{-j}\in[a,2a].
$$
In particular $u^2/v\asymp m/d$ with absolute constants. Define
$$
F_d(t_1,\ldots,t_d)=
\sum_{\substack{0\le j_1,\ldots,j_d<m\\ \sum_{\alpha=1}^{d} b_{j_\alpha}\le\sigma}}
\prod_{\alpha=1}^{d} f_{j_\alpha}(t_\alpha).
$$

To estimate the retained boxes, draw indices independently with probabilities $a2^{-j}/v$. The expected cost of one index is $\sum_j b_j a2^{-j}/v\le 2am$. For any at most $d$ indices the expected total is at most $\sigma/32$, so their sum is at most $\sigma/2$ with probability at least $15/16$. By disjoint supports this proves
$$
(15/16)v^d\le V_\emptyset(F_d)\le v^d .
$$
When the other $d-1$ indices cost at most $\sigma/2$, **every** index of the remaining coordinate is allowed since $\max b_j=ad\le\sigma/64$. Integrating out that coordinate gives $u$ times the other product on those boxes. For two integrated coordinates the full product is a nonnegative upper bound pointwise. Consequently
$$
V_{\{r\}}(F_d)\ge (15/16)u^2v^{d-1},\qquad
V_{\{r,s\}}(F_d)\le u^4v^{d-2}\quad(r\ne s).
$$

Finally take $m_i=2^i$, $\beta_i=1/m_i$ and
$$
F(t)=\prod_{i=1}^I F_{J_i}\big((t_h/\beta_i)_{h\in H_i}\big).
$$
The total support budget per term is at most $\sigma\sum_i\beta_i\le\sigma$. For $T\subset H_i$ the ratio $V_T/V_\emptyset$ is the single-group ratio multiplied by $\beta_i^{|T|}$, by changing variables inside and outside the marginal integral. The one-coordinate ratio is therefore $\gg 1/J_i$ and the two-coordinate ratio is $\ll1/J_i^2$ uniformly in all groups. Taking $N$ sufficiently large at this fixed stage absorbs all errors in (L4)–(L5), proving the first two assertions in (L1) with absolute constants.

## 5. Number of rows available

We finish with the concentration estimate. Since $W\le z^z\le\log N$ eventually and $B\le\log N$, the mass estimate above gives $Z\gg_H N/(\log N)^{k+1}$. The finite expansion and boundedness of its coefficient functions give
$w(n)^2\ll_H\prod_{h\in H}\tau(n+h)^4$,
where $\tau$ counts positive divisors. For a positive integer $m$, $\tau(v)^m\le d_{2^m}(v)$, where $d_q$ counts ordered factorizations into $q$ positive integers. At a prime power with exponent $e$, an $m$-tuple of divisor exponents specifies at every level $1,\dots,e$ the subset of exponents reaching that level. The counts of those $2^m$ subsets determine the exponents, giving the inequality by multiplicativity. Also
$\sum_{v\le Y}d_q(v)\le Y(1+\log Y)^{q-1}$
by summing over the last factor first.

For $N>\max H$, Hölder with exponent $k$ on the $k$ coordinates and the last estimates with $m=4k$ give
$$
\sum_n w(n)^2
\ll_H \prod_{h\in H}
 \left(\sum_{v\le3N}\tau(v)^{4k}\right)^{1/k}
\ll_H N(1+\log(3N))^{2^{4k}-1}.
$$
Dividing by $Z^2$ and absorbing the stage-dependent constant into one more logarithm proves (L1) with $D_H=2^{4k}+2k+2$. In particular any row event of $\nu_N$-mass at least $\eta$ contains at least $\eta^2N/(\log N)^{D_H}$ support rows, by Cauchy–Schwarz. This is precisely the quantitative condition needed by the stagewise construction.


## 6. Matching this draft to the Lean quantifiers

**Groups** in the Lean module allows any nonempty finite set of distinct indices $i\ge1$. They need not form an initial segment. For this case take the product in Section 4 only over the indices present, retaining $\beta_i=2^{-i}$. The support budget follows from $\sum_{i\text{ present}}2^{-i}\le1$. The one-group ratios are unchanged since all the other factors cancel. No additional shifts have to be inserted into the divisor sums.

At a fixed stage expand the proposed square as the square of a finite sum of products of one-coordinate divisor sums. In **Lower.RawSieve** the indices of that sum form $s$, its coefficients are $V$, and its weight is $v$. The Möbius sign is included in each one-coordinate function, and a scalar in any term may be absorbed into its first factor. The set of shifts is nonempty. The support restriction to one class modulo $W$ is implemented by setting $v$ to zero off that class. Once the stage is fixed, the number of terms and the supremum of all one-coordinate coefficients are bounded independently of $N$, hence eventually at most $\log N$. A stage-dependent positive constant in the mass lower bound may be absorbed by increasing the exponent by one.

The unverified analytic task is to prove those mass and prime estimates for an actual expansion. Conditional on **Lower.RawSieve**, the verified route via **Lower.point_of_raw** and **from_point** uses a more generous exponent than the one displayed in Section 5. If the raw mass is at least $N/(\log N)^d$ and $k=|H|$, the exponent used in this route is
$$
 2(d+2(k+1))+2\cdot2^{4k}+1.
$$
Only existence of a finite exponent at each fixed stage is needed.
