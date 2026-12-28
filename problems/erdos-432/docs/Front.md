# 2. Reduction to two sets of nearly square-root size

> **Research draft.** [The proof guide](Verified.md) identifies the exact steps now checked in Lean and the remaining hypotheses. The entire analytic argument is still under review.

We use the following condition on integer sets $A_0,D_0$ of diameter at most $X$.

**(C)** For each prime $p$, a residue class meeting both sets contains exactly one element of each.

This holds for $A_0\subseteq A$ and $D_0\subseteq -B$ if distinct values of $A+B$ are pairwise coprime. For instance, two different $a,a'$ congruent to a single $-b$ would give distinct sums $a+b,a'+b$ divisible by $p$. This argument includes zero. It requires no uniqueness of representation of a sum.

Write $L=\log X$, $\ell=\log L$. We work with $X$ sufficiently large, and first give the reduction for finite sets that may vary with $X$. Fix $C>0$, an integer $j>2C+6$, and a constant $\beta>0$. Suppose along an unbounded sequence
$$
 \min(|A_0|,|D_0|)\ge j,\qquad |A_0|\,|D_0|\ge\beta X/L^C. \tag{F0}
$$
We can choose which side to call $A_0$ at the start so that $M=|A_0|\ge b=|D_0|$. All estimates below are uniform in the positions of the two intervals. In the fixed infinite problem a failure of the desired little-oh bound supplies (F0) by taking a subsequence, since both counts tend to infinity. For finite sets inside $[0,X]$ and their negatives, one may take $C=k$ and $j=2k+8$ for any fixed positive integer $k$. Excluding (F0) would in particular imply the uniform bound $|A_0|\,|D_0|\le X/L^k$ for large $X$ under this size threshold.

## 2.1. Two elementary sieve estimates

For a nonempty finite set $E$ in an interval of diameter at most $X$ and $Y\ge1$, the additive large sieve gives
$$
\sum_{q\le Y}\sum_{h\bmod q}^{*}
\left|\mathbb E_{x\in E} e(hx/q)\right|^2
\ll \frac{X+Y^2}{|E|}.
\tag{1}
$$
Here $e(t)=\exp(2\pi i t)$, and the stars indicate reduced fractions. The more general inequality with right side $\ll(X+Y^2)\sum_n|c_n|^2$ holds for the transform $F(t)=\sum_n c_n e(nt)$ with coefficients supported in such an interval. Indeed translate the indices into $[0,X]$, preserving $|F|$. The selected points are $Y^{-2}$-separated on the circle. On the arc $I$ of length $Y^{-2}$ centred at one point $u$,
$$
|F(u)|^2\le Y^2\int_I |F|^2+2\int_I |F'||F|
$$
by the fundamental theorem of calculus and averaging. Sum over arcs with disjoint interiors, then use Cauchy–Schwarz and $\|F'\|_2\le 2\pi X\|F\|_2$ by Parseval. The same proof applies to any points with this spacing.

Write $\mu_{p,E}$ for the empirical distribution of $E$ modulo $p$, with norms on finite residue sets taken with counting measure. Counting prime divisors of differences gives
$$
\sum_{p\le Y}\log p\,\|\mu_{p,E}\|_2^2
\le \log X+O(Y/|E|).
\tag{2}
$$
Indeed each ordered pair of distinct elements contributes at most $\log X$ before normalization by $|E|^2$. The equal pairs contribute $\sum_{p\le Y}\log p/|E|\ll Y/|E|$ after normalization.

We record the Fourier lower bound used twice with (1). For each of several different primes $p$ let $f_p$ have mean zero and positive mean square $J_p$. For $q$ the product of the primes, the product test $f=\prod_{p\mid q} f_p$ has Fourier expansion on unit frequencies only. This follows from the Chinese remainder theorem since a nonunit frequency has trivial projection onto at least one prime coordinate. Its sum of squared Fourier coefficients in the expansion $f(x)=\sum_{h\bmod q}\widehat f(h)e(hx/q)$ equals $\prod_{p\mid q}J_p$ by Parseval. Cauchy–Schwarz therefore gives
$$
 \sum_{h\bmod q}^{*}|\mathbb E_{x\in E}e(hx/q)|^2
 \ge \frac{|\mathbb E_{x\in E} f(x)|^2}{\prod_{p\mid q}J_p}.
 \tag{1a}
$$
The empty product is allowed, with $q=1$ and both sides equal to one.

## 2.2. A bound uniform in the chosen shifts

Select $j$ distinct points of $D_0$, and put $\Delta$ equal to the product of their absolute pairwise differences. Then $1\le\Delta\le X^{j(j-1)/2}$. Use the primes
$$
 \mathcal P=\{p:L^2<p\le Z=X^{1/(8j)},\ p\nmid\Delta\}.
$$
At each such prime the selected points occupy $j$ different classes. Delete all points of $A_0$ meeting any of these classes. Across the primes this loses at most $jZ$ points by (C). Call the remainder $E$, and assume it is nonempty, since otherwise the bound below holds already.

Take $f_p$ equal to $1$ outside the $j$ classes and $-(p-j)/j$ on them. Its mean is zero and $J_p=(p-j)/j$. For every product of a subset of $\mathcal P$, (1a) gives at least $\prod_{p\mid q}j/(p-j)$. The sum of these weights is
$$
 \prod_{p\in\mathcal P}(1-j/p)^{-1}\gg_j (L/\ell)^j.
$$
Indeed Mertens' estimate on $(L^2,Z]$ gives logarithm $j\log(\log Z/\log(L^2))+O_j(1)$. Omitting primes dividing $\Delta$ costs $O_j(1/L)$ in that logarithm since at most $O_j(L)$ primes divide $\Delta$ and each omitted term costs $O_j(L^{-2})$.

Under these weights divided by their total, the inclusion probabilities are $j/p$. Thus the expectation of $\log q$ is at most $\sum_{p\le Z} j\log p/p=L/8+O_j(1)$. By Markov at least half the weight has $q\le\sqrt X$. Apply (1) and restore the deleted points to obtain
$$
 M\ll_j X(\ell/L)^j.
$$
This proves from (F0) that $b\gg_{\beta,j} L^{j-C}/\ell^j$ and in particular
$$
 b/L^{C+6}\longrightarrow\infty .
$$
This last estimate suffices for the next step. For fixed infinite sets one can also fix the $j$ shifts permanently and use every prime above a fixed threshold through $Z$, recovering $M\ll_{A,B,j}X/L^j$.

## 2.3. The smaller side cannot have intermediate size

Put $T=\min(X^{1/4}/3,b/L)$. For $T<p\le2T$ write $\nu_p=|D_0\bmod p|$. By (2) and Cauchy–Schwarz,
$$
 \sum_{T<p\le2T}\log p/\nu_p\le L+O(T/b).
$$
The total weight $w_p=\log p/p$ over this interval tends to $\log 2$ by the prime number theorem. For any fixed $c>0$, primes with $\nu_p<cp/L$ therefore have total $w_p$-weight at most $c(1+o(1))$. Take $c=1/10$. This leaves $\gg T/\log T$ primes with $\nu_p\ge cp/L$, since each individual weight is $O(\log T/T)$.

At each remaining prime select $j_p=\lfloor cp/L\rfloor$ occupied classes of $D_0$ as forbidden classes. Here $T/L\to\infty$, so $j_p\asymp p/L$. The same test as above using $j_p$ has $\|f_p\|_\infty\ll L$ and $J_p\ll L$. For distinct such primes $p,q$, at most $j_p+j_q\le4T$ points of $A_0$ meet a forbidden class at either prime. Hence
$$
 \mathbb E_{x\in A_0} f_p(x)f_q(x)
 =1+O(L^2T/M)=1+o(1)
$$
since $M\ge\sqrt{\beta X}/L^{C/2}$. By (1a) each pair contributes $\gg L^{-2}$ to (1). Distinct unordered pairs give distinct denominators $pq\le4T^2\le\sqrt X$. It follows that
$$
 M\ll \frac{XL^2(\log T)^2}{T^2}\ll\frac{XL^4}{T^2}.
$$
If $T=b/L$ then (F0) forces $b\ll_\beta L^{C+6}$, a contradiction. Thus $M\ll\sqrt X L^4$, and $b\gg_\beta \sqrt X L^{-C-4}$.

# 3. Complementary residues, cleaning and energy

We may now choose either orientation of the two sets, since both have size $\gg_\beta\sqrt X L^{-C-4}$. Write $B_0=C+10$, $Q=\sqrt X/L^{B_0+1}$ and $Y=X^{1/4}/L^{B_0+10}$. For $p\le Q$ put
$$
 S_p=\mathbb F_p\setminus(D_0\bmod p),\qquad s_p=|S_p|/p.
$$
Both $S_p$ and $S_p^c$ are nonempty. Indeed $D_0$ is nonempty, and if it occupied all classes, (C) would give $|A_0|\le p$, contrary to the size estimate. Let $E$ consist of all points of $A_0$ outside every shared class at primes $p\le Y$. At most $\sum_{p\le Y}p\le Y^2=o(|A_0|)$ points are lost by (C). In particular
$$
 E\bmod p\subseteq S_p\quad(p\le Y),\qquad n=|E|\ge\sqrt X/L^{B_0}.
$$
For the other side, restart this construction with the roles of the original two sets interchanged. The complements for that orientation are defined using the full opposite set, before deletions.

## 3.1. Uniformity for large subsets

Let $u_p,v_p$ be the uniform probabilities on $S_p,S_p^c$ respectively. For arbitrary $E'\subseteq A_0$, $D'\subseteq D_0$ of sizes at least $\sqrt X/L^{B_0}$,
$$
\sum_{p\le Q}\log p\left(
 \|\mu_{p,E'}-u_p\|_2^2+\|\mu_{p,D'}-v_p\|_2^2+
 \frac{1/s_p+1/(1-s_p)-4}{p}\right)\ll_{B_0}\ell .
\tag{3}
$$
Indeed put $d_p=\mu_{p,E'}(S_p^c)\le p/|E'|\le1/L$ by (C), and $\lambda_p=1/s_p+1/(1-s_p)-4\ge0$. The collision probabilities satisfy the exact identity
$$
\begin{aligned}
\|\mu_{p,E'}\|_2^2+\|\mu_{p,D'}\|_2^2
 &=
 \|\mu_{p,E'}-u_p\|_2^2+\|\mu_{p,D'}-v_p\|_2^2
 +\frac{1-2d_p}{ps_p}+\frac{1}{p(1-s_p)} .
\end{aligned}
$$
The last two terms are at least $(1-2d_p)(4+\lambda_p)/p\ge(4-8d_p+\lambda_p/2)/p$. The leakage costs
$\sum_{p\le Q}w_p d_p\ll Q/|E'|\le1/L$.
Apply (2) twice and subtract $4\sum_{p\le Q}w_p=4\log Q+O(1)$. The remainder is at most $2L-4\log Q+O(1)=4(B_0+1)\ell+O(1)$. All three parts of (3) are nonnegative, so the factor $1/2$ on $\lambda_p$ is harmless.

For any fixed $B_1\ge B_0$, the same proof with $Q_1=\sqrt X/L^{B_1+1}$ works for all subsets of sizes at least $\sqrt X/L^{B_1}$, with $O_{B_1}(\ell)$ on the right. In particular $Y<Q_1$ eventually. This permits later restriction to subsets of fixed positive relative size without altering any $S_p$ in use.

Call a prime regular if $|s_p-1/2|\le\ell^{-3}$. As $\lambda_p=(2s_p-1)^2/(s_p(1-s_p))\ge16(s_p-1/2)^2$, the irregular primes up to $Q$ have total $w_p$-weight $O_{B_0}(\ell^7)$. Also $\|v\|_1^2\le p\|v\|_2^2$ on $\mathbb F_p$. It follows that $\sum_{p\le Q} w_p\|\mu_{p,E'}-u_p\|_1^2\ll_{B_0}\ell$ and likewise for $D'$ and $v_p$. These inequalities control all tests of absolute value at most one, including tests depending on $p$.

## 3.2. Energy

For $h\in\mathbb Z$ write $E_h=E\cap(E+h)$ and $r(h)=|E_h|$. We claim
$$
 \mathcal E(E)=\|\mathbf1_E*\mathbf1_E\|_2^2
 =\sum_h r(h)^2\le n^2 X^{1/2-c_0},\qquad c_0=10^{-7}.
 \tag{4}
$$
The equality counts ordered quadruples with equal sums by rearranging them into equal differences.

Suppose the inequality fails. Write $R=X^{1/2-c_0}$, $H=\{h:r(h)\ge R/2\}$ and $Q'=X^{1/2-2c_0}$. In particular $Q'\le Q$ for all sufficiently large $X$ because $(B_0+1)\log L<2c_0L$ eventually. Since $\sum_h r(h)=n^2$ and $r(h)\le n$,
$$
 n^2R<\sum_h r(h)^2\le |H|n^2+(R/2)n^2,
 \qquad |H|> R/2 .
$$
Thus $Q'/|H|\le 2X^{-c_0}$ and $Q'/r(h)\le2X^{-c_0}$ for all $h\in H$.

Fix $h\in H$ and a prime $p\le Q'$. At most $p$ elements of $E_h$ fail $x\bmod p\in S_p$ by (C). At most another $p$ fail $(x-h)\bmod p\in S_p$, since $x\mapsto x-h$ sends $E_h$ injectively into $E\subseteq A_0$. This uses (C) even in the range $Y<p\le Q'$ where cleaning gives no pointwise restriction. Consequently $S_p\cap(S_p+h)$ receives at least $1-2p/r(h)\ge1-4X^{-c_0}$ of the probability $\mu_{p,E_h}$, and so is nonempty. Apply Cauchy–Schwarz to the mass on this intersection, then (2) to the integer set $E_h$ to obtain
$$
 \sum_{\substack{p\le Q'\\p\ {\rm regular}}}
 \frac{\log p}{|S_p\cap(S_p+h)|}
 \le \frac{L+O(Q'/r(h))}{(1-4X^{-c_0})^2}
 =(1+o(1))L
$$
uniformly over $h\in H$.

The regular primes in this sum have total $w_p$-weight $W=(1/2-2c_0+o(1))L$, by Mertens and $O_{B_0}(\ell^7)=o(L)$. For each $h$ let $W_h$ be the weight of those for which $|S_p\cap(S_p+h)|<0.499p$. The last display implies
$$
 \frac{W-W_h}{1/2+\ell^{-3}}+\frac{W_h}{0.499}
 \le (1+o(1))L .
$$
It follows that
$$
 W_h\le\left(\frac{4c_0}{1/0.499-2}+o(1)\right)L<0.001L .
$$
The numerical limiting coefficient is $0.0000998$. For regular $p\le Q'$ write
$$
 T_p=\{t\bmod p:|S_p\cap(S_p+t)|\ge0.499p\}.
$$
Averaging the bound for $W_h$ over $H$ gives
$\sum_{p\le Q',\,p\ {\rm regular}} w_p(1-\mu_{p,H}(T_p))<0.001L$.
The primes for which $\mu_{p,H}(T_p)<0.9$ thus cost at most $0.01L$. After also omitting $p\le200$, there is weight $>0.4L$ on primes with $\mu_{p,H}(T_p)\ge0.9$.

For every regular $p>200$ we have $|T_p|<p/10$. Otherwise Cauchy–Davenport applied ten times gives $11T_p=\mathbb F_p$ because $11|T_p|-10\ge p$. The function
$$
 d_p(t)=|S_p\setminus(S_p+t)|=\tfrac12|S_p\triangle(S_p+t)|
$$
is subadditive by the triangle inequality for symmetric difference and translation invariance. On $T_p$ it is at most $(0.001+\ell^{-3})p$, so on $11T_p$ it is at most $11(0.001+\ell^{-3})p<0.012p$ for large $X$. Yet averaging over $t$ gives $s_p(1-s_p)p=(1/4+o(1))p$ by counting all pairs in $S_p^2$. This proves the claimed strict bound.

On the primes of weight $>0.4L$, Cauchy–Schwarz now gives $\|\mu_{p,H}\|_2^2\ge0.9^2/|T_p|>8/p$. But $H\subseteq[-X,X]$, so applying (2) to $H$ with diameter $2X$ gives
$$
 3.2L<\sum_{p\le Q'}\log p\,\|\mu_{p,H}\|_2^2
 \le\log(2X)+O(Q'/|H|)=L+O(1).
$$
This is impossible for large $X$. It proves (4) in either orientation.

## 3.3. Passing the estimates to the next step

The cleaned sets and their associated residue sets can be translated together by an integer, or reflected by $x\mapsto -x$ and then translated. These maps preserve the energy and permute residue coordinates. They also preserve the maxima of absolute shifted Legendre means, since reflection adds a constant factor $\chi_p(-1)$ and changes the shift. The two maps may be chosen separately when applying the Fourier comparison on each side. For a set in an interval of diameter at most $X$ including both endpoints, take the analytic ambient size to be $\lfloor X\rfloor+1$ and translate into that positive interval. One can start the entire reduction with this ambient size, replacing $\beta$ by $\beta/2$ in (F0) for large $X$. This avoids any change of endpoints in the definitions of the prime ranges.

Any quadratic relation obtained for the translated set is pulled back to the original integers by the inverse change of variables. In particular if $m(\varepsilon x+t)+J=Dv^2$ with $\varepsilon=\pm1$ then $mx+\varepsilon(mt+J)=\varepsilon Dv^2$. This preserves $m$ and $|D|$. The later obstruction requires no bound on the new constant term. Condition (C) is used again only on the original coordinates.
