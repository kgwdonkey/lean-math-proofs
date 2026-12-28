# 6. The two quadratic populations cannot coexist

## 6.1. A finite theorem verified in Lean

Write $T(n,A,m,J,d)$ for the distinct $x\in A$, $0\le x<n^{99}$, for which $mx+J=d r^2$ for some integer $r$. Suppose $A,B\subseteq\mathbb N$ and distinct members of $A+B$ are pairwise coprime. For $n\ge10^6$, nonzero integers $m,l,d,e$ with $|mdle|\le n$, and any $J,K\in\mathbb Z$,
$$
 \min\{|T(n,A,m,J,d)|, |T(n,B,l,K,e)|\}< n^{49}.
 \tag{6.1}
$$
This is **Erdos432.Split.quadratic_bound** in Lean. The two shifts need not agree and their sizes are unrestricted.

Suppose that both populations have at least $n^{49}$ points. Replace each root by its absolute value. Different points have different roots. On each side the roots lie in some interval of $n^{50}$ consecutive integers, since
$$
 |r-r'|^2\le |r^2-r'^2|\le |m||x-x'|<n^{100}
$$
on the first side, and the second side has the same estimate. Call the root sets $U,V$.

## 6.2. Many primes and few exceptions

Let $M=-(me)(ld)$ and $T=n^3$. For $0\le i<T$ consider
$$
 Q_i=|4M(n^8+i)^2-1|,\qquad n^{16}\le Q_i\le n^{19}.
$$
Every prime divisor $p$ is odd, avoids $M$, and provides a $t$ with $Mt^2=1\bmod p$. For a given power $p^k$, two solutions agree up to sign in $n^8+i$ modulo $p^k$ by factoring their difference of squares. The two factors cannot both be divisible by $p$. Thus at most $2(\lfloor T/p^k\rfloor+1)$ indices give divisibility. Summing the valuations shows that for the set $P$ of prime divisors,
$$
 n^{16T}\le\prod_i Q_i\le (T!)^2 n^{38|P|}.
$$
Hence $|P|>n^2$ by $T!\le T^T$. This is **many_split**.

For a root set $U$ let $R_p$ consist of residues occupied at least twice. On an interval of length $n^{50}$ put $f_p(x)=\mathbf1_{R_p}(x)-|R_p|/p$. For an exceptional prime $p\in P$ with $|R_p|\le0.9p$ we have
$$
 \sum_{x\in U} f_p(x)\ge |U|/10-p\ge |U|/20.
$$
Two distinct such functions have product summing to zero over a complete period by CRT, so on the interval their inner product is at most $pq\le n^{38}$. If there are $b$ exceptions, summing over these primes, applying Cauchy–Schwarz on $U$ and extending the second moment to the whole interval gives
$$
 |U| b^2/400 \le n^{50}b+n^{38}b^2.
$$
Thus $b\le800n\le n^2/2$. This is **sparse_bad**. Applying it twice leaves a prime for which both sets of repeated residues have size greater than $0.9p$.

## 6.3. Forcing two different sums

For this prime take $a=me$, $b=ld$, $u=at$ in the field and set $c=lJ+mK$. Then $bu^2=-a$ and none of $a,b,u$ vanish. We want $br^2+as^2=c$. For $z\ne0$ set
$$
 r=(z+(c/b)/z)/2,\qquad s=((c/b)/z-z)/(2u).
$$
Each coordinate has at most two preimages, by a monic quadratic equation in $z$, even if $c=0$. The excluded root classes on the two sides together rule out fewer than $0.4p<p-1$ parameters. Hence we can use repeated classes for both coordinates. For any actual points with these root residues, the equation says $ml(x+y)=0\bmod p$. In particular two distinct roots in the first class and one fixed root on the second side give two different sums divisible by $p$. This contradicts the hypothesis.

## 6.4. Applying the finite theorem to the analytic estimates

Here is the precise claim used in [Finite.md](Finite.md). Fix $C>0$ and an integer $j>2C+6$. For **varying** $A,B\subseteq[0,X]\cap\mathbb Z$ with $\min(|A|,|B|)\ge j$ and distinct sums pairwise coprime, the proposed bound is $|A||B|=o(X/(\log X)^C)$ uniformly. If it fails, a fixed $\beta>0$ and an unbounded sequence meet (F0), taking the reflected set $-B$ on the second side. After the two single-side comparisons and [recovery](Tail.md), reverse the translations and reflections as in Section 3.3. The bounds (42) persist with unrestricted constant terms. Take
$$
 n=\lfloor X^{1/99}\rfloor+1 .
$$
Then $n^{99}>X$, $|mdle|\le\exp(O((\log X)^{0.99}))\le n$ and each hit count is at least $\sqrt X\exp(-O((\log X)^{0.99}))\ge n^{49}$ for sufficiently large $X$. Here $1/2-49/99=1/198>0$. This contradicts (6.1).

For a fixed pair of infinite sets, each individual count eventually exceeds any fixed $j$. Every positive sum through $X$ uses two elements of $[0,X]$, so the proposed result implies (U). The analytic work required to reach (42) and this limiting argument are separate from the Lean proof of (6.1).
