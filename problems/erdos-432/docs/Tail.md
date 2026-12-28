# Recovering a quadratic from the positive moment

This is a paper proof of the implication needed after (45) in [Severin Everglaise, *On the inverse large sieve*, v1, pp. 26–30](https://hexagonmath.org/pdf/2612.04483v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The strategy and equation numbers are from that draft. The proof below includes the character moment comparison and uses an elementary orthogonality argument in place of the multiplicative large sieve. It works for arbitrary auxiliary factors in $[0,2]$ with mean one. Its starting hypotheses still include the positive moment, the scales and the bias on $A$. It makes no assertion that these have already been established for an arbitrary input to Erdős #432.

## Inputs and conclusion

Take $X$ sufficiently large, $L=\log X$, $A\subseteq[1,X]\cap\mathbb Z$ and $|A|\ge\sqrt X/L^C$ for fixed $C$. Use disjoint cells $[U,2U)$ for $U=P,Z,R$ with sets $\mathcal P_U$ of at least $cU/\log U$ primes, where $c>0$ is fixed. At every selected prime there is a single fixed function
$$
 g_p(x)=\epsilon_p\chi_p(x+j_p),\qquad
 \epsilon_p\in\{-1,1\},\qquad \mathbb E_{x\in A}g_p(x)\ge\delta>0,
$$
with $\chi_p$ the Legendre symbol and $\delta$ fixed. Let $G_U=\mathbb E_{p\in\mathcal P_U}g_p$. The scales needed are
$$
 \log P,\log Z\in[L^{0.99},L^{0.995}],\quad
 L^{1/4}\le\log R\le L^{1/2},\quad
 k\ge2\ \text{even},\quad k\ll L^{0.01},\quad
 H=P^k Z^k R^2/X=R^{3+o(1)}.
$$
For $d$ a product of $r$ distinct primes $u$ with $\log u\in[L^{0.01},L^{0.02}]$, assume $\log d=L^{-0.01}\log R+O(L^{0.02})$. Then
$$
 r\ge \tfrac12 L^{-0.03}\log R,\qquad
 k\log L=o(r),\qquad r=o(\log d),\qquad d=R^{o(1)}.
$$
Write $W=\prod_{u\mid d}W_u$ with the product over primes, $W_u$ periodic modulo $u$, $0\le W_u\le2$ and $\mathbb E_{t\bmod u} W_u(t)=1$. For a fixed real Schwartz function $\Psi$ with Fourier support in $[-1,1]$ assume
$$
 \sum_{n\in\mathbb Z}\Psi(n/X)W(n)G_P(n)^kG_Z(n)^kG_R(n)^2
 \ \ge\ \sqrt X\,2^r\exp(-o(r)). \tag{45}
$$
We prove that for some positive $m$, integer $J$ and signed nonzero squarefree $D$ with $(m,J)=(m,D)=1$,
$$
 \max(m,|J|/X,|D|)\le\exp(O(L^{0.99})),\qquad
 \#\{x\in A:mx+J=Dn^2\ \text{for some }n\in\mathbb Z\}\ge\sqrt X\exp(-O(L^{0.99})). \tag{42}
$$


## Poisson summation

Use $\mathrm e(t)=\exp(2\pi i t)$, Fourier coefficients $\widehat f(h)=\mathbb E_{n\bmod B}f(n)\mathrm e(-nh/B)$ at period $B$, and the same sign for real Fourier transforms. For such a periodic factor the weighted sum is
$$
 \sum_n\Psi(n/X)f(n)= X\sum_{h\in\mathbb Z}\widehat f(h)\widehat\Psi(-Xh/B).
$$
Average over independent ordered selections of $k,k,2$ primes in the respective blocks. Write $F=2^{2k+2}$, so every product with multiplicities lies in $[XH,FXH]$. We have $F=\exp(o(r))$.

Pairing positions shows the probability of all multiplicities being even is at most
$$
 \frac{(k!)^2}{|\mathcal P_P|^{k/2}|\mathcal P_Z|^{k/2}|\mathcal P_R|}
 \le (XH)^{-1/2}\exp(o(r)).
$$
Their total contribution to the average is $\ll\sqrt{X/H}\,2^r\exp(o(r))$ using the absolute sum bound $O(X2^r)$.

For any other repeated tuple let $q_0$ be the product of primes with odd multiplicity and $e_0$ the product of primes with positive even multiplicity. Then $1<q_0\le FXH/R^2$, because at least two copies of some prime are removed. At period $de_0q_0$ the constant coefficient vanishes. By CRT the remaining coefficients have modulus at most
$$
 q_0^{-1/2}\frac{(h,e_0)}{e_0}.
$$
Indeed $|\widehat W|\le1$ by positivity and mean one, Gauss sums give the odd factors, and each even prime excludes one residue. Since $\sum_{1\le h\le T}(h,e_0)\le T\tau(e_0)$ by divisor summation, the absolute sum for this tuple is $\ll d\sqrt{q_0}\tau(e_0)$. The repetition probability is $O(k^2 L/R)$ by a union bound. As $\tau(e_0)\le F$, the average loss divided by $\sqrt X$ is $\ll d\exp(o(r))\sqrt H/R^2=o(1)$.

For distinct primes let $q$ be their product, $j$ the CRT solution $j\equiv j_p\bmod p$, $\Delta=q/(XH)$, $N_*=\lfloor FHd\rfloor$, $w=\widehat W$ and
$$
 \xi=(j d^{-1}\bmod q)/q,\qquad \psi_\Delta(t)=\widehat\Psi(-t/\Delta).
$$
The character product up to a constant sign is $\chi_q(n+j)$ with $\chi_q$ the Jacobi symbol. At $h\bmod dq$ the $q$-factor has Fourier coefficient $q^{-1/2}\chi_q(h)\mathrm e(\xi h)$ up to a unit complex number independent of $h$. The $d$-factor is $w(h/q)$ with division modulo $d$. By conjugation of opposite frequencies the absolute sum for this tuple is at most $2Xq^{-1/2}|B|$, where
$$
 B=\sum_{1\le h\le N_*}\chi_q(h)w(h/q)\mathrm e(\xi h)\psi_\Delta(h/(Hd)). \tag{46}
$$
Set $B=0$ on repetitions. As $X/\sqrt q\le\sqrt{X/H}$, (45) implies $\mathbb E|B|\ge\sqrt H\,2^r\exp(-o(r))$.

## Controlling large squarefree parts

Write $h=sa t^2$ uniquely with $s$ squarefree, $(s,d)=1$, $a\mid d$ and $t\ge1$. Denote the subsum with $s>d^5$ by $B_>$. We prove
$$
 \mathbb E|B_>|\ \le\ \sqrt H\,2^{r/2}\exp(o(r)). \tag{47}
$$

Fix all entries except a prime $p$ in the $P$ block. Repeated fixed entries give zero throughout, so suppose the fixed entries are distinct. Let $q_1$ be their product and $p_1,p_2$ the two $R$ primes. Choose $b_*$ nearest $N_*\xi$. The function
$\mathrm e((\xi-b_*/N_*)h)\psi_\Delta(h/(Hd))$ has bounded supremum and total variation on $[1,N_*]$, uniformly in the tuple, by the bound on its phase change and the fixed variation of $\widehat\Psi$. Partial summation therefore costs a constant and a maximum over $b_*\bmod N_*$ and a sharp cutoff $H_*\le N_*$. Also maximize over units $\rho\bmod 4d$ representing $q$. Quadratic reciprocity determines $\chi_q(a)=\eta_\rho(a)$ from $\rho$ since $a$ is odd. All $P,Z$ primes exceed $N_*$.

For any fixed parameter choice, on a block $S\le s<2S$ the sum is $\sum_s c_s\chi_p(s)$, where
$$
 c_s=\chi_{q_1}(s)\sum_{a\mid d}\eta_\rho(a)
 \sum_{\substack{sat^2\le H_*\\(t,p_1p_2)=1}}
 w(sat^2/\rho)\mathrm e(b_*sat^2/N_*).
$$
Here $c_s=0$ unless $s$ is squarefree, $s>d^5$ and $(s,d)=1$ in the block. This expression uses no moving prime. Choices of $p$ repeating a fixed entry contribute zero and can be discarded when bounding a nonnegative moment.

### The coefficient estimate

For $e\le\sqrt{2S}$ coprime to $d$ we claim
$$
 \sum_{e\mid s}|c_s|^2\ \le\ e^{-1} H\,2^r\exp(o(r)), \tag{48}
$$
where $e^{-1}=1/e$. Bound the outside character by one, extend the nonnegative sum to all $s=ez$ in the block with $(z,d)=1$, and only then expand the square. For each prime $u\mid d$ put
$$
 B_u(v)=\sqrt u\,\widehat{(W_u-1)}(v).
$$
We have $B_u(0)=0$, $\mathbb E_v|B_u(v)|^2\le1$ by Parseval, and $|\widehat B_u(v)|\le u^{-1/2}$ by double transformation, all from $|W_u-1|\le1$ and the mean.

For a term $(a,t)$ let $f=(t,d/a)$. At primes $u\mid af$ the local coefficient of $w$ is one. At the other primes it is $u^{-1/2}B_u(\kappa_u z)$ for a unit $\kappa_u$ independent of $z$. Call the latter primes active. Thus the extracted numerical factor is $\sqrt{af/d}$. For a pair $(a,t),(a',t')$ let $b$ be the product of primes active exactly once. After extracting both factors every Fourier coefficient of the remaining periodic product in $z$, including the indicator $(z,d)=1$, is bounded by $1/\sqrt b$. At a single occurrence $B_u(0)=0$ permits us to remove the local indicator and use the Fourier bound on $B_u$. At a double occurrence use Cauchy–Schwarz on the local average. Inactive primes cost at most one.

The two cutoffs on $z$ give an interval of length $O(S/e)$ and the outside phase is linear. For any translate $\beta$, summing the geometric bounds over $\beta+j/d$ costs $O(S/e+d\log(2d))$. The closest point to an integer costs $O(S/e)$ and, ordering the others by distance, the $i$-th remaining point costs $O(d/i)$. Since $S>d^5/2$ and $e\le\sqrt{2S}$, the total for this pair after extracting factors is $\ll S/(e\sqrt b)$.

For fixed $a,f$ the scalar sum over $t$ is bounded by
$$
 \sqrt{af/d}\,\frac{\sqrt{FHd/(Sa)}}{f}=\sqrt{FH/S}\, f^{-1/2}.
$$
Each prime has three possible states in each term, active, dividing $a$, or dividing $f$, with weights $1,1,u^{-1/2}$. The extra $1/\sqrt b$ multiplies the weight by $u^{-1/2}$ exactly when one term is active. Writing $v=u^{-1/2}$, the local sum is $1+(1+v)^2+2v(1+v)=2+4v+3v^2$. Consequently
$$
 \sum_{e\mid s}|c_s|^2
 \ll \frac{FH}{e}\prod_{\substack{u\mid d\\ u\ {\rm prime}}}(2+4u^{-1/2}+3/u)
 \le\frac{H}{e}\,2^r\exp(o(r)).
$$
The same bound holds if some coefficients are set to zero since the left side can only decrease.

### Averaging the moving character

Put $m_0=\lceil L^{0.05}\rceil$, $z_0=2m_0$. Take independent fair signs $\lambda_u$ at primes and $\lambda_s=\prod_{u\mid s}\lambda_u$ on squarefree indices, taking the product over primes. Then
$$
 \left\|\sum_s c_s\lambda_s\right\|_{2m_0}^2
 \le\sum_s z_0^{\omega(s)}|c_s|^2
 \le H\,2^r\exp(o(r)).
$$
For the first inequality condition on all but one sign and write the polynomial as $A+\lambda_u B$. Expand the product of $m_0$ factors and their conjugates. Averaging cancels odd terms, and absolute values of even terms are bounded using
$\binom{2m_0}{2i}\le \binom{m_0}{i}(2m_0)^i$
by successive ratios. This bounds the conditional mean by $(|A|^2+z_0|B|^2)^{m_0}$. Minkowski in $L^{m_0}$ and induction give the claim.

For the second inequality take the smallest $\lfloor\omega(s)/2\rfloor$ prime factors. Their product is at most $\sqrt s$, so
$$
 z_0^{\omega(s)}\le z_0\sum_{e\mid s,\ e\le\sqrt{2S}} z_0^{2\omega(e)}.
$$
By (48) the cost beyond $H2^r\exp(o(r))$ is at most $z_0\prod_{u\le 2S,\ u\ {\rm prime}}(1+z_0^2/u)=\exp(o(r))$ by the prime reciprocal sum and $L^{0.10}\log L=o(r)$.

For a fixed choice of the three parameters, majorize the nonnegative $2m_0$-moment over $p\in\mathcal P_P$ by $O(L)$ times the average over **odd integers** $n\in[P,2P)$, using $(s/n)$ in place of $\chi_p(s)$. In each monomial in the expansion the Jacobi factors have common period dividing $8\prod_{i\le 2m_0}s_i$. Conditional on $n\bmod 8$, CRT gives independent uniform residues modulo each odd prime $u$ in these indices over a complete period. Reciprocity writes $(u/n)$ as $(n/u)$ times a sign fixed by $n\bmod 8$. Hence the joint distribution is that of independent signs, each odd prime coordinate replaced independently by zero with probability $1/u$. The law for the odd coordinates does not depend on $n\bmod8$, so $(2/n)$ supplies an independent fair sign at two. The full-period contribution is exactly this random polynomial moment by linearity, with the same norm bound after conditioning on the zero coordinates by the deletion observation after (48).

There are at most $N_*^{2m_0}$ monomials with nonzero coefficient, their periods are $\le8N_*^{2m_0}$, and $|c_s|\le N_*$ by uniqueness of $at^2$ for squarefree $a$. The error in the odd-integer average is thus
$$
 O(P^{-1}\exp(O(m_0\log N_*)))=P^{-1+o(1)},
$$
because $m_0\log N_*\ll L^{0.55}=o(\log P)$. Taking a maximum inside the moment costs at most $(4dN_*^2)^{1/(2m_0)}$ in norm. This and the $O(L)^{1/(2m_0)}$ prime restriction are $\exp(o(r))$ since $\log N_*/m_0\ll rL^{-0.02}$. Summing the bounds over $O(\log N_*)$ blocks and using the norm to bound the mean proves (47).

## Forcing a common rational shift

Set $B_\le=B-B_>$. From (47),
$$
 \mathbb E|B_\le|\ge\sqrt H\,2^r\exp(-o(r)),
 \qquad
 |B_\le|\ll\sum_{s\le d^5}\sum_{a\mid d}\sqrt{FHd/(sa)}
 \le\sqrt H\,d^{3+o(1)}.
$$
The upper bound uses $2^r,F=d^{o(1)}$ and $\sum_{s\le d^5}s^{-1/2}\ll d^{5/2}$. Bounding the expectation separately on the event $|B_\le|\ge\sqrt H$ and its complement gives success probability at least $d^{-10}$. Every successful tuple has distinct entries.

In such a tuple all $sa$ here are less than every tuple prime. The only restriction on $t$ from $\chi_q(t^2)$ is coprimality to $p_1p_2$. Dropping that restriction costs $O(\sqrt H\,d^5/R)$ by counting multiples of each prime up to $\sqrt{FHd/(sa)}$. After splitting $t$ into progressions modulo $d$, the $w$ factor is constant on each, and the leading coefficient of the quadratic phase in the new variable is $\alpha=\xi sad^2$. Define
$$
 M_0=\left\lfloor\frac{\sqrt{FHd/(sa)}}{d}\right\rfloor+1.
$$
It bounds the length of the progression and exceeds every fixed power of $d$ uniformly, since $M_0^2\ge H/(sad)\ge H/d^7$. The sum of these bounds over all progressions and all $s,a$ is $\ll\sqrt H\,d^5$ by the preceding square root sum and $d\ll\sqrt{FHd/(sa)}$. The smooth factor has bounded variation along each progression since $sat^2$ increases. Partial summation implies that one unweighted quadratic sum of length at most $M_0$ has modulus at least $M_0d^{-12}$, as otherwise the total would be $o(\sqrt H)$.

For a reduced fraction $c/b$ with $|\alpha-c/b|\le b^{-2}$ the squared modulus of this sum is
$$
 \ll M_0^2/b+(M_0+b)\log(2b).
$$
Indeed differencing bounds it by $O(M_0+\sum_{1\le h\le M_0}\min(M_0,\|2h\alpha\|^{-1}))$, writing $\|\cdot\|$ for distance to the nearest integer. In blocks of $\lfloor b/8\rfloor$ successive shifts the points are separated by at least $1/(2b)$ for $b\ge16$. For differences $1\le j\le b/8$ the rational contribution has distance at least $1/b$ from an integer and the error is at most $1/(4b)$. Each block therefore costs $O(M_0+b\log(2b))$, while $b<16$ is immediate.

Use Dirichlet approximation with cutoff $\lfloor M_0^2/d^{40}\rfloor$. This gives the required approximation with $b\le M_0^2/d^{40}$ and $\|b\alpha\|\le2d^{40}/M_0^2$. If $b>d^{30}$ the squared bound divided by $M_0^2$ is $\ll d^{-30}+(M_0^{-1}+d^{-40})\log(2b)=o(d^{-24})$ because $\log(2b)\ll\log R=o(d)$. Thus
$$
 m'=bsad^2\le d^{40},\qquad
 \|m'\xi\|\le 2d^{47}/H\le d^{60}/H.
$$
Let $z$ be the centered representative of $m'j d^{-1}\bmod q$. Then $J'=dz$ satisfies
$$
 J'\equiv m'j\pmod q,\qquad |J'|\le dq\,d^{60}/H\le Xd^{70}.
$$

Fix all but the last $R$ prime while retaining success probability at least $d^{-10}$ over that prime. For two successes their cross difference $J'_1m'_2-J'_2m'_1$ is divisible by the common fixed subproduct since the shifts $j_p$ are fixed on its primes. The cross difference has absolute value at most $2Xd^{110}$ and the subproduct is at least $XH/(2R)>2Xd^{110}$. All successful fractions thus equal one reduced $J/m$. Every $m'$ is smaller than every tuple prime, so reduction preserves the congruence. We have a set $\mathcal T$ of $N\gg d^{-10}R/\log R$ distinct primes in $[R,2R)$ satisfying
$$
 m j_p\equiv J\pmod p,\qquad 1\le m\le d^{40},\qquad |J|\le Xd^{70}. \tag{49}
$$

## Counting square classes by elementary orthogonality

Write $\delta_p=\epsilon_p\chi_p(m)$ on $\mathcal T$. Since $\delta_p\chi_p(mx+J)=g_p(x)$, a proportion at least $\delta/2$ of $A$ has $\sum_{p\in\mathcal T}\delta_p\chi_p(mx+J)\ge\delta N/2$, by averaging and the upper bound $N$. Ignore the at most one zero of $mx+J$. Each remaining point determines a signed squarefree integer $D$ and a positive integer $y$ by
$$
 mx+J=Dy^2,\qquad |D|y^2\le B_0:=Xd^{71}.
$$
At most $O(L/\log R)$ of the primes divide $y$, which is $o(N)$. Each distinct $D$ obtained therefore satisfies
$$
 \sum_{p\in\mathcal T}\delta_p\chi_p(D)\ge\delta N/3.
$$
Let $\mathcal D$ be this set of classes. We give the count without an analytic large sieve.

For $a_0=\lceil4L/\log R\rceil$ and $U=(2R)^{a_0}\ge X^4$, use the coefficients
$$
 b_j=\sum_{\substack{(p_1,\dots,p_{a_0})\in\mathcal T^{a_0}\\
              p_1\cdots p_{a_0}=j}}\delta_{p_1}\cdots\delta_{p_{a_0}}\qquad(1\le j\le U).
$$
Each nonempty fiber has at most $a_0!$ members by unique factorization, even with repeats. Hence $\sum_j |b_j|^2\le a_0!N^{a_0}$. For positive odd $j$ put $v_D(j)=(D/j)$, the Jacobi symbol, and put $v_D(j)=0$ for even $j$. Multiplicativity gives
$$
 \sum_{j\le U} b_j v_D(j)\ge(\delta N/3)^{a_0}.
$$

For $D\ne E$ in $\mathcal D$ the product $v_D v_E$ has period dividing $8|DE|$ and zero complete mean. To see this, on odd inputs factor out the reciprocity signs, which depend only on the residue modulo eight. If some odd prime divides exactly one of $D,E$, its Legendre factor then has zero average independently of all other coordinates by CRT. Otherwise the odd prime divisors coincide. Their local product is the indicator of coprimality with the odd part. The remaining sign is a nontrivial product of $(-1/j)$ and $(2/j)$, as $D$ and $E$ differ in sign or parity. Each of these two signs and their product averages to zero over odd classes modulo eight. This also handles the classes $1,-1,2,-2$.

Consequently the matrix $G_{D,E}=\sum_{j\le U}v_D(j)v_E(j)$ has diagonal at most $U$ and off-diagonal entries of modulus at most $8B_0^2$. Each absolute row sum is $\le U+16B_0^3\le2U$ since $|\mathcal D|\le2B_0$ and $B_0=X^{1+o(1)}$. For any real vector $z$, use $2|z_D z_E|\le z_D^2+z_E^2$ to get
$$
 \left\|\sum_D z_D v_D\right\|_2^2\le2U\sum_D z_D^2.
$$
Choosing $z_D=\sum_j b_jv_D(j)$ and applying Cauchy–Schwarz to $\sum_D z_D^2=\langle b,\sum_D z_Dv_D\rangle$ gives
$$
 |\mathcal D|(\delta N/3)^{2a_0}\le 2U\,a_0!N^{a_0}.
$$
Thus $\log|\mathcal D|\le O(1)+a_0(10\log d+O_\delta(\log L))=O(L^{0.99})$, using $a_0\log d\ll L^{0.99}$ and $a_0\log L\ll L^{3/4}\log L$.

One class now contains $\ge\sqrt X\exp(-O(L^{0.99}))$ points. Distinct points give distinct positive $y\le\sqrt{B_0/|D|}$, which forces $|D|\le\exp(O(L^{0.99}))$. Any common prime of $m,D$ divides $J$ by the defining equation, contrary to $(m,J)=1$. This proves (42) under the inputs at the start.
