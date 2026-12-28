# Proof guide and verification boundary

The theorem names here belong to the namespace **Erdos432** in [the Lean module](../Erdos432Balance.lean). Formulas with decimal constants in that file use exact rational values in the reals. The notes [Front](Front.md), [Head](Head.md), [Bridge](Bridge.md) and [Tail](Tail.md) describe a proposed broader argument. Some steps below take a different route. Only the Lean declarations and their stated hypotheses are certified.

## 1. Size at a large cutoff

Let $M$ and $b$ be the larger and smaller cardinalities of two finite subsets of $[0,X]$ with pairwise coprime distinct sums. Label them $A,B$ in this order. Take $L=1+\lfloor\log_2 X\rfloor$. For $3\le T\le b$, $4T\le M$, $T^4\le X$, **Large.sieve** gives

$$
 M T^2 \le 10^7 X L^6.
$$

For $p<q\le T$ prime, take the frequencies $h/p+k/q$ with both numerators nonzero and reduced in their own prime ranges. The denominator in lowest terms is $pq$, and distinct frequencies are separated modulo one by at least $T^{-4}$. Write $W_A(t)=\sum_{a\in A} e^{2\pi iat}$. Use weights $W_B(h/p)W_B(k/q)$. Orthogonality gives the sum of the weighted $W_A$ over this prime pair as

$$
 \sum_{a\in A} (\ell_p(a)-b)(\ell_q(a)-b),\qquad
 \ell_p(a)=p\,\#\{y\in B:p\mid a+y\}.
$$

For each fixed $y$ there is at most one such $a$ per prime. Thus $\sum_a\ell_p(a)\le pb$, and the product expansion gives a lower bound $(M-p-q)b^2\ge Mb^2/2$. There is no restriction on how many pairs represent the same sum.

The sum of squares of the $A$ waves is bounded by $1000 XM$ using a finite sampling argument. The total squared norm of the prime-pair weights is at most $(3Tb^2L)^2$, since a nonzero difference of elements of $B$ has at most $L$ distinct prime divisors. There are at least $T^2/(16L^2)$ prime pairs. Cauchy–Schwarz proves the displayed sieve inequality.

**Large.dichotomy** takes $T=\min(b,\lfloor X^{1/4}\rfloor)$ and handles $4T>M$ separately. For infinite fixed sets with $Mb\ge X/(\log X)^m$, **Sift.large_product_forces_large_sides** rules out $Mb^2\le10^7 XL^6$ eventually, even along sparse cutoffs. Put $C=1600000000000000\cdot 4^{12}$. The resulting **Large.force_balance** is

$$
 M^2\le C X(\log X)^{12},
 \qquad X\le C b^2(\log X)^{2m+12}.
$$

This argument uses that both sets are fixed and infinite. The threshold in this last result may depend on them.

## 2. A uniform estimate for additive energy

**Large.energy_saving** applies to finite sets $A,B$ with no ordering of their sizes. Assume $|B|\ge X^{0.4999999}$. Let $F_t=\{a\in A:t-a\in A\}$. The energy is $\sum_t |F_t|^2$. Take $Q=\lfloor X^{0.49999985}\rfloor$ for sufficiently large $X$, and $r=10^8Q$. If the energy exceeds $|A|^2X^{0.4999999}$, then it exceeds $2r|A|^2$. Hence there are at least $r$ different sums in a set $H$, each with $|F_t|\ge r$. This follows by separating fibres smaller than $r$ and using $|F_t|\le |A|$ on the others.

For each prime $200<p\le Q$ put $S=\mathbb F_p\setminus(-B\bmod p)$ and $R_t=S\cap(t-S)$. At most $2p$ members of $F_t$ lie outside $R_t$ modulo $p$. For nonempty $U$ write $P(U)=p\sum_x\mu_U(x)^2$, with $\mu_U$ its empirical distribution modulo $p$. Expanding a square gives, for every real $c$ and set $R$,

$$
 P(U)\ge 2c\,\mu_U(R)-c^2|R|/p .
$$

Apply this to $F_t$ on $R_t$ and to $-B$ on $S^c$. With parameters $2.004,1.996$ one obtains an improvement over 4 if $|R_t|\le0.499p$. Reversing them suffices if $|S|>0.501p$. In the remaining case use $2,2$. The exceptional residues form a set $T_p$ of size at most $p/10$ by **Large.mirrors_card**. To see the geometric reason, compose each good reflection with one fixed good reflection. Every resulting translation has overlap at least $0.497p$ with $S$. If there were at least $p/10$ such translations, four doublings by Cauchy–Davenport would cover the group while keeping overlap at least $0.437p$. Its average is at most $0.501^2p$.

Thus $P(F_t)+P(B)+0.000008\,\mathbf1_{T_p}(t)\ge4.0000078$. Applying the same square inequality to $H$ with $c=4$ yields $P(H)\ge8\mu_H(T_p)-1.6$. Averaging and using **Large.reflected_step** gives

$$
 P(B)+10^{-6}P(H)+|H|^{-1}\sum_{t\in H}P(F_t)\ge4.000006 .
$$

Weight by $\log p/p$ and sum. **Leak.mertens_lower** and a bound for $p\le200$ give total weight at least $\log Q-203$. Every individual set has weighted score at most $1.00000001\log X+1$ by counting prime divisors of differences. For $\log Q\ge 0.4999998\log X+10000$ these bounds contradict each other. This proves the energy estimate. Its exponent saving is small and the proof does not give a practical numerical threshold.

## 3. The fixed side that an inverse theorem must handle

**Large.front** gives a common $Q$ for both orientations, with $X\le Q^2(\log X)^{2(m+10)}$ and $Q\ge X^{0.4999999}$ at every sufficiently large product cutoff of order $m$. In each orientation at least half the first set survives removal of all rows meeting a multiple of any prime up to $\lfloor\sqrt Q\rfloor$, even against the entire infinite opposite set. Every subset of the surviving rows has the energy bound above. For any two subpopulations of sizes at least $Q\log X$ drawn from the surviving rows and the opposite truncation respectively, **Leak.uniform_truncated** proves

$$
 \sum_{p\le Q} \frac{\log p}{p}
 \left[(|S_p|/p-1/2)^2+\|\mu_1-u_{S_p}\|_1^2+
                 \|\mu_2-u_{S_p^c}\|_1^2\right]
 \le 100(m+10)\log\log X+500.
$$

Here $\mu_2$ uses reflection, and $S_p$ is the complement of the reflected residues of the full opposite truncation. The two reference distributions are fixed before choosing the subpopulations.

**Large.obstruction** says that if $S(X)=o(X/\log^m X)$ fails for a fixed admissible pair, there is one fixed side $U$, either $A$ or $B$, with arbitrarily large cutoffs satisfying all of the following.

* $S(X)\ge X/\log^{m+1} X$, with the preceding conclusions at order $m+1$.
* There is an integer $k\ge10^6$ such that $(k-1)^{396}\le X< k^{396}$.
* Every relation $ax+J=dr^2$ with $0<|a|,|d|\le k$ and $J\in\mathbb Z$ captures strictly fewer than $k^{196}$ distinct $x$ in $U\cap[0,k^{396})$.

The last assertion uses **Split.sparse_quadratics_side** and the infinite pigeonhole principle. The scale may change with the cutoff. The side is chosen before any of the coefficients. The inverse step would contradict this last assertion by producing at least $k^{196}$ points on a single permitted relation. In principle the exponent margins suffice, since $196/396<1/2$. The existence of the relation is the missing part.

## 4. Parts of the inverse argument now verified

For an odd prime $p$ and a set $R$ of $(p+1)/2$ residues let $f=(p\mathbf1_R-|R|)/(p-|R|)$ and let $F$ be its unnormalized discrete Fourier transform. Write $\chi$ for the quadratic character. Suppose $\left|\sum_{z\in R}\chi(z+j)\right|\le\delta |R|$ for every shift $j$. For $t,s\ne0$ put

$$
 O(t,s)=\frac1{p(p-1)}\sum_{z\ne0}
 F\left(\frac{tsz^2}{sz^2-1}\right)
 \overline{F\left(\frac{t}{sz^2-1}\right)}.
$$

Terms with zero denominator contribute zero since Lean uses division by zero equal to zero and $F(0)=0$. **Fourier.coset_identity** decomposes the numerator into the autocorrelation of $F$ plus $\chi(s)$ times that of $\chi F$. A Gauss sum and Parseval bound the mean square of the sum of the two normalized absolute values by $256((p-1)^{-2}+\delta^2)$ in **Fourier.spectator_bound**. For any finite probability space on which $t$ is uniform on nonzero residues, $s$ is nonzero, and $\mathbb E|g|^2\le128$, **Fourier.signed_local** gives

$$
 |\mathbb E[O(t,s)\overline g]|\le256((p-1)^{-1}+\delta).
$$

The other variables can depend on $t$. **Fourier.half_coset_second** supplies a second-moment estimate for a uniformly sampled square coset. **Fourier.independent_pairs** is a separate tensorization result for independent coordinates. Its hypotheses still have to be checked in any application.

For the arithmetic sampling step, **Fourier.replace_cells** works with nonnegative weights $f_j$ on $A_j\subset[0,X_j]$ of total mass at most one over all cells and with $X_j f_j(a)\le C$. The moduli are $q_jd_i$ with coprime factors, $q_jd_i\le T_j$ and $T_j^2\le X_j$. All $a\in A_j$ are coprime to $d_i$. Let $w_i$ be nonnegative with sum at most one and $\sum_{i:p\mid d_i} w_i\le\eta$ for every prime. Write $D_{ij}$ for the full $\ell^1$ distance between the actual law modulo $q_jd_i$ and the law keeping the marginal modulo $q_j$ and resampling independently and uniformly among units modulo $d_i$. Then

$$
 \left(\sum_i w_i\sum_{j\in J}D_{ij}\right)^2\le128 |J| C\eta .
$$

The proof includes the Fourier comparison with the uniform lift, reduction to distinct Farey fractions, and the large sieve. **Fourier.freeze_telescope** can combine successive changes of law, provided its bounds for the two freezing errors and the frozen change are proved.

## 5. What still needs proof

* The local bounds in Section 4 do not construct the actual recursive histories of [Head](Head.md). One must obtain the initial moment after selecting the half sets and cells, control coincidences and denominators, prove the kernel and freezing estimates in the actual histories, and sum the restrictions for the norm part of (C5). The local results alone give no lower bound for a shifted character bias.
* The move from such biases to the positive moment (45) in [Bridge](Bridge.md) and recovery of a quadratic population in [Tail](Tail.md), including (48), have no Lean proof here. The stronger pointwise half-residue hypothesis of the online preprint cannot be inferred from pairwise coprimality. The integrated **Extend.half_fails_both** gives a concrete obstruction to that inference.
* On the lower side **Lower.divisor_moment**, **Lower.concentrated** and **Lower.l1_of_raw** remove a separate second-moment input for the indicated divisor weights. **Lower.RawSieve** remains an explicit assumption. One must construct nonnegative weights from the specified expansion with sufficient mass and support, prove single-prime lower bounds and joint-prime upper bounds, and keep their constants uniform over stages. Neither the raw sieve nor the earlier **FiniteSieve** is a theorem in the module. In particular **from_F_L1** remains conditional.
* The draft targets a classification of functions bounding every fixed pair. A characterization of every individual function occurring up to two-sided constant factors is a separate question.
