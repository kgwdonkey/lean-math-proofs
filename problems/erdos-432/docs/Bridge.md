# 5. From many local biases to one positive moment

This section joins [Head.md](Head.md) to [Tail.md](Tail.md). It adapts the three scales in [Everglaise, version 1, §9](https://hexagonmath.org/pdf/2612.04483v1) to the cleaned support in [Front.md](Front.md). We subdivide logarithms and use a window for the last cell.

Call either translated cleaned summand $A\subset[1,X]$. Put $L=\log X$, $\ell=\log L$. Its size is $\gg\sqrt X/L^{C+4}$, so every fixed proportion exceeds $\sqrt X/L^{C+10}$ for large $X$. In $L^{0.2}\le\log p\le L^{0.996}$ call $p$ useful if some $g_p(x)=\epsilon_p\chi_p(x+j_p)$ with sign $\pm1$ satisfies $\mathbb E_A g_p\ge\delta$ for the fixed $\delta>0$ in the Fourier comparison. Fix those choices once. The other primes in the range have reciprocal sum at most $10^{-5}\ell$.

## Cells and restrictions

Take cells $[U,2U)$ with $U$ a power of two. Use entire cells in the indicated intervals. A cell is good if at least half its primes are useful. Let $G_U$ average $g_p$ over the $\gg U/\log U$ useful primes there. For every $A'\subseteq A$ of fixed positive relative size, (3) gives
$$
 \sum_{p\ \mathrm{useful}}\frac{\log p}p
  |\mathbb E_{A'}g_p-\mathbb E_Ag_p|^2\ll\ell
$$
by comparing both empirical measures with the same uniform probability. By Cauchy–Schwarz each good cell where $\mathbb E_{A'}G_U<\delta/2$ costs $\gg\delta^2$ in this sum. Only $O_\delta(\ell)$ can fail for a given $A'$. If the mean is at least $\delta/2$, imposing $G_U\ge\delta/4$ keeps a $\delta/4$ proportion or more since $G_U\le1$.

Choose a good $R$ cell with $L^{1/4}\le\log R\le L^{1/2}$. The total reciprocal weight there is $(1/4+o(1))\ell$ by Mertens, and each bad cell spends at least a quarter of its weight on other primes. Restrict to $A_R$ as above.

Use disjoint intervals $[Y,2Y)$ for **logarithms**, with $Y$ a power of two and $[Y,2Y]\subset[L^{0.991},L^{0.994}]$. Their number is $(0.003/\log 2+o(1))\ell$. For some interval fewer than $5\%$ of the entire cells inside are bad. Indeed each bad cell costs at least $(1-o(1))/(8Y)$ by the prime number theorem and $p<2U$. There are $Y/\log 2+O(1)$ cells per interval. Otherwise the coefficient of $\ell$ spent would be at least
$$
 (1-o(1))\frac{0.003\cdot0.05}{8(\log 2)^2}>10^{-5}.
$$

Let $k$ be the even integer nearest to $(L+\log R)/(3Y)$, which grows to infinity and is $O(L^{0.009})$. Put $D=(L+\log R)/k=3Y+o(Y)$. Take $\log P\in[1.2Y,1.4Y]$ and let $\log Z$ vary over
$$
  |\log P+\log Z-D|\le L^{0.1}.
$$
For large $X$ every possible $Z$ cell lies wholly inside the chosen logarithmic interval, disjoint from the $P$ band. For each $P$ there are $J=2L^{0.1}/\log 2+O(1)$ choices of $Z$, and each $Z$ is used at most $2L^{0.1}/\log 2+O(1)$ times. There are $(0.2+o(1))Y/\log 2$ choices of $P$. Deleting bad $P$ and those where the mean on $A_R$ is too small leaves at least $(0.15-o(1))Y/\log 2$. Over all these $P$ the number of pairs lost to bad $Z$ is at most $(0.05+o(1))YJ/\log 2$. Thus we may fix a remaining $P$ with at least $J/2$ good choices of $Z$. Restrict $A_R$ to $A_{RP}$ using $P$. The $O_\delta(\ell)$ losses for this new subset leave a choice of $Z$, so the last restriction yields $A'$ with $|A'|\gg_\delta |A|$ on which all three means exceed or equal $\delta/4$. In particular
$$
 H=P^kZ^kR^2/X=R^3\exp(O(kL^{0.1}))=R^{3+o(1)}.
$$

## Auxiliary primes and the weight

Among primes with $L^{0.01}\le\log u\le L^{0.02}$ retain those regular in (3). By Mertens their total $\log u/u$ weight is $(1+o(1))L^{0.02}$, as the loss is $O(\ell^7)$. Their total log weight exceeds $L^{-0.01}\log R$ since every such $u$ is at least $\exp(L^{0.01})$. Multiply distinct ones until this latter threshold for the log of the product is first reached. Write $d$ for the product, $r$ for the number of factors. Thus $\log d=L^{-0.01}\log R+O(L^{0.02})$, and $r\ge L^{-0.03}\log R$.

The cleaned $A$ occupies at most $(1/2+\ell^{-3})u$ residue classes at each such prime. Complete to $(u+1)/2$ classes if short, and otherwise choose uniformly that many occupied classes. Take independent choices for the different primes and denote the resulting sets by $T_u$. A given point of $A'$ survives all restrictions with probability at least $(1+2\ell^{-3})^{-r}=\exp(-o(r))$. Some realization thus retains $\gg_\delta |A|\exp(-o(r))$ points. Take $W_u=u\mathbf1_{T_u}/|T_u|$ and $W=\prod W_u$. These factors have mean one and lie in $[0,2]$. On survivors $W=2^r\prod_{u\mid d,\,u\ {\rm prime}}(1+1/u)^{-1}=(1+o(1))2^r$. All other terms in the moment are nonnegative, since $k$ is even and $\Psi$ is the majorant from Section 4. This proves (45) as $k+\ell=o(r)$. We can now use the calculation in [Tail.md](Tail.md) separately on the two sides.
