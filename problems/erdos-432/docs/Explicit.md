# An explicit lower bound at each cutoff

Use the counting functions and maxima of [Finite.md](Finite.md). An admissible pair consists of infinite sets of positive integers whose **distinct** sums are pairwise coprime. For integers $j\ge1$ and $N\ge 2^{4\cdot4^{\max(5,j)}}$, write $L=\log N$ and $\ell=\log L$ with natural logarithms. There is an admissible pair $A,B$ with $B(N)=j\le A(N)$, every sum through $N$ prime, and
$$
 \min\{A(N),S(N)\}\ \ge\
 \frac{N}{128 L}\left(\frac{\ell}{1536 L}\right)^{j-1}.
 \tag{1}
$$
The pair may depend on both $N$ and $j$.

## Integer estimates

Set $u=\log_2 N$, $v=\log_2 u$, $k=\lfloor(v-2)/2\rfloor$, $t=4^k$, $D=128t$. Then $k\ge\max(5,j)$ and $4t\le u<16t$. The following steps explain the integer theorem **sharp_lower** in [SharpLower](../Erdos432Balance.lean).

- [Wheel](../Erdos432Balance.lean) supplies $1\le W\le2^t$ with $k\phi(W)\le2W$. Let $M$ count the integers in $[1,N]$ coprime to $W$. Since $W\le2^t\le N$, **wheel_rows** in [LiftGeneral](../Erdos432Balance.lean) gives $kM\le4N$.
- By [Scale](../Erdos432Balance.lean), $D,2DW,8jD^2W$ and $2j\,16^{j-1}D^j$ are all at most $N$. Thus [High](../Erdos432Balance.lean) applies, giving $H<N$ with $C=\pi(N)-\pi(H)<H$ and $N\le D\min(H,C)$. In particular $W\le H$ and $4jM\le\lfloor H/W\rfloor C$ by **grid_budget**.
- **infinite_prime_grid_general** in [LiftGeneral](../Erdos432Balance.lean) now gives the infinite pair with $B(N)=j$ and the stated prime condition. For either $R=A(N)$ or $R=S(N)$ we have $C^j\le 2R(4M)^{j-1}$. Multiplying by $D^j k^{j-1}$ and cancelling $N^{j-1}$ gives **scale_bound**,
  $$
  Nk^{j-1}\le 2R\,16^{j-1}D^j.
  $$
  Since $2j\,16^{j-1}D^j\le N\le Nk^{j-1}$, we also have $R\ge j$.

## Passage to logarithms

The final conversion is formalized as **log_bound** and **log_lower**. Here is the calculation in real variables. We have $D\le32u$ and $v<2k+4\le3k$. Therefore
$$
 R\ge\frac{N}{2D}\left(\frac{k}{16D}\right)^{j-1}
 \ge\frac{N}{64u}\left(\frac{v}{1536u}\right)^{j-1}.
$$
Since $u=L/\log 2$, $\log 2>1/2$ and $v/u=(\ell-\log\log2)/L\ge\ell/L$, this proves (1). For fixed $j$, it gives $M_j(N)\ge F_j(N)/(128\cdot1536^{j-1})$ and the same bound multiplied by $j$ for $P_j(N)$. Real cutoffs $x$ give the same asymptotic lower bounds by taking $N=\lfloor x\rfloor$, since $F_j(N)/F_j(x)\to1$.

The estimate is uniform for $1\le j\le k$. Even for $j=k=\ell/\log4+O(1)$, taking logarithms in (1) yields
$$
 \log(N/R)\le\frac{\ell^2-\ell\log\ell}{\log4}+O(\ell).
$$
Thus the smaller count can grow on the order of $\log\log N$ while the distinct sum count is $N^{1-o(1)}$ at the chosen cutoff. This quantifier allows a different infinite pair at each cutoff.
