# One-cutoff maxima with a prescribed minimum number of summands

Fix an integer $j\ge1$. Call a pair $A,B$ admissible if both are infinite subsets of the positive integers and the distinct values in $A+B$ are pairwise coprime. Let $A(X),B(X),S(X)$ count the elements up to $X$ of $A,B,A+B$, respectively. Define
$$
 L=\log X,\qquad \ell=\log L,\qquad
 F_j(X)=\frac{X\ell^{j-1}}{L^j}.
$$
Let $M_j(X)$ and $P_j(X)$ be the respective maxima of $S(X)$ and $A(X)B(X)$ over admissible pairs with $\min(A(X),B(X))\ge j$. The pair may be chosen anew at each cutoff. For large $X$ the construction below makes the family nonempty, and the maxima exist since only finitely many initial segments are possible.

**Proposed theorem.** For each fixed $j$,
$$
 M_j(X)\asymp_j P_j(X)\asymp_j F_j(X).
 \tag{F}
$$
The lower bounds and the upper bounds when the smaller count is bounded are independent of the proposed inverse-sieve argument. In particular, if the constraint is $\min(A(X),B(X))=j$, the two-sided order in (F) follows from classical results alone. The upper bound for unrestricted larger counts uses the uniform finite conclusion of the analytic argument. For $j=1$ the sumset maximum also has a separate elementary upper bound, given below.

## 1. A uniform bound for fixed shifts

Let $E,D$ be two integer sets of diameter at most $X$ satisfying (C) of [Front.md](Front.md). For this section (C) means that each residue class modulo a prime which meets both sets contains exactly one point from each. Assume $|D|\ge j$. We claim
$$
 |E|\ll_j F_j(X).
 \tag{F1}
$$
Choose any $j$ different elements of $D$ and let $\Delta$ be the product of their positive pairwise distances, with empty product one. Put $Z=X^{1/(8j)}$. For each prime $p\le L^2$ forbid one class occupied by a selected element. For $L^2<p\le Z$ with $p\nmid\Delta$ forbid all $j$ selected classes. Ignore the remaining primes. Denote the number forbidden by $a_p$, so $a_p=1$ or $j$ and always $a_p<p$ for large $X$. By (C) at most $jZ$ elements of $E$ occupy a forbidden class at any of the primes together. Delete them to get $E'$. The deletion is $o_j(F_j(X))$. If $E'$ is empty the claim follows.

For each prime used take the test equal to one outside the forbidden classes and $-(p-a_p)/a_p$ on them. Its mean is zero and its mean square is $(p-a_p)/a_p$. Apply (1a) of [Front.md](Front.md) to the products of these tests. At each squarefree product $q$ of selected primes the sum of squared empirical Fourier coefficients of $E'$ at reduced fractions with denominator $q$ is at least $\prod_{p\mid q}a_p/(p-a_p)$. The total of the latter weights, including $q=1$, is
$$
 \prod_{p\le L^2}(1-1/p)^{-1}
 \prod_{\substack{L^2<p\le Z\\p\nmid\Delta}}(1-j/p)^{-1}
 \asymp_j \ell (L/\ell)^j.
$$
Indeed $\Delta\le X^{j(j-1)/2}$, so omitting its prime factors above $L^2$ costs $O_j(1/L)$ in the logarithm. The remaining estimate follows from [Mertens' theorems](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/). The first product supplies the extra factor $\ell$ compared with sieving only above $L^2$.

Under the normalized weights each prime has inclusion probability $a_p/p$. Hence
$$
 \mathbb E\log q\le j\sum_{p\le Z}\frac{\log p}{p}
 =L/8+O_j(1).
$$
At least half the weight has $q\le\sqrt X$ for large $X$, by Markov's inequality. The additive large sieve (1) bounds the sum over these denominators by $O(X/|E'|)$. This gives (F1).

In particular take $E$ to be the larger truncated summand and $D$ the negative of the smaller one, interchanging the roles of the original two sides if needed. The hypothesis holds because two distinct elements of one side and the same element of the other would give distinct sums. With $b=\min(A(X),B(X))$, for $j\le b<2j+9$ we obtain
$$
 S(X)\le A(X)B(X)=b|E|\ll_j F_j(X).
$$
For $b\ge2j+9$ use the **proposed** exclusion of (F0) in [Front.md](Front.md) and the subsequent analytic argument, with its exponent $C=j$ and its size threshold $2j+9>2C+6$. It gives $A(X)B(X)=o_j(X/L^j)$ uniformly in that range. Uniformity is essential here. Otherwise an unbounded sequence of cutoffs with possibly different pairs and a fixed positive lower constant would give (F0). This proves the claimed upper bounds subject to that exclusion.

## 2. Lower bound from a prime rectangle

Put $T=\lfloor X\rfloor$ and use integers
$$
 W=\prod_{p\le L/4}p,\qquad
 N=\lfloor T/W\rfloor W,\qquad H=\lfloor 2N/3\rfloor.
$$
Write $U=(N/W)\phi(W)$, $V=\lfloor H/W\rfloor$ and $C=\pi(N)-\pi(H)$. Here $\phi$ is Euler's totient and $\pi$ counts primes. The prime number theorem and Mertens' product theorem, with Euler's constant $\gamma$, give
$$
 W=X^{1/4+o(1)},\quad N\sim X,\quad W\le H<N\le T<2H,\quad
 U\sim e^{-\gamma}X/\ell,\quad V=X^{3/4+o(1)},\quad C\sim X/(3L).
$$
In particular $4jU\le VC$ and $C>0$ for large $X$.

The lemma **prime_grid** in [PrimeGrid](../Erdos432Balance.lean) gives finite sets $A_0\subseteq[1,N]$, $B_0\subseteq[1,H]$ such that $|B_0|=j$, all their sums are primes in $(H,N]$, and
$$
 |A_0|\ge\frac{C^j}{2(4U)^{j-1}}
 \sim \frac{e^{(j-1)\gamma}}{2\cdot4^{j-1}3^j}F_j(X).
$$
Here are the counting details. Use the $U$ rows $x\in[1,N]$ prime to $W$ and the $V$ columns $y\in[1,H]$ divisible by $W$. Each column has $C$ neighbours, since $x=p-y$ works for every prime $p\in(H,N]$. Rows of degree at least $VC/(2U)$ carry at least $VC/2$ edges, so one column has at least $C/2$ such neighbours. Each retained row still has at least $VC/(4U)$ fresh neighbours after excluding fewer than $j$ previously chosen columns. Averaging over all columns, with excluded columns contributing zero, retains a proportion at least $C/(4U)$ at each further choice. This is **popular** in [Popular](../Erdos432Balance.lean).

Now apply **lift_prime_grid** in [Lift](../Erdos432Balance.lean) to this rectangle with upper cutoff $T$ and lower cutoff $H$. We use $N\le T<2H$ so every hypothesis remains valid. This choice prevents extra elements in $(N,T]$. The result is an infinite admissible pair whose initial segments through $T$ are exactly $A_0,B_0$. Translation by any one column already gives $|A_0|$ distinct sums through $X$. Thus $S(X)\ge |A_0|$, $A(X)B(X)=j|A_0|$ and $\min(A(X),B(X))=j$ eventually for this construction at each cutoff.

For clarity, the extension uses distinct residues $r,s\bmod p$ for each prime, with $r$ avoiding $-B_0$ and $s$ avoiding $A_0$. If $p\le H$, take a row and a reflected column as witnesses, since all entries are primes greater than $H$. For larger primes there are enough residues, because each side has at most $T-H<H$ elements by fixing one coordinate. These are the conditions of **free_of_prime** in [Necessary](../Erdos432Balance.lean). To insert a new row, impose the reserved row residue by CRT at every prime up to a bound exceeding all old sums, differences of columns and both cardinalities plus two. The new sums then avoid all primes that could divide an old sum or a second new sum. The witnesses persist at these primes and may be chosen anew at larger primes. Alternate sides, always inserting above the cutoff and above all previous elements. This is the construction of **extend** in [Extend](../Erdos432Balance.lean).

## 3. A refinement of the lower bound

The same method gives an explicit larger lower constant for both maxima by a paper argument. This refinement is separate from the Lean bounds above. Keep $W,N,T,U$ but now put $H=\lfloor2X/L\rfloor$ and recalculate $V,C$. We have $C\sim X/L$, $V=X^{3/4+o(1)}$. As before each column has exactly $C$ neighbours, so the mean row degree is $\mu=VC/U\to\infty$.

Count the sets of $j$ distinct columns adjacent to each row. If two row degrees differ by at least two, transferring one unit from the larger to the smaller does not increase the sum of the binomial coefficients, by Pascal's identity. The sum is therefore at least $U\binom{\lfloor\mu\rfloor}{j}$. Some $j$ columns $B_0$ have a common neighbourhood $A_0$ of size at least
$$
 U\binom{\lfloor\mu\rfloor}{j}\bigg/\binom Vj
 \sim U(C/U)^j\sim e^{(j-1)\gamma} F_j(X).
$$
Both $|A_0|$ and $|B_0|$ are at most $C$ by fixing a coordinate. Since $C+1\le H$, the same residue argument gives an extension above $T$ by **extend** and **free_of_small**. The condition $T<2H$ used in Section 2 is no longer needed.

For $t\in (B_0-B_0)\setminus\{0\}$ put $E_t=A_0\cap(A_0-t)$. Every sum of $E_t$ with $B_0\cup(B_0+t)$ is a prime in $(H,N]$. This gives (C) for $E_t$ and the negative of that union. The union has diameter at most $2H\le X$ and at least $j+1$ elements. Apply (F1) with $j+1$ to get $|E_t|\ll_j F_{j+1}(X)=o_j(F_j(X))$. Deleting all these exceptional rows costs $o_j(F_j(X))$ in total, and the remaining rows give $j$ distinct sums per row without collisions between rows. The deletion also preserves the extension conditions. Consequently, independently of the proposed upper bound,
$$
 \liminf_{X\to\infty}\frac{M_j(X)}{F_j(X)}
 \ge j e^{(j-1)\gamma},
 \qquad P_j(X)\ge M_j(X).
$$
In particular $M_1(X)\sim X/\log X$, because each distinct sum has a prime divisor and the prime divisors for distinct sums are disjoint. Thus $M_1(X)\le\pi(X)$.

## 4. Quantifiers and formalization

Under the proposed upper bound, changing the minimum from $j$ to $j+1$ gives an upper bound $O_j(F_{j+1}(X))=o_j(F_j(X))$. Hence every pair attaining a fixed positive proportion of either maximum has smaller count exactly $j$ at that cutoff, for all sufficiently large cutoffs. For any one fixed admissible infinite pair the smaller count tends to infinity. Applying the proposed bound with arbitrarily large fixed minimum then gives $A(X)B(X)=o(X/(\log X)^K)$ for every fixed $K$. The pairs constructed for the lower bound can instead change with $X$.

The Lean lemmas cited above verify the finite counting and extension steps of Section 2. The prime asymptotics, (F1), the refinement in Section 3 and the proposed uniform upper bound for two large summands are paper arguments.

