## 7. Sharpness along a prescribed set of scales

Use the column and row strategy of [Asaka-Astronage, Sections 2–6](https://github.com/Asaka-Astronage/erdos-432/blob/main/PAPER_EN.md). The fixed-stage estimates are proved separately in [Lower.md](Lower.md) from Polymath Theorems 2.3, 3.5(i) and 3.6(i). Here we only keep track of simultaneous primality of specified shifts. The selection step uses a finite union inequality and a diagonal subsequence of real numbers.

For every odd prime $p$ put $Q_p=\{t^2:t\in\mathbb F_p\}$, including zero. Put $Q_2=\{1\}$. At any fixed stage $I$, let $H=\bigcup_{j=1}^I H_j$ consist of disjoint groups of $J_j=2^{2^j}$ distinct positive odd squares. For **every sufficiently large integer $N$** there is a probability $\nu_N$ on $[N,2N]\cap\mathbb Z$ with the following properties.

* For each $r\in H_j$, the probability that $n+r$ is prime is at least $c_1/J_j$. For distinct $r,s\in H_j$, the probability that both $n+r,n+s$ are prime is at most $C_1/J_j^2$. The positive constants $c_1,C_1$ are absolute.
* On the support, $-n\bmod p\notin Q_p$ for $p\le z(N)$, with $z(N)\to\infty$.
* $\sum_n\nu_N(n)^2\le(\log N)^{D_H}/N$, with $D_H$ fixed at this stage.

If condition 3 of Section 1 fails, choose increasing $X_i\to\infty$ with $h(X_i)\le X_i/(\log X_i)^{2i}$, spacing them so $N_i=\lfloor X_i/3\rfloor$ strictly increase. From now on all cutoffs for the input are drawn from this sequence $N_i$. We use no regularity of $h$.

### 7.1 Reserving rows for selected sets of columns

Maintain finite sets of candidate rows $R$ and columns $H$. The invariant is that for every prime $p$ some $q_p\in Q_p$ avoids all the residues $-r$ for $r\in R$. It holds initially with both sets empty. One may add an arbitrarily large positive odd square $h'$ as a new column such that the entries $r+h'$ are pairwise coprime and coprime to all old entries. For each prime dividing an old entry or a nonzero difference of rows prescribe a square root of $q_p$ for the new column's root, and impose odd parity. The prescriptions are compatible at $2$. The Chinese remainder theorem supplies arbitrarily large choices. Any common prime factor would belong to the avoided list.

At stage $I$ add group $H_I$ one column at a time this way, above all previous columns and scales. Fix the resulting tuple $H$. At each sufficiently large $N_i$ sample a support row by $\nu_{N_i}$ and write $P(n)=\{s\in H:n+s\text{ is prime}\}$. Call a nonempty $C\subseteq H$ **recurrent at stage $I$** if
$$
\limsup_{i\to\infty}\Pr(C\subseteq P(n))>0.
$$
Reserve a new row block for each such $C$, successively. There are only finitely many. Primality of the other entries on that block is immaterial.

Fix $s\in C$. There is $\eta>0$ such that $\Pr(C\subseteq P(n))\ge\eta$ for arbitrarily large $i$. We may take $N_i$ larger than all previously used cutoffs, all sums $r+h$ on $R\times H$, and $\max H$. Cauchy–Schwarz gives at least $\eta^2N_i/(\log N_i)^{D_H}$ support rows satisfying the event. Among them keep the largest residue class modulo $q=\max(8,1+\max H)$. The resulting block $U$ satisfies
$$
\frac{\eta^2}{q}\frac{N_i}{(\log N_i)^{D_H}}\le |U|\le N_i/q+1.
$$
The lower bound exceeds $X_i/(\log X_i)^i$ for sufficiently large $i$, as $D_H,q,\eta$ are fixed and $N_i\sim X_i/3$. All entries of $U\times C$ are distinct primes. Indeed, reducing an equality modulo $q$ first identifies the columns and then the rows.

Take $i$ large enough that $z(N_i)$ exceeds every prime divisor of any $r+s$ for $r\in R$. For primes $p\le z(N_i)$ all old witnesses still work by the support condition. For $z(N_i)<p\le N_i$ use $s$ as a square residue witness, since every $n+s$ for $n\in U$ is a prime greater than $N_i$ and the old entries in column $s$ avoid $p$. For $p>N_i$ use $|R\cup U|\le N_i/2<|Q_p|$, ensured by $q\ge8$ and the fixed size of $R$. Thus we may add $U$ to $R$. Having reserved all blocks we proceed to the next stage.

### 7.2 Choosing one infinite compatible sequence

At each fixed stage $I$ take one sufficiently late cutoff from the input sequence to define a probability law $\lambda_I$ for $P(n)$. Require every nonempty $C$ that is **not** recurrent at this stage to have $\lambda_I(C\subseteq P(n))<1/I$. This is possible because each such probability tends to zero and only finitely many sets are involved. This law is used only for the choice of blocks.

Write $E_C$ for the event that all the specified columns in $C$ appear in the sampled set, and $B_j$ for the event that at least one column in $H_j$ appears. Under $\lambda_I$ with $I\ge j$, the number $Z$ of appearing columns from $H_j$ satisfies $\mathbb E Z\ge c_1$ and $\mathbb E Z^2\le\mathbb E Z+C_1$. Hence
$$
\lambda_I(B_j)\ge\frac{(\mathbb E Z)^2}{\mathbb E Z^2}\ge\frac{c_1^2}{c_1+C_1}>0.
$$
There are countably many events involving finitely many column labels. By diagonal extraction take an increasing subsequence of stages on which all their probabilities converge, writing $q(E)$ for each limit. Events involving new labels need only be evaluated after those labels have been introduced. Every finite probability inequality used below passes to this limit.

Start with $C=\varnothing$. Maintain
$$
\limsup_{j\to\infty} q(E_C\cap B_j)>0.
$$
This holds at the start by the preceding bound. We show how to extend $C$ by a column in a group later than any prescribed stage. For some $\delta>0$ there are infinitely many arbitrarily late indices $j$ with $q(E_C\cap B_j)\ge\delta$. Among them there must be a $j$ with
$$
\limsup_{k\to\infty}q(E_C\cap B_j\cap B_k)>0.
$$
Otherwise choose $m$ with $m\delta>2$ and successively take $m$ such indices so late that every pair of their events $E_C\cap B_j$ has intersection of probability less than $1/m^2$. The two-term inclusion-exclusion lower bound for their union is at least $m\delta-\binom m2/m^2>1$, impossible. Since $H_j$ is finite, the union bound gives some $s\in H_j$ such that $C'=C\cup\{s\}$ still satisfies the maintained inequality.

In particular $q(E_{C'})>0$. At sufficiently late stages $I$ of the convergent subsequence $\lambda_I(E_{C'})>1/I$, so $C'$ was recurrent at that stage. Choose such a stage after adding the new column and keep its reserved block for $C'$. Repeat with $C'$ and require the next group to be later than this chosen stage.

Let $B$ be the selected columns and $A$ the union of the kept blocks. Both are infinite. Each newly selected column was protected on all earlier rows when it was created. Each newly kept block provides distinct primes at the selected columns, larger than all entries on earlier rows at these columns. Induction proves that entries at any two different positions of $A\times B$ are coprime, hence distinct.

### 7.3 Consequences for growth orders

At each index $i$ used by a kept block, its first-column entries are at most $3N_i\le X_i$. Hence $S(X_i)\ge X_i/(\log X_i)^i$ and $S(X_i)/h(X_i)\ge(\log X_i)^i\to\infty$. This proves the contrapositive of $2\Rightarrow3$ in Section 1 independently of the upper bound. Given (U), $3\Rightarrow1$ follows and $1\Rightarrow2$ is immediate.

Finally, for any countable collection of admissible pairs let $S_j$ be their counts. Assuming (U), choose $T_n\uparrow\infty$ so that $S_j(X)\le X/(\log X)^{2n}$ for $j\le n$ and $X\ge T_n$. Set $h(X)=X/(\log X)^n$ for $T_n\le X<T_{n+1}$ and define it positively below $T_1$. Condition 3 fails, and $S_j=o(h)$ for each fixed $j$. The construction provides one pair whose count divided by each $S_j$ tends to infinity along a common sequence.
