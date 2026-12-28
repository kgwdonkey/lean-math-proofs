# A two-colour characterization of recurring differences

## 1. Notation and results

For $A\subseteq\mathbb N=\{0,1,\ldots\}$ let $D(A)$ consist of integers $d$ with infinitely many ordered representations $a-b=d$ in $A^2$. It is symmetric. It contains zero exactly for infinite $A$. A set in $\mathbb Z$ is syndetic if every interval of some fixed positive length meets it. Equivalently, every integer lies within a fixed integer radius $R$ of the set.

Given $c:\mathbb N\to\{0,1\}$ define

$$
C_i=\{t\ge0:\exists N\ \forall a\in A,\ a\ge N\Rightarrow c(a+t)=i\}.
$$

The threshold can depend on the shift. Write $p_S(L)=\max_{u\ge0}|S\cap[u,u+L)|$ and $d^*(S)=\inf_{L\ge1}p_S(L)/L$. The infimum is also the limit, since splitting a long interval into pieces of a fixed length $L$ and a remainder gives a limsup at most $p_S(L)/L$ for every $L$. Lean uses the infimum definition directly.

**Theorem 1.** If $D(A)$ is syndetic, every colouring satisfies $d^*(C_0)+d^*(C_1)\le1$. Otherwise one colouring with colour-1 class of natural density zero makes both $C_i$ contain intervals of every finite length. Thus testing only such sparse colourings is sufficient.

**Theorem 2.** A proposed integer radius $R\ge0$ covers the line from $D(A)$ if and only if every colouring and all length-$L$ windows $I,J$ in the nonnegative integers satisfy

$$
|C_0\cap I|+|C_1\cap J|\le L+R.
$$

Theorem 2 needs unrestricted colourings. For $A=2\mathbb N$, a blue class of density zero contains no translate of $A$ up to finitely many exceptions. The restricted finite inequality would allow radius 0 even though the true radius is 1.

## 2. Aligning two windows

If $s\in C_0$ and $t\in C_1$, then $t-s\notin D(A)$. Otherwise arbitrarily large $a,b\in A$ satisfy $a+s=b+t$ and the same point must have both colours.

Let the windows start at $u,v$. Choose $d\in D(A)$ with $|d-(v-u)|\le R$. Then $(C_0\cap I)+d$ misses $C_1\cap J$ by the preceding observation. Both lie in an interval of length at most $L+R$. This proves the inequality. Maximise the two counts independently and let $L$ grow to get the density bound.

Conversely, suppose $[z-R,z+R]$ misses $D(A)$. Take $L=R+1$ and $v-u=z$ with both starts nonnegative. For every $s\in I$ and $t\in J$, the intersection $(A+s)\cap(A+t)$ is finite. The two finite unions of translates therefore have finite intersection. Colour the first union red and the second blue, resolving the finite conflicts arbitrarily. Then $I\subseteq C_0$ and $J\subseteq C_1$, so the score is $2L>L+R$. This proves Theorem 2.

## 3. One sparse colouring for all lengths

Suppose $D(A)$ has arbitrarily long gaps. Choose windows $W_i=[g_i,g_i+i]$ with increasing starting points such that all differences between distinct windows avoid $D(A)$. Start with $g_0=0$. If $B$ is the last endpoint used, choose $x>B$ such that $[x-B,x+i+1]$ misses $D(A)$, then put $g_{i+1}=x$. For existence take an empty interval of radius $2B+i+2$, reflect its centre to $z\ge0$ by symmetry and take $x=z+B+1$.

The set $A$ has natural density zero. For any $k\ge1$, the translates by the first $2k$ starting points have pairwise finite intersections. After deleting a fixed initial segment of $A$ they are disjoint. Translating the remaining points below $X$ yields $2k|A\cap[0,X)|\le X+O_k(1)$.

Take $q(x)$ to be the largest $n\le x$ satisfying $n(n+1)|A\cap[0,Y)|\le Y$ for every $Y\ge x$. Zero qualifies, and each fixed $n$ eventually qualifies. Thus $q$ is nondecreasing and tends to infinity. The set

$$
B_q=\{x:\exists t\le q(x),\ x\in A+t\}
$$

has density zero, since its count below $X$ is at most $(q(X)+1)|A\cap[0,X)|$.

Prescribe alternating constant colours on the windows. At $x$ consider all prescribed shifts $t\le q(x)$ with $x\in A+t$. Use the colour of the smallest eligible shift, defaulting to red when none qualifies. The blue set lies in $B_q$. Each fixed prescribed shift $t$ eventually qualifies on $A+t$, and there are only finitely many smaller shifts. Each smaller conflicting shift meets $A+t$ only finitely often. Thus $t$ belongs to the intended $C_i$. This proves Theorem 1, including finite inputs where both conditions on shifts hold vacuously.

The same argument places any sequence of finite words of prescribed lengths, provided differently coloured positions within each word have differences outside $D(A)$. All nondefault positions together have density zero. This is *universal_words*.

**No countable list suffices.** For a given sequence of tests $c_j$, choose for each $j$ a colour $b_j$ occurring at unbounded positions. Visit each pair $(j,t)$ infinitely often. At visit $n$ choose a new $a$ more than $n$ beyond the preceding point with $c_j(a+t)=b_j$. Gaps tend to infinity, so $D(A)=\{0\}$. Yet for each $j$ the opposite colour has no eventually solid shift. Even the finite inequality with $R=0$ holds for every test on the list.

## 4. A test on successive gaps, with a sharp threshold

Let $a_i$ be the increasing enumeration of $A$, with $g_i=a_{i+1}-a_i$. Suppose either $g_{i+1}\le g_i+C$ for every $i$, or $g_i\le g_{i+1}+C$ for every $i$.

**Theorem 3.** Under either condition, $D(A)$ is syndetic exactly when $\liminf g_i<\infty$.

A positive recurrent difference $d$ gives arbitrarily late starting points with a following gap at most $d$. Conversely, if all gaps are at most $B$, start arbitrarily far out and add consecutive gaps to first reach $t$. The overshoot is at most $B$. One difference in this finite window must recur. If the gaps are unbounded but return infinitely often below $K$, they cross every threshold $t>K$ arbitrarily late in either direction. At an upward crossing under the first hypothesis the first gap at or above $t$ is at most $t+C$. Under the second hypothesis use the last gap before a downward crossing. Again a fixed difference recurs. Symmetry gives the conclusion on the integer line.

**A sparse example.** Concatenate the blocks $1,\ldots,2^j$ for $j=0,1,\ldots$ as successive gaps. Every positive gap recurs. Put $r_i=g_i-1$. For $i\ge4m$, either $r_i\ge m$ or no reset occurs in the next $m$ steps, since at a reset index $l$ one has $l\le2r_l$. Hence $r_i+r_{i+m}\ge m$. Summing over $m$ successive indices starting at $i+4m$ gives $a_{i+6m}-a_i\ge m^2$. Every interval of length $m^2$ contains at most $6m$ points.

**Sharpness.** Let $H$ be nondecreasing and unbounded with $H(1)\ge1$. Build strictly increasing gaps $b$ starting at 1. At stage $K=1,2,\ldots$ repeatedly append the next strictly larger multiple of $K$. Start that stage only when $H$ at the last term is at least $K$. Every upward jump is therefore legal.

Write $B_j=\sum_{i<j}b_i$. Let $s$ be the first newly appended index in stage $K$. Continue until some $j\ge s$ has $b_j>B_s+3K$. For the first multiple $d$ of $K$ above $B_j$, all integers $d+1,\ldots,d+K-1$ lie strictly between $B_j$ and $B_{j+1}-B_s$. Continue the stage until the last gap exceeds $B_{j+1}$ and the next stage is allowed.

No difference $B_v-B_u$ hits this window. For $v\le j$ it is too small. For $u<s$ and $v>j$ it is too large. Within the stage it is divisible by $K$. When $v$ reaches past the last stage gap, even the final summand is too large. The windows are permanent and have unbounded length.

Now concatenate prefixes of $b$ of lengths $1,2,4,\ldots$ as $g$. Every block starts with 1. A difference crossing a block boundary includes a terminal gap tending to infinity as the boundary advances. Thus each recurring positive difference must be a difference of prefix sums of $b$. The holes survive. Reverse each block for the downward version. This proves *jump_threshold*.

## 5. Perturbations

If the terms of an increasing sequence each move by at most $K$ eventually, a recurrent difference has a recurrent replacement at distance at most $2K$, by the finite pigeonhole principle. Hence a radius $R$ increases to at most $R+2K$. This estimate also follows from the finite-translate rule for combinatorial derivations. The file gives exact equality examples for all $K,R$.

Use pairs whose internal distances run infinitely often through $1,\dots,2K+1$ and all integers at least $2K+1+2R$. Leave distance $6K+2R+1$ between pairs. Collapse every short pair to distance 1 and stretch each long pair by $2K$, moving each point by at most $K$. All positive distances afterwards are 1 or at least $2(R+2K)+1$, so the integer $R+2K+1$ needs radius at least $R+2K$. Before moving, radius $R$ suffices by the list of internal distances. The upper estimate forces equality in both places.

For any unbounded allowance $h(i)$ choose increasing nonadjacent indices $k_n$ with $h(k_n)\ge n$. Set the gap at $i$ to $1+\min\{n:i\le k_n\}$. These gaps tend to infinity. Visit each positive target distance $s$ at infinitely many stages $n\ge s$, permitting idle stages. At $k_n$ move that point to the right by $n+1-s$ if $s$ belongs to a prescribed set $S$. Its outgoing gap becomes $s$. Every other unshortened gap tends to infinity along late indices. A sum of two or more consecutive gaps includes an unshortened one. The recurrent positive differences are precisely $S$, and the initial sequence depends on $h$ alone.

See [prior work and scope](STATUS.md) for earlier results on inverse constructions.
