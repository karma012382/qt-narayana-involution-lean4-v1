# Exchange involutions for the q,t-Narayana polynomials

Kangsu Kim (KΛRMA Research)  
ORCID 0009-0003-3133-8151  
KARMA082@proton.me

## Abstract

For the q,t-Narayana polynomials we give involutions that exchange area and bounce inside each fixed rectangle. At widths four and five the construction is direct: noncrossing partitions become multisets of noncrossing chords of a pentagon and of a hexagon, and a reflection of the polygon exchanges the two statistics. These are the next two cases of Open Problem 4.1 of Cainelli et al. [1], who settled width three. For every width k one finite table, depending only on k, gives an exchanging involution at all heights; the table pairs terms of equal rank, and its existence for general k is deduced from the known q,t-symmetry [4,5]. We also determine the reduced denominator of the generating series in the excess length. Lean proves the exchange at widths four through seven without assumptions and reduces general exchange to a finite balance identity. A direct construction for every width, as asked in qtBench Problem 4 [2], remains open.

## From partitions to heights
Write $k\ge1$, $n=k+m$, $r=k-1$ and $H=m+1$. We call $m$ the excess length. We take noncrossing partitions of $[n]$ into $H$ blocks, with consecutive elements of each block joined by arcs. We keep the rectangle fixed throughout. Dukes and Le Borgne [3] introduced the polynomial, gave exchanging involutions at width two [3, Theorems 5.4 and 5.5] and listed rational generating functions for widths up to six [3, Section 5.1 and Appendix A.2]. Aval et al. [4, Theorem 6.2] proved the q,t-symmetry. Cainelli et al. [1] proved that (skip, mingarc) generates these polynomials for every k and gave an exchanging bijection at width three. Our goal is a pointwise exchange of the two statistics in [1, Appendix A.4].

We call nonmaxima starts and nonminima ends. List the nonmaxima $x_i$ and nonminima $p_i$ of the blocks separately in increasing order. Put $X_i=x_i-i$, $P_i=p_i-i$. Both lists of shifted coordinates are weakly increasing, with $0\le X_i<P_i\le H$. Indeed the first $i$ ends have distinct earlier starts. Conversely read the vertices in order, closing the most recent open block at an end and otherwise starting a new block, then opening the current block if this vertex is a start. The strict inequalities ensure availability. Choosing any earlier block would force a crossing, and the stack rule prevents crossings.

Set $K_j=\#\{i:X_i<P_j\}$. Starting at $j=1$, record $j$ in $J$ and replace it by $K_j+1$ while $j\le r$. Since $X_i\le X_j<P_j$ for $i\le j$, we have $K_j\ge j$, so the index strictly increases. An end $p_j$ is selected if $j\in J$. Define

```math
\alpha=\sum_i(P_i-X_i-1),\qquad
\beta=\sum_{j\in J}(H-P_j+r-K_j).
```

Here skip counts the vertices skipped inside the arcs. For mingarc [1, Appendix A.4], let $u_1<\cdots<u_H$ and $c_1<\cdots<c_H$ be the block minima and maxima, put $u_{H+1}=n+1$, and repeat $c_s$ exactly $u_{s+1}-u_s-1$ times to get $y_1\le\cdots\le y_r$. Scan the candidate arcs $[x_i,y_i]$ from left to right, keep the first, and then always the earliest one whose $x_i$ is larger than the last kept endpoint. Then mingarc is the sum of $n-y_i$ over the kept arcs.

Before $p_j$ there are $P_j$ block minima. The corresponding candidate endpoint in the mingarc rule is the $P_j$-th block maximum. It equals $P_j+K_j$, since exactly the first $K_j$ nonmaxima lie strictly below this number and the others lie strictly above it. The next available start has index $K_j+1$. Thus the second sum adds $n$ minus the selected endpoints, precisely mingarc.

Our rectangle has width $k$ and height $H$. Use column bottoms $(0,X_1,\ldots,X_r)$ and tops $(P_1,\ldots,P_r,H)$. The strict inequalities are exactly adjacent overlap, so these columns give a parallelogram polyomino and conversely. Area is $H+\sum(P_i-X_i)=n+\alpha$. We use the bounce of [4]: the first east step has label 0 and the other $n$ steps have label at least 1. After the initial east step, the bounce path reaches height $P_j$ and moves horizontally to column $K_j+1$ for each selected $j$. At that turn the remaining $H-P_j$ north and $r-K_j$ east steps each receive one further unit of weight above the initial unit per step. Hence bounce is $n+\beta$.

## A cone for each word
Let $G_k=\sum_{m\ge0}z^m\sum q^\alpha t^\beta$, summing over the partitions just defined. Merge the shifted lists, reading $P$ before $X$ on ties. The resulting word $w$ is Dyck, with $X$ the up step. Include endpoints $0,H$ and take successive differences, subtracting one at each $XP$ transition. The resulting $2r+1$ gaps $g_0,\ldots,g_{2r}$ are arbitrary nonnegative integers. Indeed restoring the strict jumps gives the tie rule, and the Dyck property gives $X_i<P_i$. At $r=0$ use just the gap $H-1$.

Let $b_w=(d_w,a_w,c_w)$ be $(m,\alpha,\beta)$ with zero gaps. Then $d_w$ is the number of peaks minus one for nonempty words, and $b_\varnothing=0$. After $s$ letters let $h_s$ be the height and $\ell_s$ the number of selected ends read. Selection depends only on the word. Increasing gap $s$ by one increases all later levels and $H$ by one, adding $(1,h_s,\ell_s)$ to the triple. With $F_{ij}=1-zq^it^j$ we obtain

```math
G_k=\sum_w z^{d_w}q^{a_w}t^{c_w}\prod_{s=0}^{2r} F_{h_s,\ell_s}^{-1}.\tag{1}
```

The row of $w$ is its summand in (1). The direction of gap $s$ is $(h_s,\ell_s)$.

## Widths four and five: reflecting a polygon

Open Problem 4.1 of [1] asks for an exchanging bijection that proves $N_{n,k}(q,t)=N_{n,k}(t,q)$. Here $N_{n,k}(q,t)$ is the sum of $q^{\mathrm{skip}}t^{\mathrm{mingarc}}$ over the noncrossing partitions of $[n]$ into $n-k+1$ blocks, so $G_k$ is the sum of $z^m N_{k+m,k}$. For $k\le2$ this is trivial, and [1] solves $k=3$ by a bijection that exchanges skip with another statistic of [1], called leap. This section treats $k=4$ and $k=5$. The bijections act on the noncrossing partitions of $[n]$ into $n-k+1$ blocks and exchange skip and mingarc. They do not use the $q,t$-symmetry. Since (skip, mingarc) generates $N_{n,k}(q,t)$ by [1, Appendix A.4], they also prove it at these two widths. They are independent of the finite table of the later sections and may differ from it pointwise.

**Chords.** Take a convex $(k+1)$-gon with vertices $0,1,\dots,k$ in cyclic order. A chord $ij$ joins two vertices. Sides count as chords, so the pentagon has 10 chords and the hexagon has 15. Two chords cross if they meet inside the polygon, that is, if their endpoints alternate. Give every chord a weight in $\mathbb N^2$.

| Pentagon chord | 23 | 01 | 04 | 12 | 34 | 14 | 02 | 03 | 24 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|
| Weight | (0,0) | (1,0) | (0,1) | (2,0) | (0,2) | (1,1) | (2,1) | (1,2) | (3,0) | (0,3) |

| Hexagon chord | 05 | 01 | 45 | 23 | 12 | 34 | 02 | 35 | 04 | 15 | 14 | 13 | 24 | 03 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Weight | (0,0) | (1,0) | (0,1) | (1,1) | (2,0) | (0,2) | (2,1) | (1,2) | (3,0) | (0,3) | (2,2) | (3,1) | (1,3) | (4,0) | (0,4) |

Reflect the pentagon in the axis through vertex 0 and the midpoint of side 23, that is $i\mapsto -i\bmod 5$. Reflect the hexagon in the axis through the midpoints of sides 05 and 23, that is $i\mapsto 5-i$. The tables show that in both cases the reflection interchanges the two coordinates of every weight. It also preserves crossings.

**Theorem.** Let $k\in\{4,5\}$ and $n\ge k$. There is an explicit bijection $\Psi$ from the noncrossing partitions of $[n]$ into $n-k+1$ blocks to the multisets of $n-k$ pairwise noncrossing chords of the $(k+1)$-gon, such that (skip, mingarc) of a partition is the sum of the weights of its chords. Hence $\Psi^{-1}\circ(\text{reflection})\circ\Psi$ is an involution that exchanges skip and mingarc.

The second sentence follows from the first, since the reflection is an involution on the multisets, keeps their size, and exchanges the coordinates of the sum. It remains to describe $\Psi$.

**Reading a partition.** Use the word $w$ and the $2k-1$ gaps $g_0,g_1,\dots$ of the section on cones. There are 5 words for $k=4$ and 14 for $k=5$. As in formula (1), $(m,\text{skip},\text{mingarc})$ is the sum of $b_w$ and of $g_s(1,h_s,\ell_s)$ over the gaps, and $m=n-k$. The tables below turn each word and its gaps into numbers $n_{ij}\ge0$ of chords $ij$. In each row the number of chords is $m$ and the weights add up to (skip, mingarc). For each value of the remainder $\rho$, which is defined with $\mu$ before each table, both sides are affine in $\mu$ and the other gaps, and can be compared term by term. For XXPXPP, for instance, $b_w=(1,1,2)$, the gaps $g_2,\dots,g_6$ have directions $(2,0),(1,1),(2,1),(1,1),(0,2)$, and the chords have the first coordinate $2g_2+2(\mu+g_4+\rho)+g_5+(1-\rho)=1+2g_2+g_3+2g_4+g_5$, which is skip. Some chords may still cross. They are then replaced by other chords of the same number and the same total weight. Numbers that a table does not list are zero, and in all procedures the numbers are updated after each step. Width four follows here, and width five is in Appendix A.

### Width four

For all words $n_{23}=g_0$ and $n_{01}=g_1$. Put $\mu=\lfloor g_3/2\rfloor$ and $\rho=g_3-2\mu$. 

| Word | Chords |
|---|---|
| XXXPPP | $n_{12}=g_2,\ n_{24}=g_3,\ n_{02}=g_4,\ n_{14}=g_5,\ n_{04}=g_6$ |
| XXPXPP | $n_{12}=g_2,\ n_{04}=\mu,\ n_{02}=\mu+g_4+\rho,\ n_{14}=g_5,\ n_{03}=1-\rho,\ n_{34}=g_6+\rho$ |
| XXPPXP | $n_{12}=g_2,\ n_{02}=\mu,\ n_{04}=\mu+g_4+\rho,\ n_{14}=g_5,\ n_{03}=\rho,\ n_{34}=g_6+1-\rho$ |
| XPXXPP, $g_4=0$ | $n_{04}=g_2,\ n_{14}=g_3,\ n_{03}=g_5,\ n_{34}=g_6,\ n_{13}=1$ |
| XPXXPP, $g_4>0$ | $n_{04}=g_2,\ n_{14}=g_3,\ n_{02}=g_4-1,\ n_{03}=g_5+2,\ n_{34}=g_6$ |
| XPXPXP | $n_{04}=g_2,\ n_{14}=g_3,\ n_{34}=g_4,\ n_{03}=g_5,\ n_{13}=g_6+2$ |

Then remove crossings in two steps.

1. Replace $\min(n_{02},n_{14})$ pairs $\{02,14\}$ by as many pairs $\{12,03\}$ if $n_{03}>0$, and by pairs $\{24,34\}$ if $n_{03}=0$.
2. Replace $\min(n_{03},n_{14})$ pairs $\{03,14\}$ by as many pairs $\{12,13\}$.

Each replacement keeps the total weight: $(2,1)+(1,1)=(2,0)+(1,2)=(3,0)+(0,2)$ and $(1,2)+(1,1)=(2,0)+(0,3)$.

To go back, start from a noncrossing multiset.

1. Replace $\min(n_{12},n_{13})$ pairs $\{12,13\}$ by $\{03,14\}$, and then $\min(n_{24},n_{34})$ pairs $\{24,34\}$ by $\{02,14\}$.
2. If $n_{03}>0$, replace $\min(n_{12},n_{03}-1)$ pairs $\{12,03\}$ by $\{02,14\}$.
3. Read the row. If $n_{13}\ge2$ it is XPXPXP. If $n_{13}=1$ or $n_{03}\ge2$ it is XPXXPP. If $n_{13}=n_{03}=n_{34}=0$ it is XXXPPP. Otherwise it is XXPXPP when $n_{04}<n_{02}$, or when $n_{04}=n_{02}$ and $n_{03}=1$, and XXPPXP in the remaining cases. The gaps follow from the row.

That the result of the first procedure has no crossings, and that the two procedures are inverse to each other, is a finite case check on the rows. It is proved for all $n$ in Lean (`WidthFour.result`, `WidthFour.geometric`).

**Example, $n=5$.** There is one chord, so the ten partitions of $\{1,\dots,5\}$ into two noncrossing blocks correspond to the ten chords of the pentagon.

| Partition | skip, mingarc | Chord | Reflected chord | Image |
|---|---|---|---|---|
| (1)(2,3,4,5) | 0, 0 | 23 | 23 | itself |
| (1,2,3,5)(4) | 1, 1 | 14 | 14 | itself |
| (1,3,4,5)(2) | 1, 0 | 01 | 04 | (1,2,3,4)(5) |
| (1,4,5)(2,3) | 2, 0 | 12 | 34 | (1,2,3)(4,5) |
| (1,2,5)(3,4) | 2, 1 | 02 | 03 | (1,2,4,5)(3) |
| (1,5)(2,3,4) | 3, 0 | 24 | 13 | (1,2)(3,4,5) |

Rows three to six can also be read from right to left.

**Example, $n=6$.** Take (1,2,6)(3,4)(5). The nonmaxima are 1, 2, 3 and the nonminima are 2, 4, 6, so $X=(0,0,0)$, $P=(1,2,3)$ and $H=3$. The word is XXXPPP with $g_4=g_5=1$ and all other gaps zero. The table gives the chords 02 and 14 with weights $(2,1)+(1,1)=(3,2)$. Indeed skip is 3, since the first block jumps over 3, 4 and 5, and mingarc is 2. The chords cross and $n_{03}=0$, so step 1 replaces them by 24 and 34, with weights $(3,0)+(0,2)=(3,2)$. The reflection gives 13 and 12, with weights $(0,3)+(2,0)=(2,3)$. Going back, step 1 turns 12 and 13 into 03 and 14. Now $n_{03}=1$, $n_{04}=n_{02}=0$ and $n_{34}=0$, so the row is XXPXPP with $g_5=1$ and all other gaps zero. The partition is (1,2,4,6)(3)(5), with skip 2 and mingarc 3.

### Lean and the numerical check

| Statement | Lean theorem |
|---|---|
| Width four: $\Psi$ and its inverse, the involution, both statistics, all $n\ge4$ | `WidthFour.result` |
| Width four: the image has $n-4$ pairwise noncrossing chords and the right weight sums | `WidthFour.chordImage`, `WidthFour.geometric` |
| Width four: the image of the involution is the reflected multiset | `WidthFour.reflectedImage`, `WidthFour.vertexAction` |
| Width five: $\Psi$ and its inverse, the involution, both statistics, on polyominoes and on partitions, all $n\ge5$ | `WidthFive.result` |
| Width five: chords, crossings and the reflection | `WidthFive.allChords`, `WidthFive.geometric`, `WidthFive.vertexAction`, `WidthFive.countAction` |
| Width five: the weight sums on partitions | `WidthFive.arcWeight` |

None of these theorems depends on an axiom, including Lean's three standard ones. The rules above and in Appendix A were also programmed separately from this text. For width four with $n\le11$ and width five with $n\le11$, all 30,899 partitions have distinct images with the right number of chords, no crossings and the right weight sums. For the 9,569 partitions with $n-k\le5$ the images agree chord by chord with the values computed by Lean. The printed inverses were tested for $n\le11$ at width four and for $n\le12$ at width five.

## The algebraic input
Use zero-based column and row indices in a diagram $\mu$ of size $k$. Let $B_\mu$ be the alphabet of its cell weights $q^it^j$, also denoting their sum, $T_\mu$ their product, and $\Pi_\mu$ the product of one minus each weight except the origin. Write $M=(1-q)(1-t)$ and $w_\mu=\prod(q^a-t^{l+1})(t^l-q^{a+1})$ over cells with arm $a$ and leg $l$.

By [4, Theorems 6.1 and 6.2] at $(k,H)$, after division by $(qt)^n$, and then [5, Theorem 5.1, (75)] at $(m,r,0)$, the Hall inner products are

```math
[z^m]G_k=\langle\nabla e_{m+r},h_mh_r\rangle
=\langle\Delta_{h_m}e_k,e_k\rangle.
```

Here $\nabla$, $\Delta_f$ and $\Delta'_f$ are diagonal on the modified Macdonald basis, with eigenvalues $T_\mu$, $f[B_\mu]$ and $f[B_\mu-1]$ [5, (21), (22)]. In [5, Theorem 5.1] with last parameter 0 the hook is $e_{r+1}$, and $\Delta'_{e_{m+r-1}}=\nabla$ in positive degree $m+r$, because $e_{m+r-1}[B_\mu-1]=T_\mu$. Width one follows directly from the empty word. See also [6, Section 3.2]. In the modified Macdonald basis the expansion coefficient of $e_k$ is $MB_\mu\Pi_\mu/w_\mu$, the pairing with $e_k$ is $T_\mu$ and the eigenvalue is $h_m[B_\mu]$. The expansion of $e_k$, the pairing and the eigenvalue are [5, (44) with $j=1$, (46) with $r=n$, and (22)]; see also [7]. Summing complete functions in $m$ gives

```math
G_k=\sum_{\mu\vdash k}\frac{T_\mu M B_\mu\Pi_\mu}{w_\mu\prod_{(i,j)\in\mu} F_{ij}}.\tag{2}
```

Transposition proves symmetry. The union of diagrams is $C_k=\{(i,j)\in\mathbb N^2:(i+1)(j+1)\le k\}$, by filling the required rectangle and extending its first row. Thus $D_k=\prod_{C_k}F_{ij}$ clears denominators. By (2), $D_kG_k$ is a polynomial in $z$ over $\mathbb Q(q,t)$, and by (1) its coefficients lie in $\mathbb Z[q,t]$. Hence $D_kG_k$ lies in $\mathbb Z[q,t,z]$.

## Every factor survives
Work over $\mathbb Q(q,t)$. For $(i,j)\in C_k$ put $A_{ij}=(F_{ij}G_k)|_{z=q^{-i}t^{-j}}$. Only diagrams containing that cell contribute. Assume $i\ge j$ by symmetry. In a contributing diagram of row lengths $l_b$, the least power of $t$ is $\sum_b\max(b,j)l_b\ge jk$. Indeed $MB_\mu\Pi_\mu$ and $w_\mu$ are units at $t=0$ over $\mathbb Q(q)$, and each inverse factor in a row $b<j$ adds $j-b$. Equality requires exactly $j+1$ rows.

Write $k=(j+1)L+s$, $0\le s\le j$, $h=l_j$, $\delta_b=l_b-l_{b+1}$ with $l_{j+1}=0$. Then $i<h\le L$. In the coefficient of $t^{jk}$, the numerator apart from the monomial contributes $\prod_{a=1}^{l_0}(1-q^a)$. The leg-zero cells of each row contribute $\prod_{a=1}^{\delta_b}(1-q^a)$ in the denominator, and the other second hook factors tend to $-1$ as $q\to1$. The resulting ratio tends to $(-1)^{k-l_0}l_0!/\prod_b\delta_b!$. The inverse factors in rows $b<j$ contribute sign $(-1)^{k-h}$. The last row after multiplication by $(1-q)^{h-1}$ gives $(-1)^i/(i!(h-1-i)!)$ by taking each limit separately.

Multiplying instead by $(1-q)^{L-1}$ leaves only $h=L$. For $D=\sum_{b<j}\delta_b$, we have $\sum_{b<j}(b+1)\delta_b=s$ and $l_0=L+D$. Summing $(-1)^D(L+D)!/(L!\prod_{b<j}\delta_b!)$ gives $[x^s](1+x+\cdots+x^j)^{-L-1}$ by the multinomial expansion. As $s<j+1$ this is $[x^s](1-x)^{L+1}$. Hence

```math
\lim_{q\to1}(1-q)^{L-1}[t^{jk}]A_{ij}
=\frac{(-1)^{i+s}}{i!(L-1-i)!}\binom{L+1}{s}\ne0.\tag{3}
```

Here $s\le j\le i<L$. The $F_{ij}$ are pairwise non-associate irreducible elements of $\mathbb Z[q,t,z]$. At $z=q^{-i}t^{-j}$ the numerator $D_kG_k$ equals $A_{ij}$ times the nonzero values of the other factors, and $A_{ij}$ is nonzero by (3) for $i\ge j$ and by symmetry for $i<j$. Hence no factor cancels. For $k\ge2$ the unique highest numerator degree in (1) comes from $(XP)^r$, where $a_w=0$, $c_w=r(r-1)$ and the sums of $h_s,\ell_s$ are $r,r^2$. Thus $G_k$ begins at infinity with $-(qt)^{-r}z^{-k-1}$. For $c=|C_k|$ and $u=\sum_{C_k}i$, the numerator has degree $c-k-1$ and leading coefficient $(-1)^{c+1}(qt)^{u-r}$. At width one the numerator is one.

## A finite matching independent of height
For each direction and its transpose take the larger of their maximum multiplicities in a row of (1). Give both that many slots, ordered lexicographically by direction and copy index. Let $\rho$ transpose directions preserving copy index and write $e_u=(1,i,j)$ for a slot. Assign each gap to the first unused slot of its direction in row order. Call the remaining slots $B_w$.

For clarity the slot count at $(i,j)$ with $i+j\le r$ is one on the axes and $1+\min(\max(i,j),r-i-j)$ elsewhere. To see this, before the first selection the height only rises. At selection $j>0$ let $K$ and $K'$ count the starts seen then and at the preceding selection, using zero initially. The new height is $A=K-K'-1$. Before the next selection there are at most $A$ descents and $B=r-K$ ascents. The $j$-th selected end has index $K'+1\ge j$, so $A+B=r-K'-1\le r-j$. In particular every direction that occurs satisfies $i+j\le r$. After reaching $i$ there are at most $i$ descents and $r-j-i$ ascents left. Each revisit requires one of each. The bound $1+\min(i,r-i-j)$ is attained by the word that starts with $(XP)^{j-1}X^{i+1}P$, repeats $PX$ exactly $\min(i,r-i-j)$ times, then appends the remaining starts and ends in order. Taking the larger count under transposition gives the stated formula.

Expand (1) after multiplying by the product of one factor per slot. Its terms $U=(w,S)$, $S\subseteq B_w$, have parity $p=|S|\bmod2$, exponent $f=b_w+\sum_{u\in S}e_u$ and label $\sigma^p f$, where $\sigma$ interchanges the last two coordinates. If $C_+,C_-$ count even and odd terms by exponent, we obtain

```math
C_+(\lambda)+C_-(\sigma\lambda)=C_+(\sigma\lambda)+C_-(\lambda).\tag{4}
```

The slot product is invariant under $q\leftrightarrow t$ because $\rho$ permutes the slots, and $G_k$ is symmetric. Comparing the coefficients at $\lambda$ and $\sigma\lambda$ gives (4). This is equality of the two label counts. Order terms within each label by the tuple of positions of $X$, then by increasing binary subset mask with earlier slots in lower bits. Pair equal ranks at transposed labels, fixing diagonal labels. This gives an involution on a finite set determined by $k$ alone. The pairing preserves the first coordinate, so at excess length $m$ only terms with first coordinate at most $m$ are needed. At width seven the whole table has 141,733,920,768 terms.

## Returning to a partition
A state consists of a term and a nonnegative vector $v$ on all slots. Its weight is $f+\sum v_u e_u$. Apply the term pairing, permuting $v$ by $\rho$ exactly when the two parities agree. Call this operation $\mu$. It squares to the identity. The new exponent is $\sigma^{1+p+p'}f$, so the whole weight is transposed exactly in the equal-parity case, allowing equality on the diagonal.

For the toggle $\tau$, find the first extra slot $u\in B_w$ belonging to $S$ or having $v_u>0$. If in $S$, remove it and increment $v_u$. Otherwise insert it and decrement $v_u$. This preserves weight and the chosen slot, so it is involutive. It acts trivially when no slot qualifies. Its fixed set $E$ is precisely the original gap data with empty subset and zero extra entries.

This is the involution principle of Garsia and Milne [8], applied to $\mu$ and $\tau$; see also [9]. Iterate $\Phi=\tau\mu$ to the first positive return to $E$. At fixed $m$ each vector entry is at most $m$, so this permutation returns in finite time. For $y=\Phi^N x$ the first return from $x$, the relation $\Phi^{-1}=\tau\Phi\tau$ gives $\Phi^i y=\tau\Phi^{N-i}x$ for $0\le i\le N$. The toggle $\tau$ fixes $E$ pointwise and preserves its complement, so $\Phi^i y$ is outside $E$ for $0<i<N$. Thus the reverse first return takes the same time. The last toggle is trivial because its output lies in $E$, and each of the other $N-1$ toggles changes the parity. If $a$ pairings preserve parity, there are $(N-a)+(N-1)$ parity changes. Both endpoints are even, hence $a$ is odd. Reading out the gaps and inverting the stack encoding therefore exchanges the two statistics.

## Formal scope and reproduction
The Lean proof at width six uses column coordinates, and the one at width seven certifies (4) on 132 words and 43 slots. The Lean exchange theorems at widths four, five, six and seven are unconditional for every admissible length. The general Lean result assumes (4) and also proves its equivalence to coefficient symmetry. Lean proves the integer nonvanishing identity underlying (3). The passage to residues and the Macdonald argument are proved above on paper. A purely combinatorial derivation of the general balance identity remains open here. Table 2 of [2] records a proposal by OpenAI for Problem 4, without code and still under assessment by the authors of [2]. No public copy was available on 27 December 2026.

As an example of the first return map $\Phi$, at width seven the partition $(1,10,11)|(2,6,7,8,9)|(3)|(4)|(5)$ returns after seven iterations as $(1,2,3,4)|(5,6,7)|(8)|(9)|(10,11)$, changing $(11,0)$ to $(0,11)$.

The integer checker `verify.py` independently enumerates 26,754 partitions for $1\le k\le7$, $0\le m\le4$, checks the two coordinate conversions and tests both composition and statistics. For example at width seven the five sizes contribute 1, 28, 336, 2520 and 13860 inputs. These tests exercise the uniform rule. Run `python -I -B -X utf8 verify.py` from the unpacked directory. Append `--force-fail` to test error detection (exit status 1).

## AI use

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References

[1] E. Cainelli, L. Luccioli, A. Iraci, M. D'Adderio and G. Paolini. Mapping Uncharted Symmetries: Machine Discovery in Combinatorics. [arXiv:2605.19063](https://arxiv.org/abs/2605.19063), Section 4 and Appendix A.4.

[2] E. Cainelli, L. Luccioli, A. Iraci and G. Paolini. AI Discovery in Combinatorics: From Problems to Solutions and Back to Bigger Problems. [arXiv:2610.16555](https://arxiv.org/abs/2610.16555), Appendix B, Table 2. See qtBench Problem 4.

[3] M. Dukes and Y. Le Borgne. Parallelogram polyominoes, the sandpile model on a complete bipartite graph, and a q,t-Narayana polynomial. [arXiv:1208.0024](https://arxiv.org/abs/1208.0024).

[4] J.-C. Aval, M. D'Adderio, M. Dukes, A. Hicks and Y. Le Borgne. Statistics on parallelogram polyominoes and a q,t-analogue of the Narayana numbers. [arXiv:1301.4803](https://arxiv.org/abs/1301.4803).

[5] M. D'Adderio and A. Iraci. Parallelogram polyominoes, partially labelled Dyck paths, and the Delta conjecture. [arXiv:1712.08787](https://arxiv.org/abs/1712.08787).

[6] M. D'Adderio, A. Iraci and A. Vanden Wyngaerd. Decorated Dyck paths, polyominoes, and the Delta conjecture. [arXiv:2011.09568](https://arxiv.org/abs/2011.09568).

[7] J. Haglund. The q,t-Catalan Numbers and the Space of Diagonal Harmonics. AMS, 2008, Chapters 2 and 4.

[8] A. M. Garsia and S. C. Milne. Method for constructing bijections for classical partition identities. Proc. Nat. Acad. Sci. USA 78 (1981), 2026-2028.

[9] N. A. Loehr. An outrageous bijective proof of the q,t-symmetry property of Macdonald polynomials. [arXiv:2612.15693](https://arxiv.org/abs/2612.15693).

## Appendix A. The hexagon

This appendix gives the map $\Psi$ for $k=5$ and its inverse, in the notation of the section on widths four and five.

For all words $n_{05}=g_0$ and $n_{01}=g_1$. Several words share one row. Their gaps enter through a pair $(T,N)$, and the ranges of $N$ for the words of a row fill an interval without overlap, so within a row the word can be recovered from $(T,N)$. In family B, for example, the three ranges are $[0,T]$, $[T+1,2T+1]$ and $[2T+2,3T+2]$. The same bounds show that all numbers in the table are nonnegative. Put $N=3\mu+\rho$ in families B and C and $N=2\mu+\rho$ in families D and F, with $\rho$ the remainder. Write $[\,\cdot\,]$ for 1 if the condition holds and 0 otherwise.

| Family | Words, with $T$ and $N$ | Chords |
|---|---|---|
| A | XXXXPPPP | $n_{12}=g_2,\ n_{04}=g_3,\ n_{03}=g_4,\ n_{13}=g_5,\ n_{02}=g_6,\ n_{23}=g_7,\ n_{45}=g_8$ |
| B | XXXPPPXP: $T=g_6+g_7,\ N=g_7$, $(z,y)=(g_4,g_5)$ <br> XXXPPXPP: $T=g_5+g_6,\ N=T+1+g_6$, $(z,y)=(g_4,g_7)$ <br> XXXPXPPP: $T=g_4+g_5,\ N=2T+2+g_5$, $(z,y)=(g_6,g_7)$ | $n_{12}=g_2,\ n_{04}=g_3,\ n_{02}=z,\ n_{23}=y,\ n_{13}=\mu,\ n_{45}=T-\mu,$ <br> $n_{34}=g_8+[\rho=0],\ n_{35}=[\rho=1],\ n_{14}=[\rho=2]$ |
| C | XXPPXXPP: $T=g_4+g_5,\ N=g_5$, $z=g_6$ <br> XXPXPXPP: $T=g_5+g_6+1,\ N=T+1+g_6$, $z=g_4$ <br> XXPXXPPP: $T=g_4+g_5,\ N=2T+1+g_5$, $z=g_6$ | $n_{12}=g_2,\ n_{23}=g_3,\ n_{34}=g_8,\ n_{02}=z,\ n_{13}=\mu,\ n_{45}=T-\mu-[\rho=2],$ <br> $n_{35}=g_7+2[\rho=2],\ n_{15}=[\rho=0],\ n_{24}=[\rho=1]$ |
| D | XXPPXPXP: $T=g_4+g_5,\ N=g_5$, $y=g_3$ <br> XXPXPPXP: $T=g_3+g_4,\ N=T+1+g_4$, $y=g_5$ | $n_{12}=g_2,\ n_{23}=y,\ n_{34}=g_6,\ n_{35}=g_7,\ n_{02}=\mu,\ n_{45}=T-\mu,$ <br> $n_{15}=g_8+2-\rho,\ n_{24}=\rho$ |
| E | XPXXXPPP | $n_{45}=g_2,\ n_{23}=g_3,\ n_{02}=g_4,\ n_{13}=g_5,\ n_{14}=g_6,\ n_{35}=g_7,\ n_{34}=g_8,\ n_{25}=1$ |
| F | XPXXPPXP: $T=g_6+g_7,\ N=g_7$, $c=g_5$ <br> XPXXPXPP: $T=g_5+g_6,\ N=T+1+g_6$, $c=g_7$ | $n_{45}=g_2,\ n_{23}=g_3,\ n_{02}=g_4,\ n_{35}=c,\ n_{14}=\mu,\ n_{34}=T-\mu,$ <br> $n_{15}=g_8+1-\rho,\ n_{24}=\rho,\ n_{25}=1$ |
| G | XPXPXXPP, with $g_7=2\mu+\rho$ <br> XPXPXPXP, with $g_7=2\mu+\rho$ | $n_{45}=g_2,\ n_{23}=g_3,\ n_{34}=g_4,\ n_{35}=g_5,\ n_{24}=\rho$, and <br> $n_{14}=g_6+\mu,\ n_{15}=g_8,\ n_{25}=2+\mu$ for the first word, <br> $n_{14}=\mu,\ n_{15}=g_6,\ n_{25}=g_8+3+\mu$ for the second |

The weights add up as before. In family B, for instance, the chords 13, 45 and the one chosen by $\rho$ have total weight $\mu(3,1)+(T-\mu)(0,1)+(\rho,2)=(N,T+2)$.

Then remove crossings.

**If $n_{14}=n_{15}=n_{24}=n_{25}=0$,** make three replacements, each as often as possible:
$\{34,13,02\}\to\{04,35,35\}$, then $\{13,02\}\to\{03,35\}$, then $\{04,35\}\to\{34,03\}$.

**Otherwise** make two steps.

1. *Only if $n_{15}+n_{24}+n_{25}>0$.* Here $n_{04}=n_{03}=0$. The chords 02, 35, 15 have weights with coordinate sum 3, and 13, 14, 24, 25 have weights with coordinate sum 4. Put

```math
h=n_{02}+n_{35}+n_{15},\quad r=n_{13}+n_{14}+n_{24}+n_{25},\quad S=2n_{02}+n_{35}+3n_{13}+2n_{14}+n_{24}.
```

   Let $i=n_{02}+n_{35}$ in each of these three cases: (i) $r=0$; (ii) $n_{25}\ge2$; (iii) $n_{25}=1$ and $n_{13}=0$ and, in addition, $n_{14}=0$ or $n_{24}>0$. Otherwise let $i=n_{02}$. Put $j=S-i$ and $e=\min(i,h-i,j)$. Add $e$ to $n_{12}$ and replace $(h,r,i,j)$ by $(h-2e,\,r+e,\,i-e,\,j-e)$. From now on $h,r,i,j$ denote the new values. Discard the old chords 02, 35, 15, 13, 14, 24, 25, and start again from $h$ chords 15 and $r$ chords 25. The first coordinate of the total weight of these $h+r$ chords must become $i+j$, which is the old $S$ minus $2e$. It is now 0, and one unit is added at a time, along $15\to35\to02$ and $25\to24\to14\to13$.

    - If $i=0$, $h>0$ and $r>0$, first move the $r$ chords along their path evenly, so that at any time they occupy at most two neighbouring places. If units remain, use them for $15\to35$.
    - Otherwise first move the $h$ chords along their path evenly. If units remain, use up to $r$ of them for $25\to24$. If $R$ units still remain, turn $\lfloor R/2\rfloor$ of the chords 24 into 13, and one more into 14 if $R$ is odd.

2. *Only if $n_{15}=n_{25}=0$.* Put $a=\min(n_{02},\,n_{14}+2n_{13})$ and $b=\min(n_{13},\,n_{24}+a)$. With these values, change $n_{02}$ by $-a$, $n_{04}$ by $+a$, $n_{13}$ by $-b$, $n_{14}$ by $2b-a$ and $n_{24}$ by $a-b$.

Every step keeps the number of chords and the total weight. For step 1 this holds because $e$ copies of $(2,0)$ and $e$ further chords with coordinate sum 4 replace $2e$ chords with coordinate sum 3, and the first coordinate is unchanged because $S=2e+(S-2e)$. The result has no crossings.

**To go back,** start from a noncrossing multiset.

(a) *If $n_{14}=n_{15}=n_{24}=n_{25}=0$.* If $n_{35}+2n_{34}\le n_{03}$, replace $n_{34}$ pairs $\{34,03\}$ by $\{04,35\}$, then $n_{35}$ pairs $\{03,35\}$ by $\{13,02\}$. The family is A. Otherwise replace $\min(n_{34},n_{03})$ pairs $\{34,03\}$ by $\{04,35\}$, then $n_{03}$ pairs $\{03,35\}$ by $\{13,02\}$, then $\min(n_{04},\lfloor n_{35}/2\rfloor)$ triples $\{04,35,35\}$ by $\{34,13,02\}$. The family is C with $\rho=2$ if now $n_{35}\ge2$, and B with $\rho=n_{35}$ if not.

(b) *If $n_{15}=n_{25}=0$ but $n_{14}+n_{24}>0$.* Put $a=2n_{24}+n_{14}-1$. If $a\le n_{04}$, move $a$ chords from 04 to 02 and replace all chords 13, 14, 24, say $r$ in number, by $r-1$ chords 13 and one chord 14. The family is B with $\rho=2$. If $a>n_{04}$, put instead $a=n_{04}$ and $b=\lfloor(n_{14}+a)/2\rfloor$, change $n_{02},n_{04},n_{13},n_{14},n_{24}$ by $a,-a,b,a-2b,b-a$, and continue with (c).

(c) *In all remaining cases* compute $h,r,S$ as in step 1. Let $i=0$ if $h,r>0$, $n_{02}=0$ and ($n_{35}=0$ or $n_{13}=r$). Otherwise let $i=\min(h,S)$. Let $j=S-i$. Put $f=r$ if $i\ge j$, $f=r-1$ if $i<j<h+r$, and $f=\lfloor(h+3r-j-1)/2\rfloor$ otherwise. Let $e=\min(f,n_{12})$, subtract $e$ from $n_{12}$, and replace $(h,r,i,j)$ by $(h+2e,\,r-e,\,i+e,\,j+e)$. Discard the chords 02, 35, 15, 13, 14, 24, 25 and put back those of the first line that applies.

If $f$ was at most the old $n_{12}$:

- $r=0$: $n_{02}=j,\ n_{35}=i-j,\ n_{15}=h-i$.
- $r=1$ and $j\le h$: $n_{24}=1,\ n_{02}=i,\ n_{35}=j-i-1,\ n_{15}=h-j+1$.
- Otherwise $s=h+3r-j$ is 1 or 2, and $n_{15}=2-s,\ n_{24}=s-1,\ n_{13}=r-n_{24},\ n_{02}=i,\ n_{35}=h-i-n_{15}$.

The family is D if $n_{15}+n_{24}\ge2$ and C if not. If $f$ was larger:

- $j\le2r-4$: $n_{35}=i,\ n_{15}=h-i,\ n_{24}=j\bmod2,\ n_{14}=\lfloor j/2\rfloor,\ n_{25}=r-n_{14}-n_{24}$. The family is G.
- $r=1$ and $j\le i$: $n_{25}=1,\ n_{02}=j,\ n_{35}=i-j,\ n_{15}=h-i$.
- $j-i\le2r-3$: $n_{25}=n_{24}=1,\ n_{14}=r-2,\ n_{02}=j-2r+3,\ n_{35}=i-n_{02},\ n_{15}=h-i$.
- $j<h+2r-2$: $n_{25}=1,\ n_{14}=r-1,\ n_{02}=i,\ n_{35}=j-i-2r+2,\ n_{15}=h-j+2r-2$.
- Otherwise: $n_{25}=1,\ n_{13}=j-h-2r+2,\ n_{14}=r-1-n_{13},\ n_{02}=i,\ n_{35}=h-i$.

In the last four lines the family is E if $n_{15}+n_{24}=0$ and F if not. The row then gives $\mu$, $\rho$, $T$ and $N$. The range that contains $N$ gives the word, and the gaps follow. In family G the word is XPXPXPXP if $n_{25}-n_{14}\ge3$ and XPXPXXPP if not.

That the result of the first procedure has no crossings, and that the two procedures are inverse to each other, is again a finite case check. It is proved for all $n$ in Lean (`WidthFive.result`, `WidthFive.geometric`), where the inverse is written as a different list of cases.

**Example without crossings, $n=7$.** Take (1,6,7)(2,3,5)(4). The nonmaxima are 1, 2, 3, 6 and the nonminima are 3, 5, 6, 7, so $X=(0,0,0,2)$, $P=(2,3,3,3)$ and $H=3$. The word is XXXPXPPP, $g_3=1$ and all other gaps are zero. In family B this gives $T=0$, $N=2$, $\mu=0$, $\rho=2$, hence the chords 04 and 14 with weights $(3,0)+(2,2)=(5,2)$. They do not cross. The reflection gives 15 and 14, with sum $(2,5)$, and this is the image of (1,2,4,5,7)(3)(6).

**Example with a crossing, $n=7$.** Take (1,2,3)(4,7)(5,6), with skip 2 and mingarc 4. The nonmaxima are 1, 2, 4, 5 and the nonminima are 2, 3, 6, 7, so $X=(0,0,1,1)$, $P=(1,1,3,3)$ and $H=3$. The word is XXPPXXPP with $g_6=1$ and all other gaps zero. In family C this gives $T=N=0$, hence the chords 02 and 15 with weights $(2,1)+(0,3)=(2,4)$, and they cross. In step 1 we have $h=2$, $r=0$, $S=2$ and $i=j=e=1$. This gives one chord 12 and the new values $h=0$, $r=1$, $i=j=0$, hence one chord 25. The weights are $(2,0)+(0,4)=(2,4)$. The reflection gives 34 and 03, with sum $(4,2)$, and this is the image of (1,6,7)(2,3,4)(5).
