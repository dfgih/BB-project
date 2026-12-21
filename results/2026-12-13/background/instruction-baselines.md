# Earlier instruction-limited and 5×5 machines

These proofs cover old-BBi18 through old-BBi21 and old-5x5 in [the column-family list](../families/columns/machines.txt). This appendix adapts the relevant parts of the December 11 instruction and five-symbol proofs by GPT-6.3 Astra. The four instruction-limited machines use Pavel Kropitz's eleven instructions. Each starts in A at the origin on a bi-infinite zero tape, halting without a step on a missing entry. The 5×5 machine counts the transition into Z. Let $t$ denote steps and $\sigma$ the final number of nonzero cells. Results here concern only the specified earlier strings. The two parts use independent notation.

## Earlier BBi18–21

|Machine|Missing entry|Bounds|
|---|---|---|
|18|A4|$V(M-2)<\sigma\le t<V(M-1)$|
|19|E3|$V(N)<\sigma\le t<V(N+1)<f_{\omega\cdot2}(30)$|
|20|B5|$V_4(A_0-1)<\sigma\le t<V_4(A_0)$|
|21|D3|$V_4(A_0-1)<\sigma\le t<V_4(A_0)$|

## Parameters and inequalities

Brackets in a function superscript denote iteration. Use
$$
f_0(z)=z+1,\quad f_{\alpha+1}(z)=f_\alpha^{[z]}(z),\quad H(z)=f_\omega(z)=f_z(z),
\qquad (W,U,V,V_4)=(f_{\omega+1},f_{\omega+2},f_{\omega+3},f_{\omega+4}).
$$
Write $B_j(z)=2\uparrow^j z$, $C_j(z)=3\uparrow^j z$, $Q(j)=C_j(3)$ and $G_0=4,\ G_{i+1}=Q(G_i)$. Set
$$
A_0=2B_{23}(4)-8,\quad M=2A_0,\quad e=B_{A_0}(16)-4.
$$
Define
$$
P_0(v)=v+2,\quad P_{r+1}(v)=P_r^{[v+1]}(1),\quad K(d,a)=(a,P_{2a}(d)-1).
$$
For the 19-instruction table take $(d_0,a_0)=K^{[4e/3-1]}(1,5)$ and $N=4d_0+M-3$. All these integers come from the blank run. The inequalities below use increasing arguments at least 3, except where an initial value is given explicitly.

* $P_1(v)=2v+3$ and $P_r(v)+3=B_{r-1}(v+3)$ for $r\ge2$. Start with $P_2(v)+3=2^{v+3}$ and use $B_j^{[2]}(1)=4$ in the induction.
* $B_j(z)\le f_{j+1}(z)$ for $z\ge3$, $f_j(z)\le B_j(3z)$ for $z\ge4$, $j\ge1$. Start with $f_1(z)=2z$, $f_2(z)=z2^z$. For the lower induction compare $z$ iterates starting at $z$ with those starting at 1 (the first two iterates of $B_j$ reach 4). For the upper induction use $B_j(u)\ge3u$ at $u\ge4$, giving at most two $B_j$ calls per $f_j$ call, and $B_j^{[z]}(1)\ge z$. The same recursive definitions give monotonicity in the input and in the finite index on these domains.
* $2C_j(z)+2\le B_j(2z+2)$ for $z\ge1$, $j\ge1$. For $j=1$ this is $2\cdot3^z+2\le4^{z+1}$. At the next rank an increment of $z$ requires one call of the preceding rank on the left and allows two on the right. Thus $H(j+2)>Q(j)+2$ for $j\ge4$, since $B_{j+1}(j+2)\ge B_j(8)$. Conversely $H(j)\le C_j(3j)<Q(j+1)$ for $j\ge4$. In particular $H^{[i]}(6)\ge G_i+2$ and $G_s<W(s)<G_{2s+1}$ for $s\ge6$. For the upper bound start with $s+2<G_s$ and apply $H(u)<Q(u+1)$ with a gap of at least two at each iteration.

## The eleven shared instructions

All four tables use the following partial core.

~~~text
1RB2RC1RC---_2LC1LA3RB0RC_3LA2LB0RA0LB
~~~

In this section write $L\langle B\,R$ for B reading the **last** letter of $L$, and $L\,B\rangle R$ for B reading the **first** letter of $R$. A returned right word omits the current cell. Put
$$Z(s,t)=0\,2^s0\,2^t,\quad X_j(a)=2^{2j}0\,2^{4a},\quad Y_j(a)=Z(4a,2j),\quad X(d,a)=X_{2d}(a).$$
A right word with no further tail ends in infinitely many zeros. In formulas with $R$ the rest of the tape is unchanged.

### Elementary scans

1. Direct substitution gives $10\langle B\to\langle B\,22$, $00\langle B\to\langle A\,32$, $c1\langle B\to33\,B\rangle$ for $c=0,1$, and $1\langle A\,3\to\langle B\,02$. In particular
$c1\langle B\,2^m0R\to3^{m+1}\langle B\,02R$ by B2, B0 and C3.
2. On $C\rangle 2^{2h}0R$, $h\ge1$, C2 and A2 alternate. At the blank use C0 A1 C3 B2 B0 C3, pop $h-1$ pairs 10 and use B0. This returns C one cell to the left of the start, with $2^{2h-1}0\,2R$ on its right. Hence $3\langle B\,2^{2h}0R\to\langle A\,3\,2^{2h-1}0\,2R$ by B3 before this scan and C0 after it.
3. For $3\langle B\,0\,2^{2h}0R$, $h\ge1$, the prefix B3 C0 A0 gives $1\,B\rangle3\,2^{2h}0R$. Apply rule 2 and $1\langle A\,3$ to get $\langle B\,0\,2^{2h}0\,2R$.
4. On $3\langle B\,0\,2^{2h+1}0R$ use B3 C0 A0 B3, alternating C2 A2, and A0 to obtain $10(01)^{h+1}B\rangle R$. When $R$ is blank, B0 C1 give $100(10)^h\langle B\,22$. Pop the $h$ pairs and 00, then use $1\langle A\,3$ to get $\langle B\,0\,2^{2h+4}$.
5. Thus $B\rangle 2^{2s}0\,2^{2t}\to\langle B\,Z(2t+4,2s-2)$ for $s\ge1,t\ge0$. Write $F(s,t)$ for this scan. B2, B0 and C3 leave $2s-1$ threes at the left of $0\,2^{2t+1}$. Apply the empty-tail part of rule 4 once and rule 3 another $2s-2$ times.

### Two types of stack entry

For either $c=0,1$, popping $c1$ with B on the 1 returns B immediately left of the pair, replacing the right word as follows.
$$X_j(a)\longmapsto Y_j(a+1),\qquad Y_j(a)\longmapsto X_j(P_j(a)-1).$$
For the first formula rule 1 produces $2j+1$ threes before $0\,2^{4a+1}$. Use rule 4 once, then rule 3 exactly $2j$ times. This also proves the second formula at $j=0$ since $Y_0(a)=X_0(a)$. At rank $j+1$ the second formula starts by rules 1 and 4, leaving $10(01)^{2a+1}$ as B begins scanning $2^{2j+2}$. Now $F(j+1,0)$ returns $Y_j(1)$. From right to left, each pair of 01 words acts by $P_j$, the last single 01 gives $X_j(P_j^{[a+1]}(1)-1)$, and 10 adds two leading twos. This induction proves termination as well.

Two consequences used below are that $3\langle B\,Z(4a+1,2j)$ gives $X_j(P_j(a)-1)$ (enter just after rule 1), and $c1\langle B\,Z(4a+2,2j)$ for $j\ge1$ gives $22Y_{j-1}(P_j(a))$ (there are $2a+2$ copies of 01).

### Blank start and the three-cell return

If B scans a blank with two more blanks on the left and $2^{2j}0R$ on the right, B0 C0 A0 B3 and an alternating scan give $10(01)^{j+1}B\rangle R$. In particular, if the original right word is $X(d,a)$ for $a\ge1$, apply $F(2a,0)$, pop $d$ pairs of 01, a single 01 and then 10. B is exactly three cells to the left and the right word is $X(K(d,a))$, using a pair as the two arguments of $X$. No cell farther left was read. Starting from **B** on a blank tape, the same initial scan gives $1001\,B\rangle0$. B0 C1, the 00 pop and $1\langle A\,3$ return with $X(0,1)$. Repetition gives an infinite run. Starting from **A** gives a different result.

From A, 22 steps give B on blank, all cells to its left blank and $0\,2^6$ on the right. Apply the preceding blank scan three times, each time processing its whole right word before the next scan.

| Right word | Scan and first return | After popping the saved pairs |
|---|---|---|
| $0\,2^6$ | $10(01)\langle B\,Y_2(1)$ | $X_3(12)$ |
| $2^6\,0\,2^{48}$ | $10(01)^4\langle B\,Y_{23}(1)$ | $22Y_{23}(q)$ with $q=P_{24}(1)$ |
| $22\,0\,2^{4q}0\,2^{46}$ | $10(01)^2\langle B\,Z(50,4q-2)$ | see below |

Here $A_0=2q-2$. The first 01 in the last pop uses the $4a+2$ case with $a=12$ and $j=A_0+1$, giving $22Y_{A_0}(w)$ for $w=P_{A_0+1}(12)$. The next 01 gives $10\,333\langle B\,Z(4w+1,2A_0)$. The last 3 gives $X_{A_0}(P_{A_0}(w)-1)$, where $P_{A_0}(w)-1=e$. Rule 2 applied to the next 3 now brings A to the first 3. Take this new head position as coordinate 0. The exact tape is
$$10[A]3\,3\,2^{M-1}0\,2^{4e+1}.$$

The core has used no A3 yet.

### Restarting at a separator

Write $p$ for a separator read by D, with enough erased cells on its left and an even number $L$ of twos to its right, followed by blanks. All uses with a five-cell retreat have at least four blanks on the left. There are two versions here.

* D0 = 1LA (20, 21). D0 A0 B1 A1 C1 give B scanning $2^{L+2}$ at $p-1$. Then $F(L/2+1,0)$ gives B at $p-2$ with $Z(4,L)$. Use the blank scan and $F(2,L/2)$, giving $10\,01\langle B\,Z(L+4,2)$. Pop 01 using the ordinary or $4a+2$ case and then 10. The result is B at $p-5$ with $X(1,L/2+4)$. At $L=0$ the intermediate $p-2$ has $X(0,1)$, and the remaining steps are one $K$.
* D0 = 1RA (18, 19). Rightward A2 C2 pairs, A0 B0 C1 and $L/2$ pops of 10 put B back at $p$ reading 1 with $2^{L+2}$ on its right. Pop 01 to give $Z(4,L+2)$ and continue as above. At $p-5$ the result is $X(1,L/2+5)$.

Thus for an empty tail we may count the returns as
$$C_\epsilon(n)=K^{[n-1]}(1,4+\epsilon),\qquad \epsilon=1\ \text{at 18 and 19, otherwise }0.$$
After $n\ge1$ such counted returns B is at $p-2-3n$. For $\epsilon=1$ the first is part of the five-cell retreat. At all the actual endpoints both coordinates are positive multiples of three. Indeed $P_r(v)-1=B_{r-1}(v+3)-4$ is a multiple of three when the power of two has even exponent, as it does here at all large ranks. Every segment makes more than three returns. Also $3\mid A_0,M,e$.

### Reaching the first batch at 18

The 18-entry machine starts by writing two consecutive 4s at 0 and 1. Alternating A2 C2, the six-step turn of rule 2, then $A_0-1$ pops of 10 give B at 1 with right word $2^{M-2}0\,2^{4e+2}$.

B4 at 1 writes 0. E2 fills $2,\ldots,M-1$ with 4s, E0 writes 1 at $M$, D erases $4e+2$ twos. With $(h,k)=C_\epsilon(4e/3)$ there is a remainder of one. B0 C1 leave 22, with B at $b=M-1$ on 4. The right word is $2^T0\,2^{4k}$ for $T=4h+2$. B4 writes 0. E fills $T$ fours, E0 writes 1 at $z=b+T+1$, D erases $4k$ twos. After $(d,a)=C_\epsilon((4k-3)/3)$ there is a remainder of two. B0 C0 bring A to the 1 at $z$, right word $32X(d,a)$. The five steps A1 C3 B2 B0 C3 now put B on the 4 at $z-1$, with $Z(4d+2,4a)$ to the right.

## A batch of $T$ segments at 18–21 instructions

At a batch start B reads a 4 at $b$ followed by $2^T0\,2^{4k}$, $T=4h+2$. The pair $(h,k)$ consists of positive multiples of three and $k>Q(h)$. In all four machines B4 writes 0, E fills $T$ fours, E0 writes 1 at $z=b+T+1$, and D erases $4k$ twos. As above the warm-up gives $(d,a)=C_\epsilon((4k-3)/3)$, with A reading 1 at $z$ and right word $32X(d,a)$. Use the five steps above. The following three cases use the current $(d,a)$ on the right, updating both coordinates together.

1. B4 E0 write 01 at $z-1,z$ and D erases $4d+2$ twos. The distance after the retreat is $4d-2$, leaving one after $(4d-3)/3$ returns from $(1,2a+4+\epsilon)$. B0 C1 B0 leave 222. C is now at $z-2$ on 4 with $2^{4d+3}0\,2^{4a}$ on its right, in updated coordinates.
2. When C reads 4 before $2^{2r+1}0R$, C4 followed by C2/A2 pairs, C2 and A0 leaves $4(01)^{r+1} B\rangle R$, even for $r=0$. Here $r=2d+1$. After $F(2a,0)$ the $d+1$ pairs of 01 take $Y_{2a-1}(1)$ to $Z(4v,4a-2)$ for $v=P_{2a}(d)$. B is back at $z-2$. B4 E0 write 01, D erases $4v$ twos. Since $v\equiv1\bmod3$, the distance to $z-1$ after retreat is $4v-4$, exactly divisible by three. Update $(d,a)\gets K^{[(4v-4)/3]}(1,2a+3+\epsilon)$. B reads 1 at $z-1$, preceded by 40.
3. At a 1 in position $u$ with this left context, pop 01 to leave $Z(4a+4,4d)$ at $u-2$. B4 E0 write 01, D clears $4a+4$ twos. The remaining distance to $u-1$ is $4a$. Update $(d,a)\gets K^{[4a/3]}(1,2d+4+\epsilon)$, reaching B on 1 at $u-1$. Starting at $u=z-1=b+T$ use this case exactly $T-2$ times to arrive at $b+2$.

Let $(D,R)$ be the final pair. A last 01 pop finds B at $b$ on the 0 left by B4. B0 writes 2. Now C at $b-1$ has $2Z(4R+4,4D)$ on its right. If the current symbol is 4, the $r=0$ case in step 2 leaves one 01. Apply $F(2R+2,2D)$ then pop 01, obtaining the next batch at $b-1$ with
$$h=R,\qquad k=P_{2R+1}(D+1)-1.$$
The batch has not read $b-2$ and uses none of A3, A4 or E3. In particular at **18** the starts descend from $M-1$ through 2. Then C0 at 1 finds A4 missing at 0. The four sites $-2,0,1,2$ and the right word $Z(4R+4,4D)$ give $\sigma=8+4D+4R$.

### Starting a row for 19 and 20

A short double scan is useful. B reading 1 at $u$, preceded by 4 and followed by $X(d,a)$, executes B1 A4 A1, writing 12 at $u-1,u$. C scans $4d$ twos by rule 2 and comes back to the 2 at $u$, followed by $4d-1$ twos. Repeat with this new start. C1 at $u-1$ gives B at $u-2$ followed by $2^{4d}0\,2^{4a+2}$. No A3 is needed.

At **19** use A3 B0 C1 B0 C0 A0 B3 C2 A2 C2 and A4 A3 B1 A0 B1 A1 C1 B2 B2 at the original core exit. The left word is now 100133 and B reads 4 at 1. B4 writes 0. At **20**, A3 E3 write 05 at 0 and 1, with the old 1 still at $-2$. In either case E fills $2,\ldots,M$ with 4s, E0 writes 1 at $M+1$, D clears $4e+1$ twos. The empty-tail return gives $(d,a)=C_\epsilon(4e/3)$ with B on 1 at $M+1$. The double scan puts B on 4 at $p=M-1$.

A row starts at $p$ on 4 with right word $2^n0\,2^{4a+2}$, $n=4d$ initially. B4 writes 0, E fills $n$ fours and E0 writes 1. D erases $4a+2$ twos. Taking $(h,k)=C_\epsilon(4a/3)$ leaves a remainder of one. B0 C1 give the batch start $b=p+n$. Consecutive batches reach $b=p+1$, exactly $n$ batches, ending with C on 0 at $p$ followed by $2Z(4R+4,4D)$.

### Extra batches at 19

The first row has $4d_0$ batches. At its end $p=M-1\equiv2\bmod3$, sites 2 through $p-1$ are still 4, site 1 is 0 and the left word at $-5$ through 0 is 100133.

For $p\ge5$, C0 A4 A3 B1 A4 A1 leave $12[C]4\,2Z(4R+4,4D)$. This makes a normal batch at $p$. After it C is reading 2 at $p-1$, preceded by 1. Rule 2 for two twos and C1 give B on 4 at $p-3$ followed by $22Z(4R+5,4D)$ with updated $D,R$. B4 writes 0, E fills two fours, E0 writes 1 at $p$ and D erases $4R+5$ twos. The distance after retreat is $4R+1$. Take
$$(h,k)=K^{[4R/3]}(1,2D+5).$$
B0 C1 now give two more batch starts, $p-1$ and then $p-2$. This restores the invariant with $p-3$. Hence $M-3$ further batches run before $p=2$, giving $N$ in all.

Now C0 A0 B3 C2 A0 leave 1001 to pop after $F(2R+2,2D)$. Pop 01 and 10. B at 0 reads 3 with right word $X_{2R+2}(L)$ for $L=P_{2R+1}(D+1)-1$. Rule 2 gives $1001[A]33\,2^{4R+3}0\,2^{4L+1}$, with A at $-1$. A3 B1 A0 B1 A1 C1 B2 B2 B4 leave $10330[E]3\,2^{4R+3}0\,2^{4L+1}$. E3 is missing. Thus $\sigma=8+4R+4L$.

### Rebuilding rows at 20

At each row end $p\ge3$ is odd, sites $2,\ldots,p-1$ are 4, and site 1 holds 5. C0 A4 A3 E2 E0 form 1041 at $p-1,\ldots,p+2$. D clears $4R+4$ twos. With the retreat this leaves distance $4R$ to $p+2$. Take
$$(d',a')=K^{[4R/3]}(1,2D+4).$$
The double scan from $p+2$ returns B to the 0 at $p$. B0 C1 give B at $p-2$ followed by $2^{4d'+2}0\,2^{4a'+2}$. This starts a new row of $n=4d'+2$ batches if $p>3$. At $p=3$ it finds B5 missing at 1, with only the 1 at $-2$ in the left context. Thus $\sigma=6+4d'+4a'$. There are exactly $(M-2)/2=A_0-1$ rows. All inner repetitions are finite by rank induction, and the positions counted above decrease to the stated exit, proving blank-tape halting.

### The five-symbol version at 21

This table has the same row parameters and final $(d',a')$ as at 20. It trades an extra active instruction for the sixth symbol. There are only three differences along the trace.

1. At the first A3 the four cells from $-2$ to 1 contain 1033. A3 D0 A1 C1 B2 B2 B4 E3 leave 3300 and E at 2. At 20, A3 E3 leave 1005 in two steps.
2. No intervening batch or double scan uses A3, D1 or E3. In each rebuild replace A3 by A3 D1 B4. The three writes 410 at $p,p-1,p$ restore the same 10 and the same E position as at 20. The four initial cells stay untouched since $p-1\ge2$.
3. Upon reaching position 1 after the last rebuild, B0 C0 A3 change 3300 to 3432 and stop on D3 at $-2$.

Thus $\sigma_{21}=\sigma_{20}+2$ and $t_{21}=t_{20}+2(A_0-1)+9$. The same timing estimate below holds with 3001 in place of 3000, covering every extra step.

## Growth and physical time

Put $J(a)=2^{(4a+100)^3}$. The following estimates control a run of $K$ returns. For $0\le d\le a$, $a\ge4$, put $w=P_{2a}(d)-1$. Then
$$
w>Q(a),\qquad
J(2w+5)<C_{2a-1}(d+5)<Q(2a)<Q(J(a)).
$$
For the first inequality use $B_{a+2}(3)=B_{a+1}(4)\ge B_a(8)\ge2Q(a)+2$. For the second, with $v=C_{2a-1}(d+3)$ the extra two in the argument give at least $3^{3^v}$, enough for the cubic exponent. Finally $C_{2a-1}(3)>d+5$. In particular after $n\ge3$ counted returns in $C_\epsilon(n)$ the first coordinate is at least $G_{n-2}$ and the second has $J$ below $G_{n+2}$, since $J(5)<G_1$. With a seed second coordinate $b\ge4$ and $J(b)<G_z$, the corresponding bounds after $l$ actual $K$ calls are $G_{l-1}$ and $G_{z+l}$. We use $J(2a+5)<G_a$ for $a\ge4$, immediate at 4 and preserved since $G_{a+1}>3^{3^{G_a}}$.

**Timing.** Write $a_*$ for the last second coordinate, using $L$ at 19. Then $t<J(a_*)$. Here is an explicit count to include the work between returns. All arithmetic parameters, including the $P$ evaluations, ranks and inner repetition counts, are bounded by $B=4a_*+100$. Within a $P$ call the arguments in the iterated list increase to the final value. Across segments the new output dominates the previous one. For a restart at $2d+c$ with $3\le c\le5$ and previous $a=B_{2d-1}(u+3)-4,\ u\le d$, the very first return has second coordinate $B_{4d+2c-1}(4)-4>a$ (one extra rank supplies an argument exceeding $d+3$). After clearing a long block and restarting from 4 or 5, the number of returns alone exceeds the previous second coordinate minus two. In the second segment of a batch the temporary $v$ is covered in the same way. The cross-batch argument $P_{2R+1}(D+1)-1$ is bounded by the next warm-up output or by $L$. The first core parameters are at most $e+1$, and the outermost counts $M$, $N$ or $A_0-1$ are below $B$.

For clarity, count the recursive pops as trees. The $Y_{j+1}$ rule expands into at most $2B+2$ lower-rank pops plus direct work, and the $X_j$ rule uses only direct work. The tree depth is at most $B+2$. The elementary scans visit at most $5B+20$ symbols per pass with at most $2B+2$ repeated sweeps, so $1000(B+1)^2$ steps pay the direct work of a node, including $F$. Each isolated $K$, each D restart and each intervening operation uses at most $10B+100$ roots, counting direct scans as roots too. The three starts of the core fit the same allowance. There are at most $B$ rows, $B$ batches per row, $B$ segments per batch, and $B$ returns per segment. Allowing for warm-ups, row changes, and the last scans, $3000(B+1)^7$ roots suffice. Therefore
$$t\le 3000(B+1)^7(2B+2)^{B+3}\,1000(B+1)^2<2^{B^3}=J(a_*).$$

**Segments.** Each of the ordinary repeated segments takes fewer than $2a$ returns, with seed $J$ below $G_a$. Hence $J(a')<G_{3a}<W(J(a))$. If $d>3u+5$ with $u\ge6$, the number of returns minus two exceeds $2u+3$. Thus $d'>3W(u)+5$ since $W(u)<G_{2u+1}$. The second segment has the longer length controlled by $v$ below, with the same lower bound.

**Batches.** At each batch start $k>Q(h)$, including the transition to $h=R$ and $k=P_{2R+1}(D+1)-1$. Therefore the warm-up gives $d>3T+5$. Each of the $T$ segments again sends $d>3u+5$ to $d'>3W(u)+5$ by the length estimate, so $D>3U(T)+5$. In particular a batch with $h>3s+5$ gives $D>3U(s)+5$.

In the reverse direction put $j=J(k)$. The warm-up length plus two and $T+4$ are both less than $j$, so after the warm-up $J(a)<W(j)$. The first and repeated segments have $J(a')<W(J(a))$ as before. In the second segment $J(v)<Q(2a)<W(J(a))$ by the two-argument margin above. There are fewer than $2v$ returns, so $J(a')<G_{3v}<W(J(v))$. The final transition to the next batch satisfies $J(k')<C_{2R}(D+6)<Q(2R+1)<W(J(R))$. The special two-marker restart at 19 costs the same one $W$, and has next $h>D$. Thus including any of these exits, or the terminal $L$, a batch costs at most $T+3$ applications of $W$ starting at $j$, strictly below $U(j)$.

At 18 take $n=M-2$, at 19 take $n=N$. The first $h$ exceeds $3n+5$, by $e>100M$ at 18 and $a_0>Q(d_0)$ at 19. Write $c=n+1$. At 18, $H(c)>4e/3+2$ by $c=2A_0-1$. At 19, $H(c)>4a_0/3+2$ since $c>4d_0$ and $a_0=B_{2d_0-1}(u+3)-4$ for $u\le d_0$. Thus the first $J(k)<W^{[2]}(c)<U(c)$. Iterating over exactly $n$ batches gives $D>3V(n)+5$ and $J(a_*)<U^{[n+1]}(c)=V(c)$.

**Rows.** At 20 put $m=A_0-1$ and $c=m+1$. Initially $d>3m+5$ and $J(a)<W^{[2]}(c)<U(c)$, since $H^{[2]}(c)>4e/3+2$. A row has $n=4d$ or $4d+2$. Its warm-up gives $h>3n+5$ and $J(k)<W(J(a))$. Its $n$ batches give $D>3V(n)+5$. The last rebuild has $d'>D$ and $J(a')<W(J(R))$. Since $n+2<J(a)$, the whole row satisfies
$$d>3s+5\ \Longrightarrow\ d'>3V(s)+5,\qquad J(a')<U^{[n+2]}(J(a))<V(J(a)).$$
Iterating for $m$ rows, using $U(c)<V(c)$, proves the last window.

### Eliminating the 19-entry parameter

The inequality $B_j(z)\le f_{j+1}(z)$ gives $M+10<H(26)$ and $e+4\le f_{A_0+1}(16)<H^{[2]}(26)$. Set $z=H^{[3]}(26)$, so $4e/3+2<z$. For $1\le d<a$, $a\ge5$, one return has
$$4a'+16=4B_{2a-1}(d+3)\le4 f_{2a}(d+3)<H(4a+16).$$
Starting at $(1,5)$ yields $4a_0+16<H^{[4e/3-1]}(z)$. Another $H$ absorbs $M<z$, giving $N+1<W(z)<W^{[2]}(26)<U(26)$. Thus $V(N+1)<V^{[2]}(26)<f_{\omega\cdot2}(30)$.

## Earlier 5×5 table

Use $f_0(x)=x+1$, $f_{\alpha+1}(x)=f_\alpha^{[x]}(x)$ and $f_{\omega(r+1)}(x)=f_{\omega r+x}(x)$ for $r=0,1,2$. A superscript in square brackets counts iterations. Put

$$
g_i=f_{\omega+i},\qquad F=f_{\omega\cdot2},\qquad
J_i=f_{\omega\cdot2+i},\qquad Q=f_{\omega\cdot3}.
$$

Thus $g_0(x)=f_x(x)$, $F(x)=g_x(x)$ and $Q(x)=J_x(x)$. The earlier 5×5 table satisfies

$$
f_{\omega\cdot3}(4)<\sigma\le t<f_{\omega\cdot3}^{[2]}(4).
$$

All indices and arguments are natural numbers. In nested expressions the largest column acts first.

$$
\begin{aligned}
K_0(x)&=x+1,&K_{i+1}(x)&=K_i^{[2x+2]}(0),\\
h_0(x)&=1+K_1(K_2(\cdots K_{2x+2}(0)\cdots)),&
h_{i+1}(x)&=h_i^{[2x+2]}(1),\\
S(k)&=h_1(h_2(\cdots h_k(1)\cdots)),&
O(k)&=2S(k)+2.
\end{aligned}
$$

Take $S(0)=1$. The new row uses the two outputs

$$
n=O(1)-1,\qquad b=O(2)-1.
$$

It computes

$$
W_0(a)=O(a+3)-1,\qquad W_{k+1}(a)=W_k^{[a+1]}(b).
$$

Put $a_n=b$, $a_{i-1}=W_i(a_i)$ for $1\le i\le n$, and $m=a_0$. In particular the descent stops after $W_1$. The precise bounds are

$$
\begin{aligned}
Q(n)&<\sigma=m+7\le t<Q(n+1),\\
J_n(b+1)&<\sigma\le t<J_n(b+2),\\
J_{n-1}^{[b+2]}(b+1)&<\sigma\le t<J_{n-1}^{[b+2]}(b+2).
\end{aligned}
$$

## Reading the transitions

Use the physical state names. Brackets precede the scanned cell and $R$ denotes any unread suffix. A label such as B2 identifies state B reading symbol 2. Omitted ends are blank.

We use configurations of the form

$$
L\,3^a2^{k+1}[D]dR,\qquad d\in\{1,4\}.
$$

| Prefix $L$ | Row | Run length $a$ | Initial value after a reset |
|---|---|---|---|
| empty | $K$ | $2x+1$ | $0$ |
| $4$ | $h$ | $2x+1$ | $1$ |
| $4201$ | $W$ | $x$ | $b$ |

Write $X(a,k;R)=4201\,3^a2^{k+1}[D]R$. The command 1 computes the current column and returns to that column. The command 4 computes a positive column and drops to the next lower one. Column zero has its own exit on 4.

**A common sweep.** D reads $d$, writes $e$ with $1\mapsto3$, $4\mapsto4$, and moves left into B. Each repetition of

$$
\mathrm{B2}\ (\mathrm{C2})^k\ (\mathrm{C3})^{k+1}\ \mathrm{C1}
$$

turns one 3 on the left into a 1 on the right while preserving the block of $k+1$ twos. After $a$ repetitions the tape is $L\,2^k[B]2\,1^a eR$. This also covers $a=0$. For $k>0$, B2 followed by $k-1$ copies of C2 gives

$$
L[C]2\,3^{k-1}1^{a+1}eR
\quad\text{in a total of }1+(2k+3)a+k\text{ steps}.
$$

The reset rules below take $L[C]2\,3^qR$ to the same row with its initial value, column $q$, and head in D on $R$. Thus $q=k-1$ gives $a+1$ calls to column $k-1$. When $e=3$, D3 restores the original column by writing a 2. When $e=4$ the machine is already at the next exit.

**A reflection.** Starting on $[C]3^j4$ for $j\ge1$, perform $(\mathrm{C3})^j$, C4, D2 and $(\mathrm{C2})^{j-1}$. The block is restored, with C one cell to its left, in $2j+1$ steps. This also explains the successive sweeps of lengths $1,2,\ldots,u$ after A3 on $3^u[A]3R$. A3 writes 4, the sweeps leave C just left of $3^u4R$, and the whole operation takes $(u+1)^2$ steps.

### The bottom two rows

For $k=0$, one more B2 after the common sweep puts C on the last cell of $L$, or on a blank if $L$ is empty. The $a+1$ ones now lie immediately to its right.

* **Empty prefix.** C0 and $a+1$ copies of B1 give $3^{a+2}[B]eR$ in $4a+4$ steps from entry. If $e=3$, B3 returns with value $x+1$. If $e=4$, use B4, $(\mathrm{E3})^{a+2}$, E0, $(\mathrm{B1})^{a+2}$, B3. These $2a+7$ steps give $4\,3^{a+2}2[D]R$, entering the $h$ row with value $x+1$.
* **Prefix 4.** C4, D0, E4 and $a+1$ copies of A1 give $2\,3^{a+1}[A]eR$ in $4a+6$ steps from entry. If $e=4$, this is the output. If $e=3$, the reflection with $u=a+1$ gives $[C]2\,3^{a+1}4R$. Reset the bottom row at column $a+1=2x+2$. The 4 makes it descend through $K_{2x+2},\ldots,K_1$ and then return to the $h$ row with one added. This is $h_0(x)$.

For the empty prefix the reset takes $3+q$ steps by C2, C0, B3 and $(\mathrm{D3})^q$. For prefix 4 the eight steps C2, C4, D0, E4, A3, C2, C0, B3 give $32[D]4\,3^qR$. The bottom exit just proved takes $(4+4)+(2+7)=17$ steps at $a=1$, then $(\mathrm{D3})^q$ completes the reset in $25+q$ steps total.

This proves the bottom row by induction on the column and then the next row by the same induction. At each positive column the inner iteration has a finite number of calls, with the unused suffix preserved. In particular, writing

$$
I(q,R)=4[C]2\,3^q4R,\qquad P(x,R)=2\,3^x[A]4R,
$$

we have $I(q,R)\to P(O(q),R)$. Denote the exact cost of this calculation by $c(q)$, stopping before A4. It includes the reset of $25+q$ steps, the positive-column descents and the zero-column output. All their costs were given above, so $c(q)$ is independent of $R$.

### Starting the new row

The first 14 steps are

~~~text
A0 E0 B3 D0 E0 B0 A0 E2 A4 E0 B4 E4 A3 C2
~~~

This gives $I(1,03)$. At step 22 the tape is $32[D]43403$ and at step 40 it is $4\,3^3 2^2[D]403$. The latter two checkpoints are inside the same call. We reach $P(O(1),03)$ at time $14+c(1)$.

For $x\ge1$, $P(x,R)$ returns to $X(x-1,0;R)$ in $p(x)=4x+7$ steps. The transition sequence is

$$
\begin{aligned}
&\mathrm{A4}\ (\mathrm{E3})^x\ \mathrm{E2}\ \mathrm{A0}\ \mathrm{E0}\ \mathrm{B3}\ \mathrm{D0}\ \mathrm{E1}\\
&(\mathrm{B1})^{x-1}\ \mathrm{B4}\ (\mathrm{E3})^{x-1}\ \mathrm{E1}\ (\mathrm{B1})^{x-1}\ \mathrm{B3}.
\end{aligned}
$$

E2 erases the old 2 and the next five steps establish the prefix $4201$. The rightmost 4 becomes the first column mark. The actual return gives $X(n,0;03)$.

From there D0, E3, E0, B1, B0, A0, E2, A3, C4, D2 give $4201\,3^{n-1}[C]3^2 4403$. Use the reflections of lengths $2,\ldots,n+1$, omitting the final C2. This gives $4201[C]2\,3^n4403$ in

$$
10+\sum_{j=2}^{n+1}(2j+1)-1=(n+1)^2+2(n+1)+6
$$

steps from $X(n,0;03)$. Only $n\ge1$ is needed here.

**Reset for prefix 4201.** For every $q\ge0$, apply C2, C1, B0, A1, A3, C3, C4, D2, C2 to $4201[C]2\,3^qR$. The result is $I(2,3^qR)$. The two-row computation followed by its return gives $X(b,0;3^qR)$, then $q$ copies of D3 give $X(b,q;R)$. The total cost is

$$
r(q)=9+c(2)+p(O(2))+q.
$$

In the actual run $q=n$ and $R=4403$. This is how the output of the first computation becomes a column number.

**Column zero for prefix 4201.** After the common sweep and the extra B2, the tape is $420[C]1\,1^{a+1}eR$. C1, B0, A1 and another $a+1$ copies of A1 give $422\,3^{a+2}[A]eR$ in $4a+6$ steps from entry.

* For $e=3$, reflect with $u=a+2$ and use one further C2. These $(a+3)^2+1$ steps give $I(a+3,R)$. The return from $P(O(a+3),R)$ gives $X(W_0(a),0;R)$.
* For $e=4$, the sequence A4, $(\mathrm{E3})^{a+2}$, E2, A2 halts in $a+5$ more steps at $41[Z]0\,1^{a+2}4R$.

The positive-column rule now proves $W_k$ by induction for every $a,k\ge0$. On input 1 there are $a+1$ lower calls from $b$ and a final D3. On input 4 at a positive column, the same calls leave the head on 4 one column lower. Starting at $X(b,n;4403)$ we therefore stop at

$$
41[Z]0\,1^{m+2}4403.
$$

The score is $2+(m+2)+3=m+7$. Since a single step adds at most one nonzero cell, $\sigma\le t$.

## Growth and time

On positive arguments all the hierarchy functions used here are strictly increasing in their argument and exceed it. Within each of the three finite successor chains, higher indices give weakly larger values. These facts follow by induction on the successor index, then by taking the diagonal at each limit. In particular $f_1(x)=2x$ and $f_2(x)=x2^x$.

For $x\ge1$, $K_i(x)\ge f_i(x)$ and $h_i(x)\ge g_i(x)$. Indeed $K_i(x)\ge x+1$ for all $x\ge0$, so $K_i(0)\ge i+1$ by $K_{i+1}(0)=K_i(K_i(0))$. In $2x+2$ calls the first $x+2$ raise the input to at least $x$, and the last $x$ establish the successor comparison. In $h_0(x)$ the first call reaches at least $2x+3$ and the next exceeds $f_x(x)$. The same successor argument then applies to $h_i$. Since $h_i(1)\ge i+2$, we get $h_p(1)=h_{p-1}^{[4]}(1)\ge F(p-1)$ for $p\ge2$.

For upper bounds set $B(x)=2x+4$. Induction gives

$$
B(K_i(x))\le f_{i+1}(B(x))\quad(x\ge0),\qquad
B(h_i(x))\le g_i(B(x))\quad(x\ge1).
$$

For the first inequality the base is $B(x)+2\le2B(x)$ and the step starts from $B(0)=4$ with $2x+2<B(x)$ calls. For $h_0$ there are $B(x)-2$ calls controlled by $f_{B(x)-1}$, with one extra call sufficient for the final increment. For higher columns start at $B(1)=6\le B(x)$. Consequently

$$
b+3=B(S(2))\le g_2^{[2]}(6)<g_3(4)<F(4).
$$

Here $g_2(4)>6$. Also $n=2h_0^{[4]}(1)+1\ge33$, and $b>2n$ since $h_2(1)\ge2$ gives at least six $h_0$ calls in $h_1(h_2(1))$ and each at least doubles its input.

For $p\ge8$, the first two descending columns of $S(p)$ use five calls of $h_{p-1}$ in all. Put $z=g_{p-1}^{[5]}(p)$ and $y=g_{p-1}^{[6]}(p)$. The other $p-2$ calls give

$$
B(S(p))\le g_{p-2}^{[p-2]}(z)<g_{p-1}(z)=y<F(p).
$$

In particular $2F(p-1)<O(p)<F(p)$.

### A time bound that allows erasures

Store the head symbol separately and trim the two sides at the outermost nonzero cells. Write $\ell,r$ for the lengths of the two sides. The last symbol of the word consisting of the scanned cell followed by the right side is never 2. This holds at the start. A right move retains the last symbol or exposes a blank. No left move writes 2, and the only left move writing zero, E2, must have a nonempty right side by this invariant.

Define $V=\ell+r+1$, subtracting one when in D scanning 0 with empty left side. This never decreases. Every left move extends the right side by one, including E2. If a move pops the last cell on the left, the new head symbol is nonzero, so no subtraction is due. If the left side was already empty the added cell covers any subtraction. Right moves extend the left side except possibly D0 with empty left side, in which case the subtraction disappears on entering E.

The terminal value is $m+9$. Encode the two lists with digit 5 as each terminator, plus one base-six digit each for the state and head symbol. The lengths can be recovered and the code takes at most $V+4$ digits. There are $t+1$ distinct configurations, including both endpoints. Therefore

$$
t<6^{m+13}<f_3(m),
$$

using just two $f_2$ calls for the last inequality, since $m\ge b>8$. This argument bounds physical transitions, including the time spent below the new row.

### The narrow interval

For $x\ge b$ we have $W_i(x)\ge x+2$. For $x\ge b$ and $1\le u\le x/2$, we also have

$$
W_i(x)\ge 2J_i(u).
$$

At column zero use $W_0(x)=2S(x+3)+1>2F(x+2)$. At the successor, $x+1$ lower calls each increase the value by at least two. The first $u$ reach at least $2u$, the next $u$ preserve the factor of two by induction, and any remaining calls increase the value.

We can start the comparison at a larger argument on the first call. Indeed $W_i(b)\ge 2J_i(b+1)$ for every $i$. Column zero satisfies this directly. For column $i+1$ use this stronger hypothesis on the first of the $b+1$ calls and the preceding factor-of-two estimate on the remaining $b$. Put $s=W_n(b)$. The next descent gives

$$
m\ge W_{n-1}(s)\ge2J_{n-1}(J_n(b+1))
=2J_{n-1}^{[b+2]}(b+1).
$$

For the upper bound use $D(x)=2x+10$. Inductively, for $x\ge b$,

$$
D(W_i(x))<J_i(D(x)),\qquad
D(W_{i+1}(x))<J_i^{[x+1]}(D(b)).
$$

The base follows from $W_0(x)<F(x+3)$ and $F(x+4)>2F(x+3)+10$ by the successor formula for $g_{x+4}$. Iterating the first inequality proves the second, which implies the first at index $i+1$.

For $i\ge1$, $D(W_i(b))<J_i(b+2)$ since $D(b)<J_{i-1}(b+2)$. Apply this to the first $W_{n-1}$ in $s$, then iterate the general bound $b$ more times. It gives

$$
D(s)<Y=J_{n-1}^{[b+1]}(b+2).
$$

The next column uses $s+1$ calls of $W_{n-2}$ from $b$. Each remaining column costs at most one $J_{n-2}$ in the shifted comparison. Thus $D(m)<J_{n-2}^{[s+n-1]}(Y)$. As $s+n<D(s)<Y$,

$$
t<f_3(m)<J_{n-2}(D(m))
<J_{n-2}^{[s+n]}(Y)<J_{n-1}(Y)
=J_{n-1}^{[b+2]}(b+2)=J_n(b+2).
$$

Dropping one iteration on the lower side gives $J_n(b+1)<\sigma$. As $n<b$ and $b+2<F(4)<J_n(n+1)$ we obtain
$$ Q(4)<Q(n)<\sigma\le t<Q(n+1)<Q^{[2]}(4), $$
using $n+1<b+2<F(4)<Q(4)$.
