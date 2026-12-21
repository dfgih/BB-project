# Arithmetic on a blank tape

Five machines use the length of one block to control a computation on another. In the 3-state pair a short word becomes a longer program. The 3×6 machine makes four pairs of instructions. The 3×7 machine uses up one program and leaves exactly the word that triggers another. In 4×5 and 5×4 the computed value itself sets the number of instructions in a new batch. In 5×3 the low bits of a width determine when the feedback ends.

## Results and conventions

Start in A at position 0 on a two-way tape of zeros. An instruction writes, moves and changes state, with the move into Z counted. Write $t$ for the number of steps and $\sigma$ for the final number of nonzero cells. Each strict bound below bounds both, with $\sigma\le t$. These are lower bounds for the corresponding busy beaver problems. Upper bounds refer to the particular runs.

|States × symbols|Strict lower bound|Strict upper bound|SHA-256 prefix|
|---|---|---|---|
|3 × 6|$f_{\omega+1}^{[4]}(f_\omega(30))$|$f_{\omega+1}^{[4]}(f_\omega(56))$|`7bb782d0`|
|3 × 7|$f_{\omega+2}^{[2]}(f_\omega^{[3]}(124))$|$f_{\omega+2}^{[2]}(f_\omega^{[4]}(124))$|`9a0e635e`|
|4 × 5|$f_{\omega+2}(n_{45})$|$f_{\omega+2}(f_{\omega+1}(n_{45}))$|`0936ba80`|
|5 × 3|$f_\omega^{[5]}(2\uparrow^7 7)$|$G_7$|`4102250f`|
|5 × 4|$f_{\omega+2}^{[2]}(n_{54})$|$f_{\omega+2}^{[3]}(n_{54})$|`e67736ae`|

Here $n_{45}=f_\omega^{[6]}(2\uparrow^{11}5)$ and $n_{54}=f_\omega^{[4]}(28)$. Put $G_0=4,\ G_{i+1}=3\uparrow^{G_i}3$. We use Knuth arrows, with zero arrows meaning multiplication. Bracketed superscripts denote iteration, including the identity for zero repetitions. Our hierarchy is
$$
 f_0(x)=x+1,\quad f_{\alpha+1}(x)=f_\alpha^{[x]}(x),\quad
 H(x)=f_\omega(x)=f_x(x),\quad W=f_{\omega+1},\quad L=f_{\omega+2}.
$$
Thus the only limit needed is $\omega[x]=x$. We use monotonicity in argument and finite index on positive arguments, immediate by induction. In particular $f_1(x)=2x,\ f_2(x)=x2^x$. For $x\ge3$, $H(x+1)\ge2H(x)$.

[Machine data](machines.json) gives the full digests of the following five standard tables. Rows are A onward, columns start at 0. The digest is over the ASCII line without newline. Each entry in `roles` names, in physical row order, the states used in the proof. Each `entry` gives steps, head coordinate and the complete tape in physical names. In $u[A]v$ the head reads the first cell of $v$. Omitted cells are zero. Lowercase $u,v$ in local rewrites denote arbitrary untouched suffixes unless a blank edge is specified.

~~~text
5LC3LB5LA2RA4LB4LA_1RZ3RB1LC2RA3RC4RA_3RB1LB3LC2RC4LC2RA
4RC3LB5LA2RA4LB6LA4LC_4LC3RB1LC2RA6RB3LB1LB_3RB1LB3LC2RC5LC4LC1RZ
4LD1RZ3LA3LC2LA_2LD4LC1RB3LD1LB_0LD2LC1RC3LC2LB_2RD0LC1RB2RA3RA
1RE2LE1RZ_2RB0LD1RC_2LB1LE1RC_0LB2LD1RD_2LC0LA2LE
1LE1RZ3LA3LC_2LD3RC1RB3LD_0LD2LC1RC3LC_2RD0LC1RB2RA_3RB1LD2LE2LA
~~~

## Two column recursions

The construction builds on Pavel Kropitz's arithmetic and its analysis by Shawn Ligocki. Define
$$
 P_0(a)=a+2,\quad P_{j+1}(a)=P_j^{[a+1]}(1),\qquad
 T_1(a)=a+3,\quad T_{j+1}(a)=T_j^{[a+1]}(2).
$$
We use two different descending compositions
$$
 Z(p)=(P_0\circ\cdots\circ P_p)(1),\qquad
 V(p)=(T_1\circ\cdots\circ T_{p+1})(2).
$$
The rightmost column acts first. These functions strictly increase and grow by at least two, as follows by induction. $Z$ as a function is distinct from the halt state.

Here are the estimates used throughout.

* For $j\ge1$, $P_j(1)\ge2H(j-1)+1$. Indeed $P_i(2x+1)=2g_i(x)+1$ with $g_0(x)=x+1,\ g_{i+1}(x)=g_i^{[2x+2]}(0)$. Each $g_i$ is increasing and adds at least one. Consequently $g_i(0)\ge i+1$ and $g_i(x)\ge f_i(x)$ by spending the first x iterations reaching x and the next x comparing. Use $g_j(0)=g_{j-1}(g_{j-1}(0))$.
* $T_k(x)\ge2f_{k-1}(u)$ if $x\ge2u\ge2$. The induction uses the first u calls to reach $2u$ and the next u to compare. Thus $V(2u)>2H(u)$, since $T_{2u+1}(2)\ge 2(2u+1)+3$ and the next call has index $2u$.
* For all $x\ge2$, $Z(x)\le V(x)$ and $V(x)+12<H(x+12)$. The first follows from $P_j\le T_{j+1}$. For the second put $D(x)=2x+8$. Then $D(T_k(x))\le f_k(D(x))$. The base is $2x+14\le 2D(x)$. One $f_k$ takes $D(x)$ to at least $D(2)$ and $x+1$ more calls suffice for the induction step. Hence $V(x)+12\le D(V(x))\le f_{x+1}^{[x+1]}(12)<H(x+12)$. These estimates also give $Z(x)+24\le H(x+24)$ and $Z(x+i)+30\le H(x+30)$ for $0\le i\le3$.
* On a known halting run, no working configuration repeats. If all visited cells lie in a fixed interval of length d, $t\le qd\,s^d$ for q states and s symbols. With only nonzero writes, one may take the final segment and its neighbors. The elementary inequality $5d\,7^d<f_3(d)$ for $d\ge6$ follows from $f_3(d)\ge f_2(f_2(d))$.

## The three-state pair

Keep the physical names. Both machines have the nine instructions A1, A3, B1, B2, B3, C0, C1, C2, C3 in common. For $j\ge0$ they give
$$3^a2^j[B]2u\longrightarrow 3^{P_j(a)}2^j[Q]u,\qquad
 Q=B\ (j=0),\quad Q=A\ (j>0).$$
In fact B2, $j$ copies of C2, $j+1$ of C3 and C1 remove one left 3 and add one right 1. Repeat a times. B2, $j$ copies of C2 and C0 then give $3[B]3^j1^{a+1}u$. At zero width B1 sweeps the ones. Otherwise B3 and A3 restore $3\,2^j[A]1^{a+1}u$. Each A1 leaves a 3, calls width $j-1$ and uses B3 or A3 to restore the width. This proves termination by induction. At zero width the cost is $4a+3$ steps.

In both machines A4 leaves 4 and calls the column one width down. Consequently
$$3\,2^r[A]4u\to R(Z(r-1),u),\qquad R(p,w)=3^p[B]4w,\quad r\ge1.$$
A common sweep starts at a marker with $3^m2^j$ to its left. After writing the marker and entering C to the left, each run of $i$ copies of C2 and $i+1$ of C3 absorbs one 3. The marker instruction turns back. Widths before absorption run from $j$ to $r-1$ for $r=m+j$. After the last turn, $r$ copies of C2, C0, B3 and $r-1$ copies of A3 give $3\,2^r[A]$ at the marker. This also works for $j=0$ if $r>0$.

### 3 × 6. Four pairs

The first 18 steps give $R(3,5)$ at coordinate 0. Only three rewrites are needed.

1. $R(p,4u)$ uses B4, then C4 keeps the 4 on every turn of the sweep with $(m,j)=(p+1,0)$. In $p^2+5p+7$ steps this reaches $3\,2^{p+1}[A]4u$. Descent gives $R(Z(p),u)$.
2. $[A]054u$ reaches $R(2,44u)$ by A0 C0 B5 A5 A4 B3 A4 B2 C0 B1. From $R(p,55u)$ use B4 C5, obtaining $3^{p+1}2[A]5u$. A5 A2 followed by $p+1$ triples A3 A5 A2 replace the 3s by a program, giving $[A]05\,4^{p+2}u$. Including the ten-step reset takes $3p+17$ steps to $R(2,4^{p+3}u)$. Thus 55 applies $Y(p)=Z^{[p+3]}(2)$.
3. For a single final 5, B4 C5 give $3^{p+1}2[A]0$. At odd width $j=2i+1$ the run A0, $j$ copies of C2, $j+1$ of C3 and C5 absorbs a 3 and adds two to the width. After $i=0,\ldots,p$, width is $r=2p+3$. A0 and the final sweep give $3\,2^r[A]5$, in $2p^2+11p+15$ steps from R. A5, r copies of A2, then A3 A5 A2 give $[A]054\,5^{r-1}4$. Resetting takes us to $R(2,44\,5^{2p+2}4)$, another $r+14$ steps.

Thus step 107 gives $R(2,44\,5^8 4)$ at $-5$. After four pairs and the final 4 the right side is empty. Only now does B4 C0 B0 halt at $3^{z+2}1[Z]0$ with head 9. Each rewrite invokes only finitely many of the preceding ones, and none uses B0 early. In particular
$$y_0=Z^{[2]}(2)=Z(31),\qquad y_{i+1}=Y(y_i),\qquad z=Z(y_4),\qquad \sigma=z+3.$$

We have $2H(30)+1\le y_0$ and $y_0+24\le H(55)$. For $x\ge2s+1$ the first s calls in Y reach $2s+1$, and the next s give at least $2W(s)+1$ by the bound on $P_j(1)$. This proves the lower bound. Also $Y(x)+24\le H^{[x+3]}(26)<W(x+24)$. In the last round, counting configurations gives
$$t<H^{[2]}(y_4+24)\le H^{[y_3+5]}(26)<W^{[4]}(H(56)).$$

### 3 × 7. Two programs in succession

Here p is positive and odd. Write $D(p,w)=R(p,6w)$ and put
$$J(x)=Z(x+3),\qquad K(x)=Z(x+2),\qquad Y(x)=J^{[(x+3)/2]}(5)$$
for odd x. The outputs are odd. After 53 steps the head is at $-1$ in $R(5,556)$.

* From D, B4 B6 B6 B3 give $3^{p-1}2[A]11u$. Two width-one A1 calls give $3^{p+3}2[A]u$, in $8p+14$ steps total. From $R(p,5u)$ use B4 B5 B6 B3 to reach $3^{p-1}2[A]13u$, then A1 with its column and A3 give $3^{p+1}2^2[A]u$, in $4p+6$ steps total.
* For a following 6, A6 starts the common sweep with marker 4. C4 and C5 toggle it exactly m times. The two preparations have even m, so it ends as 4. The resulting widths are $p+4,p+3$, respectively. Descent gives $D(p,6u)\to R(J(p),u)$ and $R(p,56u)\to R(K(p),u)$. In particular $D(p,66u)\to D(J(p),u)$.
* Reset $[A]056u$ by A0 C5 C4 C0 B5 B3 A3 to $2^2[A]46u$. Two A4 descents give $D(5,u)$ since $P_0(P_1(0))=5$. Total cost 37. From $3^m2^j[A]5u$ with $m,j\ge1$, A5 and j copies of A2 produce $5^j6$. Each A3 A5 A2 replaces a 3 by a 6 to the right of the moving 5. After m triples the tape is $[A]0\,5\,6^m5^{j-1}6u$. Resetting gives $D(5,6^{m-1}5^{j-1}6u)$.
* Applied to $D(p,5u)$ this makes $D(5,6^{p+3}u)$, hence $D(Y(p),u)$. Applied to $R(p,55u)$ it makes $D(5,6^p56u)$. This gives step 137 at $-7$, namely $R(5,6^6 566)$.

The two long rewrites differ precisely at their right edges. From $D(p,\epsilon)$ the first preparation ends at $3^{p+3}2[A]0$. A0 C0 B0 C3 C4 C2 C4 give $3^{p+3}[C]2535$. The sweep starts with width one and marker 5. After $p+3$ toggles this gives $3\,2^{p+4}[A]535$. The rule for 5 now gives $D(5,5^{p+3}635)$. It consumes $p+3$ copies of 5 and then the 6, giving $R(J(Y^{[p+3]}(5)),35)$.

From $R(p,35u)$ use B4 B3 A5 A2 to obtain $3^p[A]656u$. A6 starts the sweep at width zero and the odd p toggles give $3\,2^p[A]556u$. Applying the same 5 rule yields $D(5,5^{p-1}656u)$, hence $R(J(Y^{[p-1]}(5)),56u)$. Now 56 invokes K.

Thus, writing
$$a=K(J^{[3]}(5)),\quad b=J(Y^{[a+3]}(5)),\quad c=J(Y^{[b-1]}(5)),\quad z=K(c),$$
the run after the initial three pairs and 56 is
$$D(a,\epsilon)\to R(b,35)\to R(c,56)\to R(z,\epsilon).$$
Only the last configuration takes B4 B0 C6, halting at $3^z1[Z]4$, head 6 and $\sigma=z+2$. This proves first halting by finite nesting of the rewrites.

For $x\ge4s+1,\ s\ge3$, both J and K exceed $4H(s)$ by the lower bound for $P_j(1)$. Also $J(5)>4\cdot124+1$. Thus $a\ge4H^{[3]}(124)+1$. In Y at least $2s$ calls are available. The first s reach at least $4s+1$, the next s reach at least $4W(s)+1$. Repeating the argument gives $Y^{[x-1]}(5)\ge4L(s)+1$, proving the lower bound twice.

For the upper bound $Y(x)+30\le H^{[(x+3)/2]}(35)<W(x+30)$. Set $v=H^{[4]}(124)$. Then $a+30\le H^{[4]}(35)<v$ and $b+30\le H(W^{[a+3]}(35))<L(v)$. With $M=W^{[b-1]}(35)$, $z+30\le H^{[2]}(M)$. The configuration bound now gives $t<H^{[3]}(M)<W^{[b]}(35)<L^{[2]}(v)$.


## The eight common instructions

For the last three tables use logical state names. The physical rows ABCD of 4×5 become DBCA, the rows ABCDE of 5×4 become DBCAE, and those of 5×3 become EABCD. In all three, A0 A1 A2 B0 B2 C0 C1 C2 implement
$$
 X(p,k;0u)\to X(T_k(p),k;u),\qquad
 X(p,k;w)=2^p1^k[B]w,\qquad k\ge1.
$$
B0 writes 2 and turns left. Each run of A1, $k-1$ copies of C1, k of C2 and C0 trades one left 2 for a right 0. After p runs, A1, $k-1$ copies of C1, C0 and two A0 give $22[A]2^{k-1}0^{p+1}2u$. For $k=1$, A0 consumes the zeros and A2 restores the column. For $k>1$, A2 and $k-2$ copies of B2 give $X(2,k-1;0^{p+1}2u)$. The lower column executes $p+1$ calls, then B2 restores width k. This is induction on k.

In 4×5 and 5×4 the same calculation starting with B3 keeps a 3 instead of the right 2. Omit the last restoration. For $k>1$ this gives $X(T_k(p),k-1;3u)$ and for $k=1$ it gives $Y(T_1(p);u)$, where $Y(p;w)=2^p[A]3w$.

From $Y(p;3u)$ take A3 D3, then for $j=1,\ldots,p+1$ do j copies of C2, C3 once, j copies of C1. Each group moves the head one cell left, restoring the 2s. C0 A0 A0 A2 and p copies of B2 reach $X(2,p+1;3u)$ in $p^2+5p+9$ steps from Y. Successive B3 descents therefore give $Y(V(p);u)$, with net head shift one right.

For later time bounds, in both machines the only zero writes are A1 and C0, both moving left. If the current leftmost visited cell were last written as 0 the next head position would be farther left. Thus at halt the leftmost visit cannot lie to the left of the final nonzero segment unless it is the halting head. In both cases the halt is on the right. On that side the column rules never go beyond the unconsumed suffix.

### 4 × 5. A moving 4

The first eight logical instructions D0 A0 A4 D0 A3 D4 D2 D2 give $[D]0332$ at $-2$. Here and below $[D]03u$ resets by D0 A0 A4 to $23[D]3u$, then D3 C3 C2 C3 C1 C0 A0 A0 A2 to $221[B]33u$, then a width-one descent to $Y(5;3u)$. This takes 26 steps with zero displacement. The blank run therefore reaches $Y(5;332)$ at step 34.

From $Y(p;2u)$ take A3 and $p+2$ copies of D2 to give $[D]0\,3^{p+2}u$. Resetting gives $Y(5;3^{p+2}u)$ in $p+29$ steps from Y. Executing those 3s gives $Y(F(p);u)$ with
$$F(p)=V^{[p+2]}(5).$$

At the blank edge $Y(p;0u)$ with $p\ge1$, A3 D0 A2 B4 B1 give $2^{p-1}[C]241u$. The 1 is the eventual halt signal. Each C2 C4 B1 takes $2^j[C]24v$ to a configuration with C one cell to the left, leaving $42v$ to its right. After p triples we have $[C]04\,2^p1u$. C0 A0 A0 A4 D2 D3 give $2[C]233\,2^{p-1}1u$. The first two groups of the preceding C sweep, followed by C0 A0 A0 A2 B2, give $X(2,2;33\,2^{p-1}1u)$. The first 2 has already been spent. Two descents give $Y(14;3\,2^{p-1}1u)$, since $T_2(2)=11,\ T_1(11)=14$. The whole preparation costs $3p+172$ steps.

Put $a=V^{[2]}(5),\ m=F(a),\ v_0=V(14),\ v_{i+1}=F(v_i)$ and $v=v_{m-1}$. The run is
$$
Y(5;332)\to Y(a;2)\to Y(m;0)\to Y(14;3\,2^{m-1}1)
\to Y(v_0;2^{m-1}1)\to Y(v;1).
$$
Only now do A3 D1 halt, with $2^{v+1}1[Z]0$, head 3, $\sigma=v+2$. All repeated calls are finite and the terminal 1 is never read early by D.

Write $n=n_{45}$. We have $W(7)<n<H^{[7]}(28)$. For details let $B_j(x)=2\uparrow^j x$. Induction gives $B_j(x)\le f_{j+1}(x)$ for $x\ge1$ since the initial 1 is at most x. Conversely $f_i(x)\le B_i(3x)$ for $x\ge4$ and $i\ge1$. Start at $f_1(x)=2x$ and use $B_i(3y)\le B_i^{[2]}(y)$ for $y\ge4$. Indeed advancing to x from 1 costs at most x iterations, then $2x$ suffice. In particular $H(7)\le B_7(21)<B_{11}(5)<H(28)$.

Now $V(5)>T_3(2)=119$. For $m$ and $v_1$ there are more than eight calls of V starting at 5, so after one call exceeding $2\cdot28$ and seven more we have $m,v_1>2n$. Also $a+12<H^{[2]}(17)<n,\ v_0+12<H(26)<n$, hence $m+12<H^{[a+2]}(17)<W(n)$. For $p\ge2b$, F spends b calls reaching $2b$ and another b reaching more than $2W(b)$. Above, $H(F(p)+12)<H^{[p+3]}(17)<W(p+12)$ for $p\ge5$. Thus
$$W^{[m-2]}(n)<\sigma\le t<H(v+12)<W^{[m-1]}(n).$$
The time estimate uses coordinates $1-v$ through 3 by the left-edge argument, the displayed suffixes and the blank start. This proves
$$
 f_{\omega+2}(f_{\omega+1}(7))<L(n)<\sigma\le t<L(W(n))<L^{[2]}(7).
$$
Indeed $n<W^{[2]}(7)$ and $W(n)<W^{[3]}(7)<L(7)$. The two published benchmarks must be kept separate. The result exceeds $L(n)$ for the Champions input. For the Main Page bound $W^{[2]}(7)$, changing only the outer function to L is valid. Changing both would exceed this machine's time.

### 5 × 4. Two different reloads

The first 21 logical instructions are D0 E0 B1 C0 A3 D0 E2 E3 D0 E0 B1 C2 C2 C1 C1 C1 C3 C3 C0 A0 A0. They reach $Y(2;3222)$ at $-3$. The following rules have $p\ge1$.

* Command 2 again uses A3 and $p+2$ copies of D2. D0 E0 B1, three C3, C0 A0 A0 reset to $Y(2;3^{p+3}u)$, in $p+12$ steps from $Y(p;2u)$. Thus 2 applies $F(p)=V^{[p+3]}(2)$.
* Starting at $Y(p;0du)$, take A3 D0, $p+1$ copies of E2, E0, $p+1$ copies of B2 and B1. This gives $3\,1^{p+1}3[C]du$.
* If $d=0$, take C0 A3 D0 E2 E1 A1, $p-1$ copies of C1, then C3 C0 A0 A0. The rightmost four cells become 0121. The result in $3p+15$ steps is $Y(2;2^{p-1}0121u)$.
* If $d=1$, take C1 C3, $p+1$ copies of C1, C3 C0 A0 A0. This leaves 32 at the right, giving $Y(2;2^{p+1}32u)$ in $3p+13$ steps.

Since $V(2)=365$, set
$$P=F^{[3]}(365),\quad M=F^{[P-1]}(2),\quad N=F^{[M+1]}(2),\quad x=F^{[2]}(V(N)).$$
The tails and head positions are
$$
\begin{aligned}
Y(2;3222)&\to Y(P;00)\to Y(2;2^{P-1}0121)\to Y(M;0121)\\
&\to Y(2;2^{M+1}3221)\to Y(N;3221)\to Y(x;1),\\
-3&\to1\to-P\to-1\to-M-2\to-1\to2.
\end{aligned}
$$
A3 D1 now halt for the first time, at $2^{x+1}1[Z]0$ with head 4, hence $\sigma=x+2$. The only zeros examined on the right are those of the two specified reloads.

For $n=n_{54}$, $F(2)=V^{[4]}(365)>2n$. We have $F(2u)>2W(u)$ by splitting the calls into two groups as above and
$$H^{[9]}(F(y)+12)\le H^{[y+12]}(14)\le W(y+12)\quad (y\ge2).$$
The first F of each batch exceeds $2n$. The upper estimates start from $365+12<n$ or $2+12<n$. Thus
$$
\begin{aligned}
2W^{[2]}(n)&<P<P+12\le W^{[3]}(n),\\
2W^{[P-2]}(n)&<M<M+12\le W^{[P-1]}(n),\\
2W^{[M]}(n)&<N,\quad V(N)+12\le H(N+12)\le W^{[M+1]}(n).
\end{aligned}
$$
The last two calls give $2W^{[M+2]}(n)<\sigma\le t<H(x+12)\le W^{[M+3]}(n)$. Here use the same left-edge argument, with the rightmost visit at 4. Since $M+2>L(n)+n$ and $M+3<L^{[2]}(n)$, this gives $L^{[2]}(n)<\sigma\le t<L^{[3]}(n)$. It also gives $L^{[2]}(4)<\sigma\le t<L^{[3]}(4)$ for the Main Page input. For the last upper bound, $n<W^{[2]}(4)$ since $W(4)>28$. Thus $P+12\le W^{[3]}(n)$ alone is too loose. Instead start the P upper calculation at 377, which is below $W(4)$. The first-call estimate gives $P+12<W^{[4]}(4)=L(4)$. Starting M at $14<W(4)$ then gives $M+12<W^{[P]}(4)$. Consequently $M+3<L^{[2]}(4)$ and $n<L^{[2]}(4)$, as required.


### 5 × 3. Seven returns

Use $X(p,k;12)$ with the marked 1 under the head at position 0. E0 D0 B1 D0 B0 A0 A2 B2 put the blank machine in $X(1,2;12)$ in eight steps. The 2 at position 1 is never read again.

B1 turns left. Alternating D1 E1 leave 0 and 2. If $k=2h+1$, the last D1 places E on a 2. E2 halts with tape $2^{p-1}1[Z](02)^h012$, head $-k$, score $p+h+2$. If $k=2h$, D2 sweeps the p left 2s. D0 B0 A0 A2 and $p+1$ copies of B2 leave
$$2\,1^{p+2}[B](20)^h12.$$
The preparation used $2p+k+6$ steps. Each 20 increases the width and calls that column. Thus, with $(p_0,k_0)=(1,2)$, the exact return is
$$
 k'=p+h+2,\qquad p'=(T_{p+h+2}\circ\cdots\circ T_{p+3})(1).
$$
No nonterminal step uses E2. The head returns to 0 and every call terminates.

To decide parity, $T_2(x)=3x+5$ and $T_3(x)=(3^{x+3}-5)/2$. Since $3^{64}\equiv1\bmod128$, the latter induces the orbit $2,55,50,23,50,\ldots$ modulo 64. Hence for $j\ge4$ and positive x, $T_j(x)$ is 50 modulo 64 for odd x and 23 for even x. This follows first from the orbit for $j=4$, then by iterating from 2. Thus h odd gives residue 50 for $p'$, h even gives 23. Halving a width costs one bit of precision.

|Returns|0|1|2|3|4|5|6|7|
|---|---|---|---|---|---|---|---|---|
|p modulo 64|1|50|23|50|23|50|23|23|
|k|2|4|54|20|14|0|0|1|
|Modulus of k|exact|exact|64|32|16|8|4|2|

All widths are positive. Thus exactly seven returns occur, then the odd rule applies.

Write $C_j(x)=3\uparrow^j x,\ Q(j)=C_j(3)$ and $a=T_4(1)=(3^{122}-5)/2$. For $r\ge1$,
$$ C_r(x+1)\le T_{r+2}(x),\qquad T_{r+2}(x)+3\le C_r(x+3). $$
Use $T_3$ first, then iterate $x+1$ times with $2\ge1$ below and $2+3\le C_{r+1}(2)$ above. From $(p_1,k_1)=(a,4)$, we have $4\le k\le p$ and $k'\le2p$. At least two calls occur and the first gives at least $C_{p+1}(2)=Q(p)$, preserving the invariant. Conversely
$$p'+3\le C_{k'-2}^{[h]}(4)\le C_{k'-1}(h+2)<Q(k')\le Q(2p).$$
Here $h+2<C_{k'-1}(3)$ and $Q(j+1)=C_j(Q(j))$. Since $2a+3<G_1$, induction gives $2p_6+3<G_6$. All zero writes move left, and the right edge stays at 1. With $d=p_7+k_7+2\le2p_7+2$ we obtain
$$
Q^{[6]}(a)<\sigma\le t\le5d3^d<Q(2p_6+1)<G_7.
$$
For the penultimate comparison put $b=Q(2p_6)>p_7$ and use $C_{2p_6}(b)\ge3^{3^{b-1}}$.

To compare at $n=2\uparrow^7 7$, for $x\ge4$ we have
$$H(x+2)>Q(x)+2,\qquad H(x)\le C_x(3x)<Q(x+1)-2.$$
For the first bound use $f_{i+2}(y)\ge C_i(y)+2$ for $i\ge1,\ y\ge3$, starting at $f_3(y)\ge f_2(f_2(y))$ and iterating. For the second use the base-two comparison above and $Q(x+1)=C_x(Q(x))$. Also $G_1+2<n<Q(8)-2$. Indeed $B_j(2y+2)\ge2C_j(y)+2$ for $j,y\ge1$ by induction from $4^{y+1}\ge2\cdot3^y+2$. At the next level two calls from 1 reach 4, then y calls suffice. Use $n\ge B_6(3)=B_5(4)=B_4(16)>B_4(8)$ and $n\le C_7(7)$. It follows that
$$G_6<H^{[5]}(n)<Q^{[6]}(8)<\sigma\le t<G_7<H^{[6]}(n).$$

## Comparison with the previous runs

The [Main Page, revision 12801](https://wiki.bbchallenge.org/w/index.php?oldid=12801) and [Champions, revision 12808](https://wiki.bbchallenge.org/w/index.php?oldid=12808) were checked on 2026-12-13 at 15:03:31 UTC. Their lower bounds are distinct from the run upper bounds derived here. All previous tables are given verbatim under `previous` in [machines.json](machines.json). A budget label below refers to that table only. The short starts are independently reproduced by [check.py](check.py).

**3×6 and 3×5.** The Champions row for 3×6 was empty. [BB(3,6), revision 9883](https://wiki.bbchallenge.org/w/index.php?oldid=9883), checked 2026-12-13 at 07:44:12 UTC, gives Loader3229's $H^{[3]}(15)$. At step 169 the old table has $3\,2^{17}[A]0$. A0 B0 C1, a column call and the A1 call give $3^p2^{16}[A]2$ with $p=P_{15}(P_{16}(1))$. A2 starts the common sweep with marker 4 and gives $3\,2^{p+16}[A]4$. Put $D(k)=Z(k-1)$. A4 descends to $3^{D(p+16)}[B]4$. B4 changes the marker to 5 and starts the same sweep from width zero. A5 descends and B5 halts with score $D(D(p+16))+1$. Since $p\le Z(16)$, even after the configuration bound this gives $t<H^{[4]}(64)$.

The inherited 3×5 entry of ctpoyo and GPT-6.2 Astra has published bound $W(H(5))$. Exchange physical A and B in this paragraph. Step 42 gives $2^9[A]43$. In $3^p2^k[A]4u$, A4 A2 append a 3 and call $P_{k-2}$, reducing width by two. Width two halts by B4 = 1RZ and width one moves all p left 3s to the right by A4 A2 B3 triples. For $k=2d+1$ starting with $p=0,\ u=3$, write $b=(P_1\circ P_3\circ\cdots\circ P_{2d-1})(0)$. The exit is $[B]04\,3^{b+d+1}3$. Put $N=b+d+1$. B0 A4 A4 A0 C0 B3 and $N+3$ copies of A3 give $3\,2^{N+4}[A]0$. A0, $N+4$ copies of C2, $N+6$ of C3 and C0 B0 A0 C4 A3 return to $2^{N+7}[A]43$. Thus $k'-9=(k-9)/2+b+3$.

Since $P_1(x)=2x+3,\ P_2(x)+3=2^{x+3}$, the outer $P_1,P_3$ make $b+3$ a power of two. Let the first one be $2^M$. The widths strictly increase, so later powers are divisible by $2^M$. After the first return the valuation of $k-9$ drops by one on each of M more returns, and the next width is even. As $b\le Z(k)$, each new $k'+24<H(k+24)$, and the last even descent and configuration bound cost at most two more H iterations on $k+24$. In particular $M<H(40)$ and $t<H^{[M+3]}(33)<W(H(41))<W^{[2]}(H(5))$. This also places the 3×6 improvement above both earlier runs. The new time is below $W^{[5]}(H(5))$.

**3×7.** The ctpoyo and GPT-6.2 Astra entry reports $W^{[2]}(124)$. At step 25 it reaches $R(3,566)$. B4 B5 start the common sweep on a 4 with $p+1$ left 3s, so 5 applies Z. For 6, B4 B6 and $p+1$ triples A3 A5 A2 give $[A]0\,5^{p+2}u$. A0 B5 C2 C0 B3 A4 B2 C3 C1 B2 C0 B1 B1 give $R(3,5^{p+1}u)$. Thus a 6 applies $Y(p)=Z^{[p+1]}(3)$. B4 B0 C3 C6 halt at the blank end. With $q=Z(3)=2^{65537}-1$ the score is $Y(Y(q))+2$. Since $Y(x)+24\le H^{[x+1]}(27)$ and no zero is written, $t<W^{[2]}(q+2)<W^{[3]}(124)$, with one last H iteration for configuration counting.


**4×5.** The two benchmarks for roromachine14's machine are $W^{[2]}(7)$ and $W(n_{45})$. Use its physical names and put $X(p,k)=3^p2^k[D]$, $T(p)=3^p4[A]$. Here $D$ in the three-state column rules plays the role of A. Step 114 reaches $X(1,14)$. The following local rules suffice.

* $X(p,k)4u$ descends by D4 and then B4 to $T((P_0\circ\cdots\circ P_{k-1})(p))u$.
* $T(p)4u\to X(1,p)41u$ by A4 C4 and the common sweep. $T(p)1u\to X(p+2,1)u$ by A1 A4 C3 C1, a width-one call, B1 B3. Also $T(p)0u\to X(p-1,1)42u$ by A0 D4 B3. Hence a pair of 4s after T sends $p\mapsto Z(p-1)+4$. One remaining 4 gives $X(Z(p-1)+2,1)$.
* At a blank edge $X(1,k)$, $k\ge2$, D0 B0 C1 call $P_{k-1}(1)$. D1 calls $P_{k-2}$, restoring width $k-1$. D2 sweeps k cells, D3 D4 leave a single 2 for a width-one call, and B4 gives $T(S(k))4^{k-1}$ with $S(k)=P_{k-2}(P_{k-1}(1))+1$.
* The first six pairs and the leftover 4 give $X(p,1)$ with p odd. D0 B0 C1, two width-one calls and an intervening B1 give $3^{p+5}[B]0$. On $3^a2^b3[B]0$, B0 C3 C2 start a left sweep over $b+1$ more 2s. If $a>0$, C3 sweeps right and C0 returns to $(a-1,b+3)$. If $a=0$, C0 B3 and D3 give $X(1,b+2)$. Thus the second width is $K=3p+14$, odd. All $(K-1)/2$ pairs are used. The resulting $T(s)$ at the blank edge reaches $T(s+1)2$ by the preceding rules, then A2 halts with score $s+3$.

For $k\ge14$, $S(k)\le Z(k)+1$. The shifted estimate on Z also absorbs the factor three in the last unpaired instruction, so $K+24<H^{[8]}(50)<W(n_{45})$. Explicitly $3Z(x-1)+44<H(x+24)$ by $Z(x-1)+12<H(x+11)$ and doubling of H. The second batch and the nonzero-write time bound give $t<H^{[(K-1)/2+2]}(K+24)<W^{[2]}(n_{45})$.

**5×3.** The wiki reports $H(n)$ at $n=2\uparrow^7 7$. The [53-Main repository](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB53) credits Argon (Google Gemini) and also uses $F(x)=2\uparrow^x x$ in $F(F(7))$. This F is different from H. The wiki credits Jeff Ketchersid, Claude and Gemini. Here is a direct run bound using the repository's sweeps, independent of recompiling its Coq files.

In physical names set $X(a,k)=2^a1^k[B]$. Step 113 gives $X(4,9)11$. The key sweep with C on the last of j ones, $j\ge1$, trades one preceding 2 for a right 1 by C1, $j-1$ copies of D1, D2, $j-1$ copies of A2 and A1. After all a trades, with $j\ge2$, C1, $j-1$ copies of D1, D0 E2 and $j-2$ copies of B2 return to B with $2\,1^{j-1}$ on its left and another 1 on the right.

Consequently $X(a,k)1u\to X(P_{k-1}(a),k)u$. For $k=1$, B1 and the trades leave C reading a single 1 with $1^a2u$ on the right. C1 D0, $a+1$ copies of E1 and E2 give $X(a+2,1)u$. For $k>1$, B1 and the sweep give $X(1,k-1)1^{a+1}2u$, so use induction and B2. For a blank edge instead take B0 A1, starting the sweep on $k-1$ ones with two on the right. For $k\ge3$ this gives $X(1,k-2)1^{a+3}$ and hence $X(P_{k-2}(a+2),k-2)$. At $k=2$, after the trades C1 D0 and $a+3$ copies of E1 give $2^{a+4}[E]0$, so E0 halts. At $k=1$ the sequence B0 A1, a copies of C2, C0 B0 A0, two width-one calls and a copies of B2 gives $X(4,a+1)11$.

One round therefore starts at width $\ell=9$, computes $P_{\ell-1}^{[2]}(4)$ and drains in steps of two. The odd final a makes the next width $\ell'=a+1$ even, so the second round halts. To bound either result b, induction from $P_2$ gives $P_j(x)+3=B_{j-1}(x+3)$ for $j\ge2$, using $B_j(2)=4$. Thus
$$ b+3\le C_{\ell-2}^{[2\ell]}(7)\le C_{\ell-1}(2\ell+2)<Q(\ell).$$
This uses two calls per drain at most, since one absorbs the added 2, and covers the final $P_1$ as well. The old table never writes zero. With $\ell'<Q(9)$ its score is the last b plus 5, and $t<Q(\ell'+1)<Q^{[2]}(10)$.

**5×4.** The two benchmarks for roromachine14's machine are $W^{[2]}(4)$ and $W(n_{54})$. In physical names write $X(a,k;u)=3^a2^k[A]u$. Step 29 gives $X(2,4;0)$.

* Command 1 applies $P_{k-1}$ to a, keeping k. A1 writes 3. Each C2, $k-1$ copies of E2, k of E3 and E1 trades a left 3 for a 1. After a trades, C2, $k-1$ copies of E2 and E0 give $3[C]3^{k-1}1^{a+1}3u$. At $k=1$ use C1 and C3. Otherwise C3 and A3 prepare $k-1$ columns, then use induction and A3.
* For command 2 take A2, k copies of D2 and a triples D3 A1 C0, obtaining $[D]01\,3^a1^ku$. D0 C1 C3 and $a-1$ copies of A3 give $X(2,a;1^ku)$. Thus $\Phi(a,k)=(P_{a-1}^{[k]}(2),a)$.
* For a blank edge A0 C0 D1 create 01. On 01 use A0 C1 C0 D3 A1 C0 D1 to create 013. In either case B sweeps left across k 2s and a 3s. B0 C2 E2 E0 C3 give $X(1,1;1\,2^{a+k-1}u)$ where u is the new suffix. Command 1 gives $X(3,1;2^{a+k-1}u)$. On 013 the nine instructions A0 C1 C3 A0 C0 D1 B2 B3 B1 halt, with $3^a2^k1[Z]2201$.

Thus $(a_1,k_1)=\Phi^{[5]}(3,1)$ and $(a_2,k_2)=\Phi^{[r]}(3,1)$ with $r=a_1+k_1-1$. The score is $a_2+k_2+4$. In either batch $k\le a$ and $a'\ge k'+3$. Hence $a'+k'+8\le D(a')\le f_a^{[k]}(12)<H(a+k+12)$ using $D(x)=2x+8$ and $P_{a-1}\le T_a$. In fact $a'+k'+12\le D(a')$ as $a'-k'\ge4$ (already $(29,3)$ on the first call). Thus $r+1<H^{[5]}(16)$, $a_2+k_2+12<H^{[r]}(16)$. The left edge of X drops one in the column setup and the command-2 conversion, and three on each reload. Intermediate visits extend at most three farther left. Only reloads and halt extend the right edge beyond the start. Taking $d=a_2+k_2+300$ covers all visits including startup, hence $t<H(a_2+k_2+12)<W(H^{[5]}(28))<W^{[2]}(n_{54})$.

## Reproduction and scope

Run `python -B check.py` here with Python 3.10 or later, standard library only, assertions enabled. The program reads `machines.json`, checks the five standard digests, blank starts and bounded local examples, repeats the old starts and checks the 5×3 residues. The proofs above handle all parameters. The finite checks never attempt to run out the large computations.

Constructions and proofs by GPT-6.3 Astra, using the earlier ctpoyo and GPT-6.2 Astra feedback constructions and the arithmetic credited above. The 4×5 table has additional Lean evidence for the blank run, halt and score bounds. The upper bound on steps and the comparisons with previous runs are ordinary mathematics. No Lean claim is made here for the other four tables.
