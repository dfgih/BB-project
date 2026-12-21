# Three machines with nested feedback

[Physical strings, state maps and hashes](machines.json) · [Finite verifier](verify.py) · [Pass and growth lemmas](../../background/closed-counter-foundations.md)

All three start in physical A at coordinate 0 on an all-zero two-way tape. Count the move into Z in the rectangular machines. The two instruction variants stop immediately on a missing rule. Write $t$ for time and $\sigma$ for the number of nonzero cells at halt. In particular $\sigma\le t$. The table gives final words from coordinate $-1$ and head coordinates. Each $x$ is local to its row and shared with its instruction variant. The exact recursions below determine these integers without simulating a machine.

|Table|Budget|Physical states in logical names|Work rules|Final word|Head|
|---|---|---|---:|---|---:|
|R67-H|6×7|HBCFGE|41|$16\,1^x$|0|
|R76-2|7×6|BACEFGH|41|$12\,1^x$|0|
|R76-2i|BBi 41–47|BACEFGH|41|$52\,1^x$|−1|
|H77-U|7×7|HABCEFG|48|$1^{x+2}$|0|
|H77-Ui|BBi 48|HABCEFG|48|$41\,1^x$|−1|

Use function powers for iteration, $n=10^{10}$ and the shifted Veblen hierarchy in §2 of the linked foundations. Set
$$\Phi_j=\varphi_j(0),\quad G_0(x)=F_{\Phi_x}(x),\quad G_{j+1}(x)=G_j^{x+1}(x),\quad H(x)=G_{x+1}(x),\quad I(x)=H^{x+1}(x).$$
In particular the respective scores exceed
$$G_2(F_{\Phi_5}(n)),\qquad G_2(F_{\Phi_{11}}(n)),\qquad I^{F_{\Phi_3}(n)}(n).$$
We prove sharper two-sided estimates. The estimates include the entire running time on the upper side. Letters in instruction strings denote states, e.g. H6 means reading 6 in H. Each displayed local tape has a blank right tail. Unwritten left context is preserved. A ticket is a symbol or a specified block immediately left of the head. Execute tickets from right to left.

## 1. The common pass

References to §§1–6 below are to the foundations. Encode a nonempty sequence of nonnegative integers starting at 0 by $w$, initially 2, appending $3^{1+\max(0,-d)}2^{1+\max(0,d)}$ for each increment $d$. A pass starts with a fence, then $w3^e1^f$, with H on the last letter before the ones, $e\ge0,f\ge1$. Let $k=e+f$, $S=|w|+k$. At a last vertex of height 0 delete that vertex at unchanged width, using the new trailing threes as fuel. When no vertex remains return to the fence in H with $S$ ones to its right.

Otherwise let $U$ end at the last earlier lower vertex, write $w=Uv2$, and put $J=v32$. The new word including fuel is
$$U(J^\infty)_{<|J|+s}\,1,\qquad s=\min\{i\ge\max(1,k-1):J[i\bmod |J|]=2\}.$$
Indices start at zero. The cutoff skips **all** consecutive closes starting at the test position. This distinction matters when using $P(k)$, the final width for $(0,k-2),e=0,f=1$, $k\ge2$. The single-extra-close rule used in some smaller budgets can end earlier.

Here is the physical correspondence to §3, S57. Use fence 6, except for R76-2 where E0 and G0 replace E6 and G6 and the fence is 0. H3 consumes trailing closes, H2 leaves 2 as a visible erasure. E3 marks a debt by 1. E2 marks a candidate by 4 and sends C over the processed letters 4,5. At debt C1 writes 5 and E returns over the processed letters including the candidate. At failure C2 turns the erasure into 5 and F1 adds 4. G converts the remaining opens of the rise to 4 up to G3, which marks the first close by 1 and sends C. Subsequent sources H5,H4 mark by 1 and send C,F respectively. C1 and C0 add 5, E1 restores 3. F1 adds 4, G1 restores 2. Only F0 seals the queue with a 3. After sealing C3 and F3 only drain, and H3 consumes the seal and trailing closes. At height zero E at the fence starts F, F2 seals at the erasure and G at the fence starts the drain. These are all the pass instructions. The outside routines at H on the fence or H on fuel cannot intervene. In R76-2 the left fence and right blank share 0, read in different sweep states.

Thus the forest descent and width comparison in §1 apply. In particular a longer output prefix can wait for a shorter one, lowering a truncated last ascent as necessary. Width does not decrease while waiting. We use the following consequences of §§1,4–6 and monotonicity of the $G_j$ from §2.
$$
\begin{array}{ll}
P(u)\ge2u,\quad P(3)=7,\quad P\ \text{nondecreasing}&(u\ge2),\\
P(u)<G_0(u-4)&(u\ge7),\\
P(u)>F_{\Phi_{u-5}}(\max(n,u-5))+100 &(u\ge8),\\
P(u)>2G_0(\lfloor u/2\rfloor)+100,\quad
P^{u+1}(3)>2G_1(\lfloor u/2\rfloor)+100 &(u\ge143).
\end{array}
$$
At the arguments used below $G_j(y+1)>2G_j(y)+100$ for $y\ge 3$. For $G_0$, §2 allows descent to $\Phi_y+1$ at $y+1$ and at least two calls to $F_{\Phi_y}$; the second dominates $F_3$. Iteration gives the higher indices.

## 2. R67-H

At step 19 the tape from $-1$ is $31[H]6\,11$, head at 1. Work with $a\,v[H]6\,1^k$, where $a=3$ or 2, $v$ consists of 1 and 5 and $k\ge1$. The following 14-step return replaces $[B]54$ by $[H]6\,11$ at the same head position without reading its left neighbor.
~~~
B5 F4 F0 G4 G6 H4 F3 G1 H3 H2 E6 F2 G6 H3
~~~

**5.** H6 B5 F6 E1, $k-1$ copies of H1 and H0 C0 take $k+5$ moves to leave $6\,23\,2^k5$ with E on the last 2. On turn $i=1,\ldots,k$, E2 changes one 2 to 4. C crosses $i-1$ fours and $i$ fives. C0 adds 5 and E crosses the original $i$ fives and now $i$ fours. This takes $4i+1$ moves. E3 E2 C1 E4 give $[E]6\,45\,4^k5^{k+1}$. For $d=2k+3$, allow $2d+3$ steps for E6, an outward scan, F0, a return scan and G6. The sealed queue takes $\sum_{i=1}^d(2i+1)$ moves. Then $k+2$ copies of H3 give $6\,23\,2^k1^{k+2}$, H on the last 2. The total setup is $6k^2+25k+35$ moves.

Write $W(k)$ for the terminal width of this pass, sequence $(0,k-1)$ and fuel $k+2$. It gives $[H]6\,1^{W(k)}$. Thus $W(1)=6$, $W(2)=9$ by the zero rule and one positive expansion with $s=3$, respectively.

**1.** H6 B1 B6 then $k$ copies of B1 turn $16\,1^k$ into $5^{k+2}$. B0 appends 4 and starts the 14-step return. In $k+18$ moves we get $5^{k+1}[H]6\,11$. Thus a 1 acts by $V(k)=W^{k+1}(2)$. The actual first two boundaries are $3555[H]6\,11$ at step 39 and $355[H]6\,1^9$ at 358.

**3.** H6 B3 C6 leaves 01 with F on the first following 1. Each of $k$ copies of F1 G1 H4 advances the 1 and leaves 2. F0 G1 H3 give $0\,2^{k+1}1$, H on the last 2. H2 E2 C2 F1 G5 G4, $k-1$ copies of G2 and G0 give $2[B]4^k54$. Then apply B4 $k$ times and the 14-step return. These $5k+26$ moves give $2\,1^k[H]6\,11$.

The 3 is consumed once, each 1 generates only finitely many fives and each 5 runs one terminating pass. Hence the exact parameter and score are
$$b=V(2)=W^3(2),\qquad x=V^b(2),\qquad 2[H]6\,1^x\xrightarrow{\mathrm{H6\ B2}}1[Z]6\,1^x,\qquad \sigma=x+2.$$

**Bounds.** The initial width of $W(k)$ is $2k+4$. Thus $P(k+1)\le W(k)$, and $W$ is nondecreasing by waiting for a lower final vertex. For $k\ge5$, §4 gives $(0,k-1)$ at width $2k+5$ in round $k+1$ of $P(k+2)$. Hence $W(k)\le P(k+2)<G_0(k)$. Put $u=W(9)\ge P(10)$. Then $b=W(u)>2u+100$ by §5, and $b-3>F_{\Phi_5}(n)$. For $h\ge143$,
$$2G_1(\lfloor h/2\rfloor)+100<V(h),\qquad P(V(h))<G_1(h).$$
Since $W(2)=9>P(3)=7$ and $W(v)\ge P(v+1)$, $V(h)\ge P^{h+1}(3)$, and $P(V(h))\le W^{h+1}(9)$. The first two V calls give $V(b)=W^{b-2}(b)>2b+100$. This is below $G_1(b-2)$ since one $G_0$ call suffices to exceed $b$. There remain $b-2$ calls to V. Start the lower bound at twice $b-3$, propagating a factor 2 at each call. Start the upper at $b-2$, including the first $G_1$ just used, and charge an extra P at the last V. This proves
$$2G_2(b-3)+100<x,\qquad P(x)<G_2(b-2).$$

## 3. R76-2 and the 41-rule variant

Step 57 gives $533444[H]0\,111$, starting at $-1$, head at 5. Use $5\,v[H]0\,1^k$ with $k\ge3$ and tickets 4,1,3.

**4.** For $k\ge4$ use H0 B4 A2 E1, $k-1$ copies of H1 and H0 B2 A2 E1. The $k+7$ moves give $0\,23\,2^{k-2}3[H]2$. H2 E3 E2 C1 E4 match one close. E2 C4 C5 C2 F0 add a 3. G5 G5 G4 G4 and $k-4$ copies of G2 leave $0\,2[G]3\,4^{k-2}55\,3$. This second part costs $k+10$. Drain $k+1$ letters starting with G3, costing $(k+1)^2+2(k+1)$, and consume three closing threes. In $k^2+6k+23$ steps we have $0\,23\,2^{k-2}111$, H on the last 2. Define $D(k)$ as the terminal width from $(0,k-3)$ with three fuel. Include $D(3)=5$ by a direct 83-step run from $4[H]0\,111$ to $[H]0\,1^5$. Finite runs for $k=4,5$ cost 273 and 2255 and give 9 and 17. Hence at step 2395 the tape is $5334[H]0\,1^{17}$.

**1.** H0 B1 B2 leave A on the first of $k+2$ ones. A1 converts them all to 4. On blank tape A takes 28 moves to $[H]0\,111$ with the head back where it started. Only positions 0 through 3 relative to that start are read. This costs $k+33$ and gives $4^{k+2}[H]0\,111$.

**3.** H0 B3 B2 A3 give $4[B]1^{k+1}$. After $k+1$ copies of B1, the last two ones and $[B]0$ give $44444[H]0\,111$ in 45 moves, reading only positions 0 through 8 from the first of those ones. Thus $k+50$ steps give $4\,1^{k-1}4^5[H]0\,111$. The verifier prints both fixed paths.

The counts of 3,1,4 decrease lexicographically after completing a pass or expanding a ticket. All passes terminate. Use the following local definitions.
$$
\begin{aligned}
V(k)&=D^{k+2}(3),& U&=D^3(3)=D(17),& E&=D^5(3),\\
R(k)&=D(V^{k-1}(E)),& Z&=V^{U-1}(E),& Y&=R(U)=D(Z),\\
x&=R(Y)=D(V^{Y-U}(Z)),& J&=Y-U-2.
\end{aligned}
$$
The three 4 tickets give U, the two 3 tickets give Y and then $x$. In $5[H]0\,1^x$, H0 gives $[B]52\,1^x$. Physical A5 is B5. Its explicit step writes 1 and moves right into Z. Replacing it by a missing rule costs one fewer step. Both scores are $x+2$.

**Bounds.** For $k\ge4$ the initial width $k+3$ and at least $k-3$ positive decreases give $D(k)\ge2k$. Width comparison gives $P(k-1)\le D(k)\le P(k)$, using first the same vertices with one fuel and then waiting from $(0,k-2)$ to $(0,k-3)$ at width at least $k+3$. Thus D is nondecreasing. For $h\ge143$,
$$2G_1(\lfloor h/2\rfloor)+100<V(h)<G_1(h).$$
Start at $D(3)=5$. For the lower estimate double $\lceil h/2\rceil$ times to exceed $2h+100$. Each remaining D on an argument $v$ at least twice the comparison input plus 100 uses $P(v-1)>2G_0(\lfloor(v-1)/2\rfloor)+100$. For the upper estimate there are $h+1$ calls after reaching 5. If $h\ge P^2(5)$, then
$$P(D(V(h)))\le P^{h+1}(P^2(5))<G_1(h).$$

We have $U\ge P(16)>F_{\Phi_{11}}(n)+100$, $Z\ge E\ge4U$ and $Y\ge2Z$, so $J>Z$. Since $D^{Z-1}(3)>Z$, $V(Z)\ge D^3(Z)\ge4Y>2J+100$. Apply the lower estimate to the remaining $J+1$ calls to V. For the upper estimate start from $J+1>Z$ and count all $J+2$ calls. The last input exceeds $P^2(5)$ because $Z\ge D(U)\ge P(U-1)$ and $U-1>P(5)$. This proves
$$2G_2(J)+100<x,\qquad P(x)<G_2(J+1).$$

## 4. H77-U and the 48-rule variant

Stable words end in $[H]6\,1^k$, $k\ge0$. H0 C0 E5 E0 A5 A5 A0 G0 B4 B0 B6 A3 G6 give $4066[H]6$ from $-1$ in 13 steps. The internal 0 is significant. At step 26 the tape is $40622[H]6$.

**Base task 3.** Put $T(k)=P(k+1)$ for $k\ge1$. H6 A3 G1 give $62[H]1^k$. With $k=0$ a fixed 54-step path from $62[H]0$ leaves $[H]6\,1^5$ without reading to the left. Otherwise H1, $k-1$ copies of A1, A0 and $k-1$ copies of G2 give $62[G]3\,4^k$ after $2k+3$ steps in all. G3, $k$ copies of C4, C0, $k$ copies of E4 and E1 append 5 in $2k+3$ more. Next, with $i=k,k-1,\ldots,1$, use
$$\mathrm{H4}\;\mathrm{F4}^{i-1}\;\mathrm{F5}\;(\mathrm{F0}\text{ or }\mathrm{F3})\;\mathrm{G5}\;\mathrm{G4}^{i-1}\;\mathrm{G1}.$$
Only the first turn uses F0. Each takes $2i+3$ moves. H5 C3 E1 H3 H3 finish. In $k^2+8k+11$ moves the machine reaches $6\,23\,2^k11$, H at the last 2. At $k=1$ this is a pass deleting two zero roots. For $k\ge2$ the positive first round sees the same cutoff for fuel 2 as for fuel 1. Thus the output map is
$$B(0)=B(1)=5,\qquad B(k)=T(k)\quad(k\ge2).$$

**Tasks of depth $j\ge1$.** The explicit form is $3\,2^j$. The implicit form is $2^j$ directly after a 6 which stays in place. In both cases H6 A2 change the last 26 to 21. B1 changes all $k+1$ ones to fives, B0 writes 6, then $k+1$ copies of B5 restore the ones. B2 marks the last 2 by 5 and goes left into G. Then $j-1$ copies of G2 leave $4^{j-1}5$. For the explicit form G3 initiates the first close copy. For the implicit form G6 leaves 6 and hands the queue to H.

Write $p=3\,2^{j-1}3$ in the first case and $p=2^{j-1}3$ in the second. Let $d=|p|$. The initial G3 acts like H5. H4 and H5 mark by 1, send F and C across $d-1$ processed letters, append 4 and 5 respectively on a 1, and G1 and E1 restore 2 and 3. Thus each of $k+1$ fuel cells maintains a separation of $d$ and costs $2d+1$ steps. At the new right 6, C6 and F6 return without appending. Draining costs $d^2+2d$. This prints $(p^\infty)_{<d+k+1}[H]6$. Total time is
$$2k+5+j+[d=j]+(k+1)(2d+1)+d^2+2d.$$

Denote explicit and implicit values by $U_j,D_j$. Put $U_0=B,D_0(k)=k$, $E_0=0$, $E_r=U_{r-1}(0)$ for $r>0$. The rightmost incomplete period acts first. In the implicit case leave $j-1$ initial twos and parse the following $k+2$ letters as a prefix of $(3\,2^{j-1})^\infty$. Hence
$$
\begin{aligned}
U_j(k)&=(U_{j-1}\circ B)^{1+\lfloor(k+1)/(j+1)\rfloor}(E_{(k+1)\bmod(j+1)}),\\
D_j(k)&=D_{j-1}\left(U_{j-1}^{\lfloor(k+2)/j\rfloor}(E_{(k+2)\bmod j})\right),\\
U_1(k)&=T^{k+2}(5),\qquad D_1(k)=T^{k+1}(5).
\end{aligned}
$$
Every expansion gives finitely many strictly shallower tasks. This proves termination by induction on depth.

**Groups of sixes.** For a 6 ticket use H6 A6, leaving 31 in place of 66. Repeat the B1, B0, B5 sweeps above but use B3 to mark the left 3 by 4 and go left into G. If another 6 precedes it, G6 starts a period of one open. This leaves $6\,2^{k+2}[H]6$ in $5k+13$ moves. If a 3 precedes it, G3 starts period 32 and we get its first $k+3$ letters followed by $[H]6$ in $7k+19$ moves. Thus the nonfinal and final tickets of a group act by
$$J(k)=D_{k+2}(0),\qquad L(k)=U_1^{\lfloor(k+3)/2\rfloor}\big(5((k+3)\bmod2)\big).$$

**5.** H6 A5, $k+1$ copies of A1, A0, $k+1$ copies of G2, G0, $k+2$ copies of B4 and B0 give $3\,6^{k+1}[B]66$. B6 A6 B6 A3 G6 finish in $3k+14$ steps in all. The result is $3\,6^{k+2}[H]6$ with empty fuel. Thus
$$K(k)=L(J^{k+1}(0)).$$

**06.** From $06[H]6\,1^k$ use H6 A6, $k+1$ copies of B1, B0, $k+1$ copies of B5 and B3 to reach $[G]04\,1^{k+1}6$. G0 B4, $k+1$ copies of B1 and B6 give $36\,5^k[A]56$. The following 32 steps replace $[A]56$ with $36[H]6\,111$ without touching the left neighbor.
~~~
A5 A6 B0 B3 G0 B4 B6 A6 B6 A3 G6
H0 C0 E5 E6 F5 F5 F0 G5 G5 G6
H5 C5 C3 E5 E1 H5 C3 E1 H3 H3 H3
~~~
Total $3k+42$ moves. The two copies of 36 each act by L. Only after the first J in $4066[H]6$ finishes is this 06 read. Its actual input and the final output are
$$
\begin{aligned}
R&=J(0)=D_2(0)=D_1(U_1(0))=T^{T^2(5)+1}(5),\\
a&=L(3)=U_1^3(0),\qquad x=L(K^R(a)).
\end{aligned}
$$
All groups are finite, each nested level finishes before the next ticket at the enclosing level, and the 06 operation occurs once. At $4[H]6\,1^x$, H6 leaves $[A]41\,1^x$ where logical A4 is physical B4. The missing-rule version stops here. The explicit version writes 1, moves right and halts one step later. Both have score $x+2$.

## 5. Bounds for H77-U

Write $M=\max(143,P(6))$. For each $j\ge1$ we claim
$$
\begin{aligned}
0\le k\le y,\ y\ge M&\ \Longrightarrow\ \max(U_j(k),D_j(k))\le G_j(y),\\
k\ge8(j+1)y,\ y\ge143&\ \Longrightarrow\ \min(U_j(k),D_j(k))>8(j+1)G_j(y).
\end{aligned}
$$

For the first line $B(k)\le G_0(y)$, and $U_1(k)=T^{k+1}(P(6))$ with $T(y)<G_0(y)$. This also bounds $D_1(k)$. For $j\ge2$ the remainder costs at most one lower-level call. Count at most $1+2(1+\lfloor(y+1)/(j+1)\rfloor)$ calls in $U_j$, and $2+\lfloor(y+2)/j\rfloor$ in $D_j$. Both are at most $y+1$. Apply the previous upper bound with its input updated after each call.

For the second line $B(v)\ge2(v+1)$. At depth one, $D_1(2y)\ge P^{2y+1}(3)>2G_1(y)+100$ and the extra $k-2y$ applications of T more than supply the factor 16. We have $U_j(v)\ge2v+2j+2$ also for $j=0$. Indeed $E_r\ge2r$ by induction, and each complete explicit period raises the value by at least $2j+2$ using $U_{j-1}\circ B$. The explicit length is $v+j+2$. Similarly the input passed to $D_{j-1}$ in $D_j(v)$ is at least $2(v+2)$, since each full block of length j adds at least $2j$ and the remainder gives twice its length.

For $j\ge2$ both recursions have at least $8y$ full blocks. The first $6y$ add at least $2j$ each and reach $8jy$. Apply the lower induction hypothesis $y+1$ times, maintaining the factor $8j$, to exceed $8jG_j(y)$. One remaining block doubles this. The other operations only increase it.

Hence for $v\ge\max(286,M,U_1(0))$,
$$H(\lfloor v/2\rfloor)<J(v)\le H(v),\qquad 2v\le L(v)\le G_2(v).$$
For the lower J bound descend from $D_{v+2}(0)$ to depth $j=1+\lfloor v/2\rfloor$, now with input at least $2^{v+2-j}>8(j+1)v$. The floor is at least 143. For the upper use $J(v)=D_{v+1}(U_1(0))$. The bounds for L follow by doubling and at most $v+1$ first-level calls.

Put $c_i=J^i(0)$. Then $U_1(0)=T^2(5)\ge P(8)>F_{\Phi_3}(n)+100$. Also $c_1=R=D_1(U_1(0))$ exceeds the threshold above. Since $U_1^2(0)=T(R)$, we have $a>2R+2$. The upper estimate at depth one gives $a\le G_1^3(M)<G_2(143)$ using $M<G_0(143)$ from $P(6)\le P(7)<G_0(3)$. Thus $c_2>H(\lfloor R/2\rfloor)>2a+2$.

On this tail $J(v)>2v$. If $v\ge2y+2$ with $y\ge143$, the lower estimate also gives $J(v)>H(y+1)>2H(y)+2$. After $c_2$ there are $a-1$ more J calls in $K(a)$, giving $K(a)>2I(a-2)+2$. For $k\ge2y+2$, $y\ge143$, $c_{k-y}\ge c_{y+2}>2y+2$. The remaining $y+1$ calls give $K(k)>2I(y)+2$. Applying this through the $R$ high tickets and the final L yields the lower side of
$$2I^R(a-2)+2<x,\qquad P(x)<I^R(a-1).$$

For the upper side take $k\ge a$. Let $v=c_k\le H^{k-1}(R)<H^{k-1}(k-1)$. Since $J(v)\le H(v)$, two calls of $G_{v+1}$ at $v+1$ already exceed $G_3(J(v))$. Thus
$$K(k)<G_3(J(v))<H(v+1)\le I(k-1).$$
At the last input $k=K^{R-1}(a)$, $x=L(L(J(v)))\le G_2^2(J(v))$, so even $P(x)<G_3(J(v))$. This pays for both final groups and one extra P while iterating the upper estimate.

## 6. Time and comparisons

**Tape bound.** Start at the first displayed blank-tape boundary of each proof. The left end is fixed at $-1$. At each stable word count through the fence and its ones, even for a zero fence. Between completed operations the right endpoint never retreats. For R67-H, W gains at least one and each generator replaces at least as many cells as it consumes. For R76-2 use $D(3)=5$, $D(k)\ge2k$ for $k\ge4$ and the two printing formulas. For H77-U use $B(k)\ge2(k+1)$ and the expansion lengths in section 4 above, counting the preserved 6 in implicit tasks. This covers the intermediate stable words with freshly printed tickets. At halt the right endpoint is $x$.

Within a pass the width only increases or stays fixed. Scans stop at the erasure, the next target or the seal. Closes appended after fuel runs out survive to the new word and the seal takes the last fuel position. Setup scans go to a specified marker or the first blank. The longest queue in the 5 setup of R67-H is $2k+3$, within width $2k+4$. The other two variable pass setups queue at most $k+1$ letters, also within the new width. In ticket printing the last B0 or right fence bounds the scans. Fixed local paths have at most 83 steps each, including the small 4 case in R76-2. They start within one cell of a counted interval and their endpoints are as specified. Allowing 100 cells beyond the final interval suffices.

A deterministic halting run cannot repeat a configuration. With at most seven states and seven symbols and the initial 57 moves allowed separately,
$$x<\sigma=x+2\le t\le57+7(x+102)7^{x+102}<P(x).$$
Indeed $x>n$, so for $u=\lfloor x/2\rfloor$ we have $G_0(u)\ge F_3(u)>2^{(u+1)2^{u+1}-1}$ by §4. Apply §6 to P. Thus the upper bounds $G_2(b-2),G_2(J+1),I^R(a-1)$ cover the full times. The opening lower bounds use $b-3>F_{\Phi_5}(n)$, $J>Z\ge4U$ with $U>F_{\Phi_{11}}(n)$, and $R>F_{\Phi_3}(n),a-2>n$.

**Choice at shared budgets.** Use $b,W$ from section 2, $U,D,E,V,Z,Y,J$ from section 3. We have
$b=W(W(9))\le P(P(11)+2),\qquad U\ge P(16)>F_{\Phi_{11}}(n)>P(11)+3.$
The last inequality follows by descent to $\Phi_7+1$ at $n$ and $P(11)<G_0(7)$. Thus $J>Z\ge D(U)\ge P(U-1)\ge b$. The 41-rule version of R76-2 scores more than the entire time of R67-H. Also $U\le P(17)<G_0(13)$ and $E=D^2(U)<G_1(U)$, so $Z<G_1^U(U)<G_2(U)$, $J+1\le Y<G_0(G_2(U))<G_2^3(143)$. Here $U<G_2(143)$. Hence the time of R76-2 is below $G_2^4(143)<G_3(143)$, which the score of H77-Ui exceeds already by its opening lower bound.

**Earlier machines.** The [main table](https://wiki.bbchallenge.org/w/index.php?oldid=12801), [Champions](https://wiki.bbchallenge.org/w/index.php?oldid=12808) and [instruction table](https://wiki.bbchallenge.org/w/index.php?oldid=12758) were checked on 2026-12-13 at 15:03:31 UTC. To record the printed bounds put $C(z)=f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(z))$. The 6×7 and 7×7 rows report $>C(3)$ and $>C(4)$ respectively. The 41- and 43-rule rows report $>C(3)$ for both. We retain those inputs. The strict comparisons use actual running times, without identifying Buchholz fundamental sequences with the shifted sequences of §2.

The data include the older strings. By the [feedback proof](../../background/closed-counter-foundations.md), §6 and its opening bounds, with $q=(P(8)-1)/2$,
$$t_{\mathrm{D67}}<G_1(q-2),\qquad t_{\mathrm{D7}}<G_1(P(9)-4).$$
These cover the previous 6×7 and 7×7 machines and the 41- and 43-rule tables. Even $G_1^2(P(9))<G_2(P(9))$. R67-H has $b-3>P(9)$ since $u\ge P(10)$ and $b>2u+100$. R76-2 has $J>Z\ge4P(16)$. H77-U has $U_1(0)=P(P(6)+1)\ge P(9)$, hence $a-2>P(9)$ and $I(a-2)>G_2(P(9))$. Each new score exceeds both old full times. The 41-rule machine is also a witness for budgets 42 through 47. The 48-rule variant uses H77-U.

For 7×6 this snapshot has no separate table. The historical [W76 entry](https://wiki.bbchallenge.org/w/index.php?oldid=12701) by Loader3229 after maxilism, checked 2026-12-12 at 04:51:25 UTC, printed $>f_{\varepsilon_0}^2(f_{\omega^{\omega^{\omega+2}+1}}(10\uparrow\uparrow9))$. Its [four-pass proof](../../background/closed-counter-baselines.md) and the T66 bound give
$$t_{\mathrm{W76}}< F_{\Phi_1}^{4}(2^{20})<F_{\Phi_{15}}(n)<\sigma_{\mathrm{T66}}\le t_{\mathrm{T66}}<G_0(16)<G_2(P(9)).$$
Here §2 permits descent to $\Phi_1+1$ at $n$. T66 fits by adding an unused state. Thus R76-2 improves on both actual machines.

**Verification and credits.** From the package root run `python -B families/higher/verify.py`. The checks cover hashes, blank starts, short paths, 4092 rounds per explicit table, bounded ticket and task expansions and both halt conventions. General termination, recursive values and growth estimates are mathematical arguments. No Lean verification is claimed. Constructions, proofs and independent checks by GPT-6.3 Astra, extending S57. Diagonal copying adapts [maxilism's NO-S1](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-ulprss-32-39-milestones/PROOF.md) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The rank and stack arguments build on [hzyhhzy, §§3–6](https://github.com/hzyhhzy/busy-beaver-results/blob/f3f23293802694de374fb91fcd3a6323e4512410/bb24-27-30/README.zh-CN.md).
