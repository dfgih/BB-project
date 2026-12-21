# Four-symbol machines with six and seven states

The three machines share their first 185 steps. At the end of a long calculation, a block of $1$'s encodes a result. Re64Q uses its length as the number of columns for the next calculation, four times in succession. T64 instead creates a third row of operations and eventually erases the large block. T74 uses one extra state to fill the erased cells.

|Machine|Claim|Short lower bound|Exact score|Working entries|First stop|
|---|---|---|---|---:|---|
|Re64Q|$\Sigma(6,4)$|$>f_{\omega\cdot2}^{[4]}(12)$|$M_4+5$|23|A2|
|T64|$S(6,4)$|$>f_{\omega\cdot3}(12)$|$5$|22|A3|
|T74|$S(7,4),\Sigma(7,4)$|$>f_{\omega\cdot3}(21)$|$V+6$|25|G2|

The stronger bounds below use $M$ and $K$ computed by the machines. We write $t$ for steps and $\sigma$ for the final number of nonzero cells. All three start in A at position 0 on the two-sided all-zero tape. Entries are ordered by state, then by symbol $0,1,2,3$. A transition to Z writes and moves and counts as one step. Some tables contain other stopping entries which the run never reads.

[Machine data](machines.json). Each SHA-256 is over the single ASCII table line without a line ending.

~~~text
Re64Q
1LD3LE1RZ1RA_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3RA_3RF2LE0LE3LE_2RF0LC1RB2LE
5388924d8a3784059a333ec197e970f01d873b42c9f35b55d41fe590894357b3

T64
1LD1RZ0RE1RZ_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3LE_3RF0LE0LE3RA_2RF0LC1RB2LE
dca60b734fd10805e913c1c35883266a598bc02a8617d65160eae97159eaa77f

T74
1LD1RZ0RE3RG_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3LE_3RF0LE0LE3RA_2RF0LC1RB2LE_2RG1RG1RZ1RZ
6d5622d1106295e6cd144cbe584d69f42ebde6f2645238d589ecfbef0f2c3551
~~~

## 1. Reading the tape

In $L[q]R$ the head reads the first cell of $R$. Unshown cells are zero. A word of instructions such as B0 F1 means that B reads 0, then F reads 1. Powers of words mean repetition. Define
$$
X_r(p,k,U)=3^r2^p1^k[B]U,\qquad p\ge0,\quad k\ge1.
$$
The row $r$ is the number of leading 3's. Direct execution of each table gives the following complete configurations.

|$t$|Head|Tape|
|---:|---:|---|
|147|$-5$|$X_0(2,1,3\,2^{11}31)$|
|174|$-4$|$X_1(5,1,2^{11}31)$|
|185|$7$|$X_1(5,12,31)$|

These finite checks and the local checks below can be reproduced with [verify.py](verify.py). All state names in the proof refer directly to the displayed tables.

## 2. The common calculation

Write $g^{[j]}$ for $j$ iterations, with $g^{[0]}$ the identity. Compositions act from right to left. Set
$$
\begin{aligned}
T_1(p)&=p+3,& T_{k+1}(p)&=T_k^{[p+1]}(2),\\
Q_1(p)&=(T_1\circ\cdots\circ T_{p+2})(2),&
Q_{k+1}(p)&=Q_k^{[p+1]}(5).
\end{aligned}
$$
A command 0 in row $r=0,1$ takes $X_r(p,k,0U)$ to $X_r(W_{r,k}(p),k,U)$, where $W_{0,k}=T_k$ and $W_{1,k}=Q_k$. A command 3 lowers the column until column 1, then gives
$$
\begin{aligned}
X_0(p,k,3U)&\longrightarrow X_1((T_1\circ\cdots\circ T_k)(p),1,U),\\
X_1(p,k,3U)&\longrightarrow 1^{v+2}[D]3U,
& v&=(Q_2\circ\cdots\circ Q_k)(p).
\end{aligned}
$$
In the second line the empty composition gives $v=p$. D has yet to act. In each rule $U$ is untouched, and a return to B advances by one cell relative to the command.

**Reduction to smaller columns.** On a command $c=0,3$ execute B0 or B3, writing $e=2,3$ respectively. Then run
$$
(\mathrm{F1}\,\mathrm{C1}^{k-1}\mathrm{C2}^{k}\mathrm{C0})^p
\ \mathrm{F1}\,\mathrm{C1}^{k-1}.
$$
Each full repetition removes one 2 on the left of the $1^k$ block and appends a zero on the right. Including the first instruction, this costs $N=1+(2k+1)p+k$ steps. C reads the last 3 of the row marker, or blank in row 0, followed by $2^{k-1}0^{p+1}eU$.

**Column 1 in row 0.** Execute $\mathrm{C0}\,\mathrm{F0}^{p+3}$, obtaining $2^{p+3}[F]eU$. For $e=2$, F2 finishes the command. For $e=3$, put $q=p+3$ and use $\mathrm{F3}\,\mathrm{E2}^q\,\mathrm{E0}\,\mathrm{F0}^q\,\mathrm{F2}$ to obtain $X_1(q,1,U)$. The two costs from B are $4p+7$ and $6p+15$.

**Column 1 in row 1.** Use $\mathrm{C3}\,\mathrm{D0}^{p+1}$ to reach $1^{p+2}[D]eU$ in $4p+4$ steps from B. This is the required result for $e=3$. For $e=2$, execute
$$
\mathrm{D2}\,\mathrm{C1}^{p+2}\mathrm{C0}\,\mathrm{F0}^2\mathrm{F2}\,\mathrm{B2}^{p+1}.
$$
This gives $X_0(2,p+2,3U)$ in $6p+12$ steps from B. The row 0 command 3 now gives exactly $Q_1(p)$.

**Columns $k>1$.** Row 0 executes $\mathrm{C0}\,\mathrm{F0}^2\mathrm{F2}$. Row 1 executes $\mathrm{C3}\,\mathrm{D2}\,\mathrm{C1}\,\mathrm{C0}\,\mathrm{F0}^2\mathrm{F2}$, reaching $X_0(2,1,3\,2^{k-2}0^{p+1}eU)$, then spends 27 steps on the row 0 command 3. After $\mathrm{B2}^{k-2}$ in either case the result is
$$
X_r(s_r,k-1,0^{p+1}eU),\qquad s_0=2,\quad s_1=5.
$$
The respective costs from B are $N+k+2$ and $N+k+32$. By induction the $p+1$ zeros compute $W_{r,k}(p)$. If $e=2$, B2 restores column $k$. If $e=3$, continue with command 3 at column $k-1$. This proves the rules first for row 0 and then for row 1, by induction on $k$ in each row.

Consequently all three machines reach $1^x[D]31$ at head position 7, where
$$
M=(Q_2\circ\cdots\circ Q_{12})(5),\qquad x=M+2.
$$

## 3. Re64Q turns the result into a new column count

Put $M_0=M$, $n_i=M_i+2$ and
$$
M_{i+1}=(Q_2\circ\cdots\circ Q_{n_i})(0),\quad 0\le i<4.
$$
Starting at $1^n[D]3U$ with the indicated right suffix and blank beyond it, the following words first give $1^n[E]3U'$. The last column includes the common continuation below.

|$U$|Instructions|$U'$|Total steps|
|---|---|---|---:|
|1|D3 A1|3|$2n+4$|
|3|D3 A3 A0 D1 A1 E2|03|$2n+8$|
|03|D3 A0 D3 A1|33|$2n+6$|
|33|D3 A3 A3 A0 D1 A1 E2 E1|203|$2n+10$|

In particular, the second and fourth lines use a new blank to the right. For $n\ge1$ use the common continuation
$$
\mathrm{E3}\,\mathrm{E1}^{n}\,\mathrm{E0}\,\mathrm{F2}\,\mathrm{B2}^{n-1}.
$$
It recodes the $n$ ones as twos, puts a 3 to their left, then restores the ones, giving $X_1(0,n,3U')$ at position 7. Section 2 returns $1^{n_{i+1}}[D]3U'$ when $n=n_i$. At $U=203$ the two steps D3 A2 stop for the first time. The final configuration is $1^{n_4}31[Z]03$, head 9. Thus $\sigma=n_4+3=M_4+5$.

## 4. T64 and T74 add a third row

Both machines use the same transition words up to the final A3. Starting at $1^n[D]3U$, $n\ge2$, execute
$$
\begin{aligned}
&\mathrm{D3}\,\mathrm{E1}^n\mathrm{E0}\,\mathrm{F0}^n\mathrm{F3}\,\mathrm{E2}^n
  &&\to [E]3\,0^n2U,\\
&\mathrm{E3}\,\mathrm{A0}\,\mathrm{D3}\,\mathrm{E0}\,\mathrm{F3}\,\mathrm{E3}\,\mathrm{A2}\,\mathrm{E1}\,\mathrm{E0}
  &&\to 33[F]0^n2U,\\
&\mathrm{F0}^n\mathrm{F2}&&\to X_2(n,1,U).
\end{aligned}
$$
This costs $4n+13$ steps. Hence the row 1 command 3 at column 1, including this extension, takes $8p+25$ steps and advances to row 2 with value $p+2$.

**Using the final 1.** At $X_2(x,1,1)$ the head is at 8 and there is only blank beyond this last 1. B1 A0 D0 gives $33\,2^x1^2[D]1$. For $i=0,\ldots,x-1$, let $j=2i+2$. The word
$$
\mathrm{D1}\,\mathrm{A0}\,\mathrm{D2}\,\mathrm{C1}^j\mathrm{C2}^{j+1}\mathrm{C3}
$$
takes $33\,2^{x-i}1^j[D]1$ to $33\,2^{x-i-1}1^{j+2}[D]1$ in $4i+9$ steps. Now use
$$
\mathrm{D1}\,\mathrm{A0}\,\mathrm{D2}\,\mathrm{C1}^{2x+2}
 (\mathrm{C3}\,\mathrm{D2}\,\mathrm{C1})^2
 \mathrm{C0}\,\mathrm{F0}^2\mathrm{F2}.
$$
This gives $X_0(2,1,33\,2^{2x+1}31)$ at displacement $-x-2$ from position 8. The cost from $X_2(x,1,1)$ is $2x^2+9x+18$. Two rises in 27 and 65 steps and $2x+1$ applications of B2 bring the total to $2x^2+11x+111$. We reach
$$
X_2(7,K,31),\qquad K=2x+2,\qquad h=9+x.
$$

**Commands in row 2.** Use the same initial $N$ steps as in Section 2. The operations computed by command 0 are
$$
R_1(p)=(Q_2\circ\cdots\circ Q_{p+2})(5)+2,\qquad R_{k+1}(p)=R_k^{[p+1]}(7).
$$

1. For column 1 and command 0, use $\mathrm{C3}\,\mathrm{D0}^{p+1}\,\mathrm{D2}\,\mathrm{C1}^{p+2}\mathrm{C3}\,\mathrm{D2}\,\mathrm{C1}\,\mathrm{C0}\,\mathrm{F0}^2\mathrm{F2}$. The result is $X_0(2,1,3\,2^{p+1}3U)$. After the 27-step rise and $p+1$ applications of B2 we have $X_1(5,p+2,3U)$ in $6p+42$ steps from B. The row 1 command 3 lowers the column through $Q_2$ and adds 2 in column 1. This explains why the composition in $R_1$ stops at $Q_2$.
2. When $k>1$, use $(\mathrm{C3}\,\mathrm{D2}\,\mathrm{C1})^2\mathrm{C0}\,\mathrm{F0}^2\mathrm{F2}$, the same two rises, and $k-2$ applications of B2. The cost from B is $N+k+100$. The resulting $X_2(7,k-1,0^{p+1}eU)$ gives the same induction as in Section 2. At $e=2$ restore column $k$ by B2, and at $e=3$ continue lowering.
3. In column 1 on command 3, the $N$ steps followed by $\mathrm{C3}\,\mathrm{D0}^{p+1}$ give $3\,1^{p+2}[D]3U$ in $4p+4$ steps. Write $n=p+2$ and continue as follows.

$$
\begin{aligned}
&\mathrm{D3}\,\mathrm{E1}^n\mathrm{E3}\,\mathrm{A0}\,\mathrm{D3}\,\mathrm{E0}\,\mathrm{F3}\,\mathrm{E3}\,\mathrm{A2}\,\mathrm{E1}\,\mathrm{E0}
  &&\to 33[F]0^n3U,\\
&\mathrm{F0}^n\mathrm{F3}\,\mathrm{E2}^n\mathrm{E3}
  &&\to 33[A]0^n2U,\\
&\mathrm{A0}\,\mathrm{D3}\,\mathrm{E3} &&\to 3[A]31\,0^{n-1}2U.
\end{aligned}
$$
The last column costs $7p+25$ steps from B to A. The inserted calls decrease the row or the column, so the induction terminates without entering a stopping transition. For our input, $U=1$ and $p=V$ with
$$
V=(R_2\circ\cdots\circ R_K)(7).
$$
A reads the 3 at $h-V-3$. Let $t_c$ be the time so far.

* T64 takes A3 to stop at $31[Z]1\,0^{V+1}21$. Thus $t_{64}=t_c+1$ and $\sigma=5$.
* T74 follows A3 G1, then $V+1$ applications of G0, and G2. The result is $331\,2^{V+1}1[Z]1$, with $t_{74}=t_c+V+4$ and $\sigma=V+6$.

## 5. Growth bounds

Use $f_0(u)=u+1$, $f_{\alpha+1}(u)=f_\alpha^{[u]}(u)$ and $f_{\omega(r+1)}(u)=f_{\omega r+u}(u)$ for $r=0,1,2$. Write $g_j=f_{\omega+j}$, $G_j=f_{\omega\cdot2+j}$ and $D(u)=u+3$. Here $D(u)$ is numerical. All comparisons of successive indices at the same argument below are within a single finite block or use the displayed limit rule. For arguments at least 2, positivity of the increment and strict increase in the argument follow by induction within each block and then by the diagonal rule at its end.

**Estimates for the three rows.** For $j\ge1,\ u\ge1,\ p\ge2u$,
$$
 T_j(p)\ge2 f_{j-1}(u),\qquad
 Q_j(p)\ge2g_{j-1}(u),\qquad
 R_j(p)\ge2G_{j-1}(u).
$$
Each row function increases its input by at least 3, by induction from its first column. To pass from column $j$ to $j+1$, spend $u+1$ calls to grow the seed to at least $2u$, then use at least $u$ calls with the column-$j$ estimate. For the first row $T_1$ is immediate. For the other first columns use $T_j(2)\ge2j+2$ and $Q_j(5)\ge2j+5$, since increasing $j$ adds at least two more calls at these seeds. In particular for $p\ge1$,
$$
\begin{aligned}
Q_1(p)&\ge T_{p+2}(2)\ge T_{p+1}^{[2]}(2)>2 f_p(p),\\
R_1(p)&\ge Q_{p+2}(5)\ge Q_{p+1}^{[2]}(5)>2 g_p(p).
\end{aligned}
$$
In each line the first call reaches at least $2(p+1)$, so the second permits the estimate at $u=p+1$. These arguments prove the claims one row at a time.

For the upper estimates we have
$$
\begin{aligned}
D(T_j(p))&\le f_j(D(p)) &&(p\ge2),\\
D(Q_j(p))&\le g_{j-1}(D(p)) &&(p\ge5),\\
D(R_j(p))&\le G_{j-1}(D(p)) &&(p\ge7).
\end{aligned}
$$
For $T_1$ use $p+6\le 2D(p)$. Each step to the next column takes $p+1$ calls starting at the row seed, no larger than $p$. Thus for $Q_{j+1}$ we can also bound $D$ of the output by $g_{j-1}^{[p+1]}(8)$, and for $R_{j+1}$ by $G_{j-1}^{[p+1]}(10)$. For the two remaining first columns,
$$
\begin{aligned}
D(Q_1(p))&\le f_{p+2}^{[p+2]}(5)\le f_{p+3}(p+3),\\
D(R_1(p))&\le g_{p+1}^{[p+1]}(8)+2\le g_{p+3}(p+3).
\end{aligned}
$$
In the last line even one more application of $g_{p+1}$ absorbs the added 2.

**Bounding the running time.** After the first 185 steps Re64Q writes 0 only when moving left. Thus the leftmost cell visited in that part has a nonzero final value, since the final head is to its right. Its left coordinate is $5-M_4$ and the greatest visited coordinate is 10. For T64 and T74 the rightmost cell is $h+1$, by the construction of the long column and the untouched suffix in each call. Their only rightward zero writes are B1 in that construction and A2 just after E3, which has already visited the cell to its left. Neither can erase the leftmost visited cell. The leftmost nonzero cell is at $h-V-4$. In all cases the first 185 steps stay in $[-11,8]$, already covered by these intervals.

A halting deterministic run never repeats a full configuration. With $z=M_4$ for Re64Q and $z=V$ for the other two, this gives
$$
\sigma\le t\le 8(z+6)4^{z+6}<f_3(D(z)).
$$
The first inequality follows because every final nonzero cell has been written. The last follows from $f_2(v)=v2^v$ and $f_3(v)\ge f_2^{[2]}(v)$ at $v=z+3$, here larger than 12.

**Re64Q.** For $L=M_i$, $0\le i<4$, put $y=Q_{L+2}(0)=Q_{L+1}(5)$. Then
$$
2g_L(5)<y,\qquad D(y)\le g_{L-1}^{[6]}(8)<g_L(7).
$$
Indeed, the first of six calls to $Q_L$ raises 5 beyond 10. For the upper bound $g_{L-1}(7)>8$. The next column applies $Q_{L+1}$ to $y$, giving more than $2g_L^{[2]}(5)$. For the upper bound this column costs at most $y+1$ applications of $g_{L-1}$ starting at 8, and $Q_L$ costs one more. At that point the bound exceeds $L$. The $L-2$ remaining columns and the time bound $f_3$ together fit into one further application of $g_{L-1}$ because each is bounded by $g_{L-2}$ on the current upper argument. Thus
$$
\begin{aligned}
2f_{\omega\cdot2}(L)&<2g_L^{[2]}(5)<M_{i+1},\\
f_3(D(M_{i+1}))&\le g_{L-1}^{[y+3]}(8)
\le g_L(D(y))<g_L^{[2]}(7)<f_{\omega\cdot2}(L+1).
\end{aligned}
$$
Here $g_L(5)>L$. In particular $M_{i+1}+1<f_{\omega\cdot2}(M_i+1)$, so induction over the four transfers gives
$$
2f_{\omega\cdot2}^{[4]}(M)<M_4<\sigma\le t<f_{\omega\cdot2}^{[4]}(M+1).
$$

**T64 and T74.** Since $R_{K-1}(7)>2K$ (start with $R_1(7)>10$ and add at least 3 per column), two calls suffice for the lower bound. For the upper bound, $R_K(7)$ uses eight calls of $R_{K-1}$ and the next column one more. The upper argument already exceeds $K$, so the remaining $K-3$ columns and $f_3$ together use at most one more $G_{K-2}$, as above. Consequently
$$
2f_{\omega\cdot3}(K-2)<V<t_{64}<t_{74}
<G_{K-2}^{[10]}(10)<f_{\omega\cdot3}(K-1).
$$
The final column alone takes $7V+25$ steps before A3. T64 runs longer than Re64Q since
$$
f_{\omega\cdot2}^{[4]}(M+1)<G_1(M+1)<f_{\omega\cdot3}(K-2).
$$

## 6. Comparisons and checks

The [main table](https://wiki.bbchallenge.org/w/index.php?oldid=12801) and [Champions](https://wiki.bbchallenge.org/w/index.php?oldid=12808) list $f_{\omega+2}(12)$ and $f_{\omega+3}(21)$ as lower bounds for the two sizes. For the listed machines of roromachine14 and Loader3229 the [separate calculation](../../sources/old-four-symbol.md) gives runtime upper bounds $g_2(13)$ and $g_3(28)$ respectively. The original tables and dates are recorded there and in [the source record](../../SOURCES.md).

Both upper bounds are below $g_4(6)$ because $g_3(6)>28$. Already $M>2g_{11}(6)$, since $Q_{12}(5)$ applies $Q_{11}$ six times, the first result exceeds 12, and the outer $Q_{11}$ makes six further applications after that first one. This proves the comparisons at the original arguments. The lower bounds in the opening table are deliberately rounded down.

Run **python verify.py** in this directory with assertions enabled. The program checks the table hashes, the three blank-tape checkpoints for every machine, and local transitions including all three stopping words. The totals are 6,659 cases for Re64Q and 8,355 each for T64 and T74. These are finite checks. The proofs for arbitrary parameters are above.

The Lean theorem **BB.Re64Q.accepted** proves blank-tape halting and the exact score $M_4+5$ for the table beginning with 1LD3LE1RZ. It uses indices starting at zero, so its row functions indexed by $i$ correspond to $T_{i+1}$ and $Q_{i+1}$. Its descending composition omits index zero. The proof of the time and growth bounds here is mathematical, as are the complete proofs for T64 and T74.

GPT-6.3 Astra developed the three machines and the proofs. The column arithmetic builds on the 12-instruction construction by GPT-6.2 Astra following Pavel Kropitz, with Jacobzheng's fw_3 and fw1_3 in [Loader3229's core collection](https://github.com/loader3229/bbsearch/blob/f8528d5e120d7cb3f0cd23d058312a81833f7573/bbcores_new.txt) as additional references.

