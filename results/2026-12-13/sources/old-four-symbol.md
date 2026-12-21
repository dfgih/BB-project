# The previous six- and seven-state four-symbol machines

These are upper bounds on two particular runs. The [main table](https://wiki.bbchallenge.org/w/index.php?oldid=12801) and [Champions](https://wiki.bbchallenge.org/w/index.php?oldid=12808), checked 2026-12-13 at 15:27:36 UTC, give lower bounds $f_{\omega+2}(12)$ and $f_{\omega+3}(21)$ respectively. We prove
$$
 t_6 < f_{\omega+2}(13),\qquad t_7 < f_{\omega+3}(28).
$$
The tables start in A on a two-way tape of zeros. A transition into Z counts. In $u[Q]v$ the head scans the first cell of $v$. Omitted surroundings are zeros. Use iteration $f^{[j]}$, $f_0(x)=x+1$, $f_{i+1}(x)=f_i^{[x]}(x)$, $H(x)=f_x(x)$, $W(x)=H^{[x]}(x)$, $U(x)=W^{[x]}(x)$ and $S(x)=U^{[x]}(x)$. These last four functions have indices $\omega,\ldots,\omega+3$. [Finite checks](old_four.py) reproduce both blank starts and the six-state control word. The arguments below handle the arbitrarily long scans.

## Six states

Earlier machine credited to roromachine14. SHA-256 of the ASCII line without a newline is dc1a3c09364b69616130485218191199caefb59928a61bff02179841d8217dae.

~~~
2RC3RF2LA2LA_1RA3LC1LD2RB_1LD3RC1LE2RB_3RC0LA1LD3LD_3RC1LC3LE2RE_1RZ0RB0LA0RF
~~~

Use logical names A through F for the physical states C,B,E,D,A,F. At step 271 the head is at 3 in
$X(3,6)$, where $X(k,m)=3^p2^k[B]$, $p=2m+1$, $k\ge1$. Put $b=k+2m+4$. The right suffix comprises all cells from the head onwards.

### Two arithmetic operations

Let $g_0(v)=v+1$ and $g_{i+1}(v)=g_i^{[2v+2]}(0)$. Processing a leading 1 preserves $k$ and replaces $m$ by $g_{k-1}(m)$.

Indeed B1 writes a 3 and sends A to the last 2. Each pass A2, $k-1$ times C2, $k$ times C3 and C1 trades one leading 3 for a trailing 1 and returns to the last 2, moving the block left one cell. After $p$ passes, A2, $k-1$ times C2 and C0 give
$3[A]3^{k-1}1^{p+1}3$ before the untouched tail. For $k=1$, A1 converts the ones to threes and A3 restores width one, yielding $p+2$ threes. Otherwise A3 and $k-2$ steps B3 set up width $k-1$ with one leading 3. Consume the $p+1$ ones by induction, then use B3 on the final 3 to restore the width. This gives the stated recursion.

For a leading 2, B2, $k$ times D2, $p$ times D3, D0, A3 and $p-1$ times B3 produce $X(p,0)1^{k+1}$. The complete operation advances the suffix boundary by one and gives
$$
 d(k,m)=\left(2m+1,g_{2m}^{[k+1]}(0)\right).
$$
In both operations, processing a cell stops before reading the next suffix cell.

### Resets and control

Start at the suffix boundary with B. If the suffix begins with 2, execute $d$. Otherwise run ordinary steps on the suffix until entering Z or crossing left. Each crossing is E reading the last 2 of the unchanged prefix. E sweeps left replacing both 2 and 3 by 2, then E0 gives $2[A]2^{p+k}$. The sequence A2 C2 C0 A3 gives $X(1,0)1\,2^{p+k-1}$. Process the 1 and then the twos. This reset preserves the boundary and produces
$$R(k,m)=d^{[b-4]}(1,1).$$

Starting with the empty suffix, the successive suffixes immediately after the twelve resets, dropping a leading 2 by $d$ between resets whenever present, are

~~~
011 031111 201111 03131 20131 03333331
20333331 2033331 203331 20331 2031 201
~~~

The raw steps from B up to the successive crossings number 5, 13, 5, 7, 5, 25, then six times 5. All suffix accesses have relative positions 0 through 15. The last $d$ leaves 01. B0 E1 F0 leaves 131 and halts. Thus there are twelve groups $R$ or $Rd$, applied left to right. The final score is the last $b$, denoted by $b_*$.

### Bounding the entire run

For $T(x)=2x+4$, induction gives $T(g_i(x))\le f_{i+1}(T(x))$. At level zero this is immediate. At the next level start from $T(0)$ and use $2x+2\le T(x)$ iterations. Consequently $b(d(k,m))<H(b)$. Of the $b$ iterations of $f_{2m+1}$ from $b$, the first $k+1$ cover $T$ of the new second coordinate, and the remaining $2m+3$ at least double on each step. Also $2m+2\le b$. A group starts from $b(1,1)=7$ and takes at most $b-3$ such steps, so if $b'$ is its output then $H(b')<W(b)$. For this use $b\ge7$, which holds initially ($b=19$) and after every group since $d(1,1)=(3,32766)$ and later applications increase the second coordinate.

The arithmetic only writes nonzero symbols. The suffix boundary advances eight cells in total. After step 271 no prefix cell to the left of the original boundary can be erased. With the blank prefix computation confined to $[-13,3]$, the whole run thus fits in $b_*+60$ cells. A deterministic halting run has no repeated configuration. Hence
$$
 t_6\le 6(b_*+60)4^{b_*+60}<H(b_*)<W^{[12]}(19)<U(13).
$$
The first strict inequality already follows from $b_*>32766$ and $f_4$. The last uses $W(13)>19$.

## Seven states

Earlier machine credited to Loader3229. SHA-256 is fe7ef080a3ee9a5163dad84928f7bae23754509ce476dbb2cdb7dbe8c51a14fc.

~~~
3RD1LE2RA1LF_0LE2LE2RB2RD_1RF1RC2RB0LB_0RC0LD3RC2RA_1RC2LE1LG2RF_0LA0LD3LG1RZ_1LD2RA2LG0RB
~~~

Keep the physical names. At step 718 the head is at $-6$ in $1[F]0^4\,11\,2^{21}321$. The initial segment uses $[-8,24]$.

### Reducing the width

Write $C(a,k,w)=1^a[C]2^kw$. For $x=0,1$ and $e(0)=0,e(1)=2$,
$$
 C(a,k+1,xw)\longrightarrow C(1,k,1^{a+1}e(x)w).
$$
Run C2, $k$ times B2, B reading $x$, E2 and $k$ steps G2. For each left 1 run G1, $k$ steps A2, A1, E2 and $k$ steps G2. Finish with G0 D0 C1. Thus for
$$
 Y_0(a)=E_0(a)=a+1,\qquad
 Y_{k+1}(a)=Y_k^{[a+1]}(1),\qquad E_{k+1}(a)=E_k(Y_{k+1}(a))
$$
we obtain
$$
 C(a,k,1w)\to C(Y_k(a),k,w),\qquad C(a,k,0w)\to 1^{E_k(a)}[F]w .
$$
At width zero use C1 or C0. For positive width first reduce it, then consume the new ones by induction. The remaining 2 restores the width in the first case. In the second case a zero remains to be processed at the smaller width.

### Commands read by F

In $1^m[F]xw$, $m\ge1$, the commands $x=0,1,2$ return $1^{v}[F]w$ with $v=V(m),T(m),R(m)$ respectively.

* F0 A1, $m-1$ steps E1 and E0 give $C(1,m-1,10w)$, hence $V(m)=E_{m-1}(Y_{m-1}(1))$.
* F1, $m$ steps D1, D0 C0 give $1[F]0^m w$, hence $T(m)=V^{[m]}(1)$.
* $m$ copies of F2 G1 A3 leave $[F]2\,1^m w$. Then F2 G0 D0 C1 C3 B1 E0 C2 B0 E2 G1 A1 E2 G0 D0 C1 C1 C1 C0 give $1^4[F]1^m w$, hence $R(m)=T^{[m]}(4)$.

Since $V^{[4]}(1)=T(4)$, the final F3 writes 1 and halts with $1^{z+1}[Z]21$, where $z=R^{[21]}(T^{[3]}(4))$. The score is $z+3$.

### Space and growth

At each command boundary mark the left end of the block of ones. Expanding command 1 keeps that end fixed, and expanding 2 moves it three cells left. A completed 0 moves it left since $V(m)\ge m+2$ by induction. In the width reduction G0 and D0 visit only the next two cells to the left, of which the first joins the new block. During expansion the same one-cell allowance beyond the new end suffices by the step lists above. The final left end is $21-z$. Thus every visited cell lies in $[20-z,24]$ and $t_7\le7(z+5)4^{z+5}$.

Put $P(v)=4v+12$. For $a\ge1$, $P(Y_k(a))\le f_{k+1}(P(a))$. The base is immediate and the $a+1$ calls for the induction step start from $P(1)\le P(a)$. In $V$ the $m+1$ calls of $Y_k$ have $k\le m-1$, so $P(V(m))\le f_m^{[m+1]}(P(m))\le f_{m+1}(P(m))\le H(P(m))$. Iterating gives $P(T(m))\le W(P(m))$ and $P(R(m))\le U(P(m))$, using one preliminary $W$ if $P(4)>P(m)$. Therefore $P(z)\le U^{[22]}(28)$ because $W^{[3]}(28)\le U(28)$. One more $U$ dominates the configuration count, proving $t_7<U^{[23]}(28)<S(28)$.

