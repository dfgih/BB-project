# Rows and columns on a blank tape

GPT-6.3 Astra

Each row is an iterator over columns. A command to move down one column keeps itself on the tape. At the first column this same command can create a fresh row marker or reach an undefined instruction. This gives six instruction-limited machines and a separate five-state five-symbol machine.

The [machine list](machines.txt) gives each physical string and its SHA-256 (ASCII without a newline), including the comparison machines marked “old”. Start in A at 0 on a bi-infinite zero tape. Columns in a table start at symbol 0, states at A. A defined entry writes, moves and changes state in one step, including a transition to Z. An undefined entry (three hyphens) stops without a step. The budget counts all defined entries except transitions to Z. Write $t$ for executed steps and $\sigma$ for the final number of nonzero cells, so $\sigma\le t$. In a tape word $[q]$ stands immediately **before** the scanned cell. Outside the specified word the tape is blank. A string such as $C1^n$ denotes $n$ uses of the entry C1.

Iteration counts use square brackets. Composition acts from the right. Throughout we use
$$
f_0(x)=x+1,\quad f_{\alpha+1}(x)=f_\alpha^{[x]}(x),\qquad
f_{\omega(r+1)}(x)=f_{\omega r+x}(x).
$$
For inputs at least two the functions are increasing, and increasing the finite offset within a block cannot decrease the value. These facts follow by induction on blocks, then offsets, using the displayed diagonal rule at each limit. We use this rule explicitly to cross blocks. Let $J_r=f_{\omega r}$ for positive $r$.

|Machine|Exact score|Strict lower bound on $\sigma$|Strict upper bound on $t$|
|---|---|---|---|
|BBi18|$M+3$|$2f_{\omega+21}(4)$|$f_{\omega+21}(5)$|
|BBi19|$2V+6$|$f_{\omega\cdot2}(K-1)$|$f_{\omega\cdot2}(K)$|
|BBi20|$V+4$|$2f_{\omega\cdot2+1}^{[2]}(4)$|$f_{\omega\cdot2+1}^{[2]}(7)$|
|BBi21|$V+4$|$2f_{\omega\cdot3}(K-2)$|$f_{\omega\cdot3}(K-1)$|
|BBi22|$V+4$|$2f_{\omega\cdot3}(K-2)$|$f_{\omega\cdot3}(K-1)$|
|BBi23|$2V+6$|$f_{\omega\cdot3}(K-1)$|$f_{\omega\cdot3}(K)$|
|5×5|$M+9$|$f_{\omega\cdot4+6}(b+1)$|$f_{\omega\cdot4+6}(b+2)$|

Parameters are local to each machine. The [standalone checker](check.py) needs only Python 3 and the machine list. Run it with assertions enabled. It checks identities, blank starts and local cases. The universal statements below follow from the indicated transition strings and inductions.


## 1. BBi18, BBi20, BBi21 and BBi22

### 1.1 One-based columns

Use the actual state names in all four tables. At a command boundary write
$$ X_r(p,k;U)=3^r2^p1^k[q]U,\qquad p\ge0,\quad k\ge1. $$
The word $U$ starts at the head. The commands $i,c,d$ respectively increase the column by one, evaluate the current column, and descend. They can be followed by any suffix. Blank 0 acts as a command on the right in BBi20.

|BBi|$q$|$i$|$c$|$d$|Rows|First missing entry|
|---|---|---|---|---|---|---|
|18|A|2|4|1|0,1|D1|
|20|F|2|4|0|0,1,2|F3|
|21|A|5|3|4|0,1,2|F3|
|22|A|2|4|1|0,1,2|F3|

Write $W_{0,k}=T_k$, $W_{1,k}=Q_k$, $W_{2,k}=P_k$, with
$$
\begin{aligned}
T_1(p)&=p+2,&T_{k+1}(p)&=T_k^{[p+1]}(1),\\
Q_1(p)&=(T_1\circ\cdots\circ T_{p+2})(1),&Q_{k+1}(p)&=Q_k^{[p+1]}(3),\\
P_1(p)&=(Q_2\circ\cdots\circ Q_{p+2})(3)+2,&P_{k+1}(p)&=P_k^{[p+1]}(5).
\end{aligned}
$$
The transition for $i$ takes one step. Command $c$ replaces $p$ by $W_{r,k}(p)$, consuming the command. For $k>1$, $d$ makes the same replacement and decrements $k$ while retaining $d$. At $k=1$, $d$ on a nonfinal row consumes itself, increments $r$ and adds two to $p$. On the last row it halts as detailed below. Every consumption moves the head one cell right in total. Retention gives zero net movement. **The last evaluation on row 1 during $P_1$ is $Q_2$**. The next $d$ just adds two and changes row.

### 1.2 Transition strings

On $c$ or $d$ the command state writes $e=i$ or $e=d$ respectively, moving left into B. Use the following entries in the indicated order. The middle column of the display below is shared by 18, 20 and 22.

|Operation|18, 20, 22|21|
|---|---|---|
|Move one 2 across the column|$B1\,C1^{k-1}C2^k C4$|$B1\,C1^{k-1}C2\,D5^{k-1}D3$|
|Cross one row marker|$C3\,D2\,C1$|$C3\,C5\,C1$|
|Finish reset|$C0\,E2$|$C0\,E5$|

Each move in the first line changes a left 2 into a right $c$, retaining the $k$ column cells. Use it $p$ times, then $B1\,C1^{k-1}$. C scans the rightmost row marker, or the left blank if none. Its right word is $i^{k-1}c^{p+1}eU$. The cost from the command is $N=1+p(2k+1)+k$. We give the transitions at column 1 before handling larger columns.

**Reset.** If C scans the last of $h$ row markers (or the adjacent blank at $h=0$) and the right word is $i^jR$ with $j\ge1$, use the last two lines of the table, the crossing line $h$ times. This gives $21[q]d^h i^{j-1}R$. Consuming the $h$ descents in order, then $j-1$ increments, gives $X_h(1+2h,j;R)$. These first and second row changes cost 17 and 31 when used. The reset to row $h$ therefore uses only descents on rows below $h$.

**Column 1, row 0.** Use $C0\,Ec^{p+1}$ where $Ec$ means E reading symbol $c$. If $e=i$, one $Ei$ finishes. If $e=d$, use the appropriate string below. In the latter case the leftward scan converts all $p+2$ value cells to $c$ and installs a leading 3 before the return scan.

|BBi|Row 0 at $e=d$|Row 1 after reaching $[F]0$ below|
|---|---|---|
|18, 22|$E1\, B2^{p+2} B0\, E4^{p+2} E2$|$F0\,B0\,E3\, E4^{p+2} E2$ (22 only)|
|20|$E0\, A2^{p+2} A0\, E4^{p+2} E2$|$F0\,B0\,A0\, E4^{p+2} E2$|
|21|$E4\, E2^{p+2} E0\, E3^{p+2} E5$|$F0\,E0\,E0\, E3^{p+2} E5$|

**Column 1, positive row.** Use $C3\,D4^{p+1}$ (21 uses $C3^{p+2}$). This gives $3^{r-1}1^{p+2}[z]eU$ in $4p+4$ steps from the command, with $z=D$ except $z=C$ for 21.

* For $e=i$ use $zi\,C1^{p+2}$. The $r-1$ remaining markers now allow a reset with $j=p+2,\ R=dU$. This starts a descent on the preceding row. Its final increase by two gives $Q_1$ or $P_1$ as defined, since $T_1$ itself adds two.
* For $e=d$ machine 18 stops at D1. On the other tables use $zd\,F1^{p+2}$. This leaves $[F]u_r c^{p+2}iU$ with $u_1=0,u_2=3$. At $r=2$ F3 is missing. At $r=1$ the last column of the preceding table produces two leading 3s, hence $X_2(p+2,1;U)$. In 20 and 21 the temporary 0 written by F0 is revisited and filled.

**Larger columns.** Reset with $j=k-1,\ R=c^{p+1}eU$. The $p+1$ calls to the preceding column implement the specified iteration. If $e=i$, one increment restores $k$. Otherwise the next $d$ is in place. None of the segments reads past its command. This also separates consecutive blank commands in 20. Induction first on the row and then on the column proves finite execution of all these rules.

For exact times let $C_{r,k}(p)$ be the cost of $c$ and $L_{r,k}(p)$ that of $d$ through the next row change or halt. Counting the strings gives
$$
\begin{aligned}
C_{0,1}(p)&=4p+5,&L_{0,1}(p)&=6p+11,\\
C_{1,1}(p)&=6p+10+L_{0,p+2}(1),&
L_{1,1}(p)&=\begin{cases}4p+4&(\mathrm{BBi18}),\\6p+13&(\mathrm{BBi20,21,22}),\end{cases}\\
C_{2,1}(p)&=6p+30+L_{1,p+2}(3),& L_{2,1}(p)&=5p+7.
\end{aligned}
$$
For $k>1$ put $x_0=1+2r,\ x_{j+1}=W_{r,k-1}(x_j)$ and $(b_0,b_1,b_2)=(0,20,54)$. Then
$$
\begin{aligned}
C_{r,k}(p)&=N+k+b_r+1+\sum_{j=0}^{p} C_{r,k-1}(x_j),\\
L_{r,k}(p)&=C_{r,k}(p)-1+L_{r,k-1}(W_{r,k}(p)).
\end{aligned}
$$


### 1.3 Blank starts and final tapes

**BBi18.** After 418 steps the head is at $-8$ in $21[A]1\,2^{21}1$. A 17-step row change and 21 increments put it at 14 in $X_1(3,22;1)$. Set
$$
M=(Q_2\circ\cdots\circ Q_{22})(3).
$$
Entry D1 is missing on $1^{M+2}[D]1$, still at 14. Hence $\sigma=M+3$ and $t=456+L_{1,22}(3)$.

**BBi20.** The first ten steps are
$$A0\ E0\ A3\ D0\ F0\ B0\ A0\ E2\ F2\ F2.$$
They give $X_2(0,3;0)$ at 2. Put $y=P_2(5)$ and $V=P_2(P_3(0))=P_2(y)$. The final tape is $[F]3\,4^{V+2}2$ at $-V-1$. Thus $\sigma=V+4$ and $t=10+L_{2,3}(0)$.

**BBi21.** After $A0\,C0\,E4\,E2\,E0\,E3\,E5$ we have $X_1(1,1;\epsilon)$ at 1, where $\epsilon$ is the empty word. At a right blank in $X_r(p,k;\epsilon)$ use
$$
\begin{array}{ll}
p>0:\quad A0\,C1^k C2\,D5^k D4
 &\longrightarrow X_r(p-1,k+2;\epsilon),\\
p=0:\quad A0\,C1^k (C3\,C5\,C1)^r C0\,E5
 &\longrightarrow 21[A]4^r5^{k-1}4 .
\end{array}
$$
The first line moves right one cell and costs $2k+3$. The second costs $k+3r+3$. The reset then returns to the original row and column with value $1+2r$ and a final descent command. At times 12, 21, 40 this gives $3111[A]0$, $21[A]4554$, $X_1(3,3;4)$, the last at coordinate 2. Set
$$ u=Q_2(Q_3(3))=Q_2^{[5]}(3),\qquad p=u+2,\qquad K=2p+1 .$$
The next change of row gives $X_2(p,1;\epsilon)$ at 3. The $p$ positive rounds consume $2p^2+3p$ steps. The zero case and reset take $K+9+17+31+K-1$ more, giving $X_2(5,K;4)$ at $3+p$. For $V=(P_2\circ\cdots\circ P_K)(5)$ we stop at $p-V$ with $[F]3^{V+3}5$, hence
$$ \sigma=V+4,\quad t=40+L_{1,3}(3)+2p^2+7p+58+L_{2,K}(5). $$

**BBi22.** The first 456 steps and all transitions up to the first D1 agree with BBi18. Here D1 continues, producing $X_2(p,1;\epsilon)$ at 15 with $p=M+2$. The next conversion needs $3\mid p$. Indeed
$$ T_2(v)=2v+3,\qquad T_3(v)=4\cdot 2^{v+1}-3.$$
On positive odd inputs $T_3$ gives odd numbers congruent to 1 modulo 3. Higher columns iterate from 1 and preserve this property. For odd $v\ge1$ the composition for $Q_1(v)$ includes $T_3$, and $T_1(T_2(w))=2w+5$ preserves the property. The higher $Q$ columns iterate from 3, so $M\equiv1\pmod3$. Put $s=p/3$ and $K=5s+3$.

The first 23 steps at this blank are
$$ A0\ C0\ E0\ D2\ C2\ C1^3\ C2^4\ C1^5\ C2^6 ,$$
giving $33\,2^{p-2}1^6[C]0$. In general on $33\,2^m1^k[C]0$ with $m\ge3$,
$$ C0\ E0\ D2\ C1^k\ C2^{k+1}\ C1^{k+2}\ C2^{k+3}\ C1^{k+4}\ C2^{k+5} $$
takes $(m,k)$ to $(m-3,k+5)$ in $6k+18$ steps. The first three entries append two 1s. Each scan left changes 1s to 2s, the scan right changes 2s to 1s, using up one old 2. After $s-1$ rounds with $k=5j+1,\ 1\le j<s$, we have $m=1,k=5s+1$. Take just the prefix through $C1^{k+2}$, costing $3k+6$. The result is $3[C]3\,2^{k+2}1$. Then $(C3\,D2\,C1)^2 C0\,E2$ yields $21[A]11\,2^{K-1}1$. Including the two row changes and increments, the conversion costs
$$
23+\sum_{j=1}^{s-1}(30j+24)+15s+9+8+17+31+K-1
=15s^2+29s+66.
$$
This yields $X_2(5,K;1)$ at $14+K-p$. For $V=(P_2\circ\cdots\circ P_K)(5)$ the final tape is $[F]3\,4^{V+2}2$, head at $11+K-p-V$. Thus
$$ \sigma=V+4,\qquad t=456+L_{1,22}(3)+15s^2+29s+66+L_{2,K}(5). $$


### 1.4 Bounding all steps

Let $g_j=f_{\omega+j}$, $G_j=f_{\omega\cdot2+j}$ and $D(v)=2v+8$. The following estimates apply to all available rows, $x\ge1$ for the lower bounds and respectively $v\ge1,3,5$ for the upper bounds.
$$
\begin{aligned}
T_k(2x)&\ge2f_{k-1}(x), & D(T_k(v))&\le f_k(D(v)),\\
Q_k(2x)&\ge2g_{k-1}(x), & D(Q_k(v))&\le g_{k-1}(D(v)),\\
P_k(2x)&\ge2G_{k-1}(x), & D(P_k(v))&\le G_{k-1}(D(v)).
\end{aligned}
$$
Every column is strictly increasing and adds at least two, by induction. At the reset value $1+2r$ its output is at least $1+2r+2k$ since each higher column uses at least two calls there. In a successor column first spend $x$ calls reaching at least $2x$, then use $x$ calls of the inductive lower bound. For the upper bound the reset value is at most $v$ and $v+1\le D(v)$. For the initial columns $T_1$ is immediate. In $Q_1(2x)$ the innermost $T_{2x+2}(1)$ exceeds $2x$, so $T_{2x+1}$ yields at least $2f_{2x}(x)$. In $P_1(2x)$ use the same argument with $Q$ at 3. In the opposite direction all $v+2$ calls for $Q_1$ are controlled by $f_{v+2}$ on the $D$ scale. For $P_1$ use $g_{v+1}$ for each of $v+1$ calls and the final addition. Taking one successor still fits the respective diagonal at $D(v)$.

A deterministic halting run cannot repeat a configuration. On 18 and 22 every write is nonzero and the scanned cell at halt is nonzero. In 21 every write of 0 is immediately repaired during the two E0 steps. In 20 all zero writes move left, so the leftmost cell ever reached is nonzero at termination. No command reads past its own cell during evaluation, and the last descent at coordinate 2 is retained down to column 1. Thus in 20 all visits lie in $[-V-1,2]$ as well. In all four cases with $w=M$ or $V$,
$$
t<6\sigma\,6^\sigma<f_3(D(w)).
$$
Here and below the exponential estimates use $f_2(v)=v2^v$ and $f_3(v)\ge f_2(f_2(v))$ for $v\ge2$.

**18.** The first five calls in $M$ are $Q_{21}^{[5]}(3)$. The first exceeds 8, the next four give $M>2g_{21}(4)$. Put $m=Q_{22}(3)$. We have
$$ D(Q_{21}(3))\le g_{19}^{[4]}(14)<g_{20}(5),\qquad D(m)<g_{20}^{[4]}(5) .$$
Indeed $g_{19}(5)>14$. Now $Q_{21}(m)$ uses $m+1$ calls of $Q_{20}$ from 3, followed by one more $Q_{20}$ in the descent. The remaining 18 columns and $f_3$ cost at most one more iteration of $g_{19}$ since their arguments are bounded successively using $g_{18}$ and the starting bound already exceeds 19. Thus
$$ f_3(D(M))<g_{19}^{[m+3]}(14)<g_{20}(D(m))<g_{21}(5). $$

**20.** Since $P_1(5)>8$, the next five calls give $y>2G_1(4)$. Then $V>2G_1^{[2]}(4)$. Also $D(y)\le G_0^{[6]}(18)<G_1(7)$ and $D(V)\le G_0^{[y+1]}(18)$. One further $G_0$ covers the configuration bound, so $t<G_1(D(y))<G_1^{[2]}(7)$.

**21 and 22.** In 21, $Q_2(3)>8$ gives $u>2g_2(4)$, and $K<D(u)\le g_1^{[5]}(14)<g_2(6)$. In 22 use the bound for $M$ and $K<D(M)$. Hence
$$ g_2(4)<K_{21}-2<K_{21}<g_2(6)<g_{21}(4)<K_{22}-2<K_{22}<g_{21}(5). $$
For either $K$, $P_{K-1}(5)>2(K-2)$. The second call in $P_K(5)$ suffices for $V>2G_{K-2}(K-2)$. Put $A=G_{K-2}$. Six calls in $P_K(5)$ and the next column cost at most $z=A^{[7]}(18)$ on the $D$ scale. The other $K-3$ columns and $f_3$ are dominated individually by $G_{K-3}$, and $z>K$. Thus
$$ 2J_3(K-2)<\sigma\le t<A^{[8]}(18)<G_{K-1}(18)<J_3(K-1). $$


## 2. BBi19 and BBi23

### 2.1 Zero-based columns

In this section only, rename A and C in BBi19 by exchanging them, including the destinations. Its logical start is C. BBi23 retains the physical names. The evaluator in 19 uses separate states for scanning in opposite directions, so the symbol 3 can serve both on a return pass and in the value block. BBi23 extends this evaluator by one row. The former BBi22 machine uses a related encoding. We give its changes separately to compare actual times.

Use local functions $W_{r,k}$ and $H_r$. For $r=0,1$ (also $2$ in 23), $k,m\ge0$, put
$$
\begin{aligned}
a_r(m)&=2m+\max(1,r),&
X(r,k,m;U)&=5^r3^{a_r(m)}2^{k+1}[C]U,\\
p_0&=0,\quad p_1=p_2=1,&
\delta_0&=1,\quad \delta_1=0,\\
W_{0,0}(m)&=m+1,& W_{r,k+1}(m)&=W_{r,k}^{[a_r(m)+1]}(p_r),\\
H_r(q,x)&=(W_{r,1}\circ\cdots\circ W_{r,q})(x),&
W_{r+1,0}(m)&=H_r(2m+r+2,p_r)+\delta_r .
\end{aligned}
$$
An empty composition is the identity. Write $a=a_r(m)$. Command 3 increments the column in one step. Command 1 changes $m$ to $W_{r,k}(m)$ and consumes itself. Command 4 performs the same evaluation on each positive column in descending order while retaining the 4. At zero it changes row, adding $\delta_r$ to the current value and consuming the 4, or stops on the final row. Again consumption advances the head by one, retention leaves it in place.

**Initial scan.** C1 and C4 leave $e=3,4$ respectively. After
$$ (B2\, A2^k A3^{k+1} A1)^a B2\, A2^k $$
A scans the last marker or the left blank. The right word is $3^k1^{a+1}eU$. In each pass B2 deposits the 1 that stops the scan through 3s, so $U$ is untouched. The elapsed time is $N=2+k+(2k+3)a$.

**Zero column, row 0.** Use $A0\,B1^{a+1}$. At $e=3$ finish with B3, increasing the number of 3s by two. At $e=4$ take $B4\,E3^{a+2} E0\,B1^{a+2}B3$. The leftward scan changes all 3s to 1s, E0 puts down a 5, then the value is restored with the same increase by two.

**Zero column, positive row.** After $A5\,D1^{a+1}$ the tape is $5^{r-1}2\,3^{a+1}[D]eU$ and the time so far is $4a+4$. At $e=4$ machine 19 stops at D4. Machine 23 takes $D4\,E3^{a+1}E2$. On row 2 it now stops at E5, on row 1 it continues with $E0\,B5\,B1^{a+1}B3$ giving $55\,3^{a+1}2[C]U$. Increasing the number of 3s by one while moving to row 2 preserves $m$.

At $e=3$, D3 leaves 4. The block $A3^j A4\,A2^j$ on $[A]3^j4$ restores the block and moves A one cell left. Use $j=1,\ldots,a+1$ in order and then A2. A now scans the last of the preceding $r-1$ markers (or the left blank) with right word $3^{a+2}4U$. The reset below gives $X(r-1,a+1,p_{r-1};4U)$. Descending and changing row gives $W_{r,0}(m)$ since $a+1=2m+r+1$.

**Reset and positive columns.** If A scans the last of $r$ markers or the adjacent blank and the word on its right is $3^jR$, $j\ge1$, take $(A5\,D3\,A2)^r A0\,B3$. Each triple transforms the last 5 and adjacent 3 into 34, and moves the head left. The result is $32[C]4^r3^{j-1}R$. The $r$ changes of row cost 17 and, if present, 29. With $R_r=2,22,54$ respectively for $r=0,1,2$, the resulting $X(r,j-1,p_r;R)$ takes $R_r+j-1$ steps from the start of reset.

At a positive column take $j=k,\ R=1^{a+1}eU$. The $a+1$ calls to the preceding column give the iteration defining $W_{r,k}$. Only $e=3$ needs a final C3. This completes the induction by row and then column. For costs $T$ of command 1 and $L$ of command 4 through the next row change or halt, counting the strings yields
$$
\begin{aligned}
T_{0,0}(m)&=4a+5,&L_{0,0}(m)&=6a+11,\\
L_{1,0}(m)&=4a+4\quad(\mathrm{BBi19}),&
L_{1,0}(m)&=6a+11\quad(\mathrm{BBi23}),\\
L_{2,0}(m)&=5a+7\quad(\mathrm{BBi23}).
\end{aligned}
$$
For $r>0$, and then for $k>0$ with $x_j=W_{r,k-1}^{[j]}(p_r)$, respectively,
$$
\begin{aligned}
T_{r,0}(m)&=4a+5+(a+2)^2+R_{r-1}+a+1+L_{r-1,a+1}(p_{r-1}),\\
T_{r,k}(m)&=N+R_r+k-1+\sum_{j=0}^a T_{r,k-1}(x_j)+1,\\
L_{r,k}(m)&=T_{r,k}(m)-1+L_{r,k-1}(W_{r,k}(m)).
\end{aligned}
$$

### 2.2 Two ways of generating the column count

**BBi19.** The first 13 steps are
$$ C0\ A0\ B0\ A3\ A1\ B2\ A4\ A0\ B4\ E3\ E0\ B1\ B3 .$$
This gives $532[C]11$ at coordinate 1. Let $Y=W_{1,0}$, $u=Y^{[2]}(0)$ and $K=2u+1$. After both evaluations the first seven entries of the displayed string give $5\,3^K[A]2\,411$. Then A2 and the reflections for $j=2,\ldots,K+1$ give $[A]5\,3^{K+1}411$. Reset to $X(1,K,1;411)$. With $V=H_1(K,1)$ the halt is $2\,3^{2V+2}[D]411$ at 3. Thus
$$ \sigma=2V+6,\qquad
t=13+T_{1,0}(0)+T_{1,0}(Y(0))+(K+2)^2+K+26+L_{1,K}(1).
$$

**BBi23.** At step 23 we reach $3222[C]4$ at 3. Since $W_{0,2}(0)=6$ and $W_{0,1}(6)=14$, step 1388 gives $X(1,0,15;\epsilon)$ at 4. When a positive row ends with $5^r3^a2[C]0$ with $a\ge2$, the next 27 steps use

~~~text
C0 A2 A3 A3 A3 A0 B0 D0 C0 A5 D3 A2
A3 A3 A4 A2 A2 A3 A3 A3 A4 A2 A2 A2 A2 A2 A2
~~~

These steps need just the last two 3s, the 2 and the right blanks. They give $5^r3^{a-2}[A]3^74$. Reflect for $j=7,\ldots,a+5$ and reset. The result $X(r,a+4,1;4)$ is four cells to the right of the starting point, at cost
$$ S(r,a)=27+(a+6)^2-49+R_r+a+4.$$
First use $a=31$. At steps 2740 and 2792 we obtain $32[C]4\,3^{35}4$ at $-28$ and $X(1,35,1;4)$ at 8. Set
$$ m=H_1(35,1),\qquad a=2m+2,\qquad K=a+4,\qquad V=H_2(K,1),\qquad b=2V+2.$$
The descent gives $X(2,0,m;\epsilon)$ at 9. The second conversion gives $X(2,K,1;4)$ at 13. Descent ends in $[E]55\,1^{b+1}3$ at $10-b$. Hence
$$ \sigma=2V+6,\qquad t=2792+L_{1,35}(1)+S(2,a)+L_{2,K}(1). $$


### 2.3 The older 22-entry comparator

Use old-BBi22 from the list with its physical names. It has the same $X$ and functions as in §2.1 for rows 0 and 1, except that positive columns on row 1 iterate from $p_1=3$. In particular $Y=W_{1,0}$ is unchanged. Here is a direct check of the differences.

* C1 leaves $e=5$ and C4 leaves 4. The initial scan is unchanged. At column 0 of row 0 use B5 to finish a call. On a descent use D3 and D0 instead of E3 and E0. At column 0 of row 1 use D5 for the reflection trigger, with D4 missing. At positive columns C5 restores the column after the lower evaluations.
* The row 0 reset is unchanged. On row 1, $A5\,D3\,D2\,C0\,B3$ gives $52[C]1\,3^{j-1}R$. From $52[C]1$ use $C1\,B2\,A5\,D1\,D5\,A3\,A4\,A2\,A2\,A0\,B3\,C3$ to obtain $322[C]4$. The row 0 descent gives $W_{0,1}(0)+1=3$ on row 1. Use $j-1$ increments. This establishes the changed reset and the same induction, without reading C2.
* At step 16 the blank run gives $X(1,0,0;111)$. Write $u=Y^{[3]}(0)$ and $K=2u+1$. After the three calls, $C0\,B0\,D5$ gives $5\,3^K[A]2\,41$. Apply A2, the reflections for $j=2,\ldots,K+1$, and the modified reset. From $X(1,K,3;41)$ descend, giving $2\,3^{2V+2}[D]41$ with $V=H_1(K,3)$ for this modified iteration. The score is $2V+5$.

### 2.4 Bounds for all three machines in §2

Write $F_{r,j}=f_{\omega r+j}$ and $B(v)=4\max(3,v)+4$. For all applicable columns,
$$
W_{r,j}(v)\ge F_{r,j}(v)\quad(v\ge1),\qquad
B(W_{r,j}(v))\le F_{r,j+\eta_r}(B(v))\quad(v\ge0),
\qquad \eta_0=1,\quad\eta_1=\eta_2=0 .
$$
All columns are increasing and add at least one. In a successor column the first $v$ calls reach at least $v$, then $v$ calls give the lower bound. For the upper bound $B(p_r)=16\le B(v)$ and the number of calls fits in $B(v)$. The initial row starts with $B(v+1)\le2B(v)$. For higher rows at column zero take $q=2v+r+1$ for the column handed to row $r-1$. At the reset value, each column increase adds at least one more to the output, so $W_{r-1,q-1}(p_{r-1})\ge q$. The next call to the same column in $W_{r-1,q}$ gives the diagonal lower bound. For the upper bound use $q$ iterations of $F_{r-1,q+1}$ on the $B$ scale and one extra to cover the possible addition of one. Since $q+2\le B(v)$, one successor fits in $J_r(B(v))$.

Write $h=f_\omega$, $n=2\uparrow^{23}4$, $x=h(2\uparrow^{31}4)$. Here $2\uparrow^j v$ is Knuth's notation with $j$ arrows. For $j,v\ge1$ it is at most $f_{j+1}(v)$, starting with $2^v\le f_2(v)$ and iterating from 1. Directly $Y(0)=15$. Since $W_{0,32}(0)\ge W_{0,31}(32)\ge f_{31}(32)>n$, we have
$$
n<K_{19}-1<K_{19}<h^{[2]}(16),\qquad
128<K_{\rm old22}<h^{[3]}(16)<h^{[4]}(4)<J_2(4).
$$
Here $K<B(u)$, and $h(4)>32$. For 23, $Y(1)>W_{0,3}(0)>32$ gives $Y^{[2]}(1)>h(32)>2\uparrow^{31}4$. Consequently $W_{1,1}(1)=Y^{[4]}(1)>x$. The first call of $W_{1,34}$ in column 35 exceeds $x$, so the second exceeds $f_{\omega+34}(x)$. In the other direction the top two columns cost at most five iterations of $f_{\omega+34}$ on 16 on the $B$ scale. One more dominates all remaining 33 calls. Thus
$$
f_{\omega+34}(x)<m<K_{23}-1<K_{23}<B(m)\le f_{\omega+34}^{[6]}(16)<f_{\omega+35}(16).
$$

On the final row $r$, put $A=F_{r,K-1}$. In $W_{r,K}(p_r)$ the first call of $W_{r,K-1}$ already gives at least $K+1$, so the second exceeds $J_{r+1}(K-1)$. Including the next column in the descent, we have at most nine calls of $W_{r,K-1}$ (five for 19, six for 23, nine for old 22). Since $A^{[9]}(16)>K$, one more $A$ covers the remaining $K-2$ lower columns. Thus $B(V)\le z=A^{[10]}(16)$. All writes are nonzero and the final scanned cell is nonzero. All visited cells therefore belong to the contiguous final word. Counting configurations gives
$$ J_{r+1}(K-1)<\sigma\le t<5\sigma\,6^\sigma<f_3(z)\le A(z)<J_{r+1}(K). $$
In particular $t_{\rm old22}<J_2^{[2]}(4)$.


## 3. A 5×5 machine with paired row markers

Here exchange A and D, including destinations, so the logical start is D and the sole transition into Z is D2. The physical string has 24 work entries and a final 1RZ at A2. Use fresh local notation
$$
L_r=(01)^r,\quad X_r(a,k;U)=L_r3^a2^{k+1}[D]U,\qquad I_r(q;U)=L_r[C]2\,3^q U
$$
with $r,a,k,q\ge0$. Define
$$
\begin{aligned}
b_0&=1,\quad\delta_0=2,\quad\delta_{r+1}=1,& W_{0,0}(a)&=a+2,\\
G_r(q,z)&=(W_{r,1}\circ\cdots\circ W_{r,q})(z),&
W_{r,k+1}(a)&=W_{r,k}^{[a+1]}(b_r),\\
b_{r+1}&=\delta_r+W_{r,1}(b_r),&
W_{r+1,0}(a)&=\delta_r+G_r(a+2,b_r).
\end{aligned}
$$
Again the empty composition is the identity. From $I_r(q;U)$ the reset gives $X_r(b_r,q;U)$. Command 3 increments the column. Command 1 evaluates $W_{r,k}$ and leaves the column unchanged. Command 4 evaluates each positive column in descending order, then adds $\delta_r$, increases the row number and ends in column 0. All three commands advance the head by one on completion, leaving the suffix intact.

### 3.1 Reading the table

D3 gives the increment directly. D1 or D4 leaves $e=3$ or 4 respectively. Use $a$ repetitions of $B2\,C2^k C3^{k+1} C1$, each moving one left 3 into a right 1. For $k>0$ take $B2\,C2^{k-1}$ to obtain $I_r(k-1;1^{a+1}eU)$. After reset the $a+1$ lower evaluations give $W_{r,k}(a)$. For $e=3$ D3 restores the column. For $e=4$ continue one column lower. At $k=0$ use just B2 after the repetitions. C now scans the last cell of $L_r$ or the blank at its left boundary.

* On row 0 reset uses $C2\,C0\,B3\,D3^q$. At column 0 take $C0\, B1^{a+1}$ to reach $3^{a+2}[B]eU$. For $e=3$ finish with B3. For $e=4$ use $B4\,E3^{a+2}E0\,B1^{a+2}B3$ to reach row 1. E0 writes the 1 of the first 01 pair, using an exterior blank for the 0.
* For $r\ge1$ the reset starts with $C2\,C1\,B0\,A1\,A3\,C3\,C4\,C2$, producing $I_{r-1}(1;4\,3^qU)$. The lower reset and descent to row $r$ give precisely $b_r$. Follow with $q$ increments.
* At column 0 of a positive row take $C1\, B0\, A1^{a+2}$ to get $L_{r-1}2\,3^{a+2}[A]eU$. For $e=3$ use A3 and then $C3^j C4\,C2^j$ for $1\le j\le a+2$. Each restores $3^j4$ and shifts C one cell left. This gives $I_{r-1}(a+2;4U)$, so the lower reset and descent implement $W_{r,0}$.
* For $e=4$ set $v=a+2$. Use
$$ A4\, E3^v E2\, (E1\,A0)^r E0\, (B0\,A0\,E2\,E0)^r B1^{v-1}B3 .$$
The scan converts the $v$ value cells to 1s. E2 writes 0. The first pair E1 A0 erases the first 1 and the newly written 0. The other pairs erase $r-1$ old markers. E0 now has $0^{2r}1^{v-1}3U$ to its right. It writes 1, and each four-step block converts two zeros to 01. Including the exterior zero this builds $L_{r+1}$. The last entries give $X_{r+1}(a+1,0;U)$.

These rules are inductive in the row and then in the column. A reset on a given row is available before evaluating any column there. For exact time call the reset cost $\rho_r(q)$, the cost of 1 $C_{r,k}(a)$, the cost of 4 $H_r(k,a)$ and put $D_r(q)=\rho_r(q)+H_r(q,b_r)$. The strings give
$$
\begin{aligned}
\rho_0(q)&=3+q,\qquad \rho_{r+1}(q)=8+D_r(1)+q,\\
C_{0,0}(a)&=4a+5,\qquad C_{r+1,0}(a)=4a+6+(a+3)^2+D_r(a+2),\\
H_0(0,a)&=6a+11,\qquad H_r(0,a)=6a+6r+13\quad(r>0),\\
C_{r,k}(a)&=2+(2k+3)a+k+\rho_r(k-1)+\sum_{j=0}^a C_{r,k-1}(W_{r,k-1}^{[j]}(b_r))\quad(k>0),\\
H_r(k,a)&=C_{r,k}(a)-1+H_r(k-1,W_{r,k}(a))\quad(k>0).
\end{aligned}
$$

### 3.2 Blank start and space

After 328 steps, at $-14$, we have $X_0(1,1;(43)^3\,4\,3^6\,4\,323)$. The first four descents from column 1 give the successive $b_r$. Set $b=b_4$, $m=G_4(6,b)$, $M=m+1$. The last descent gives $X_5(M,0;323)$. Then D3 and D2 leave $(01)^5\,3^M2^2 1[Z]3$. Including ten separate increments after step 328 and the halting step,
$$ \sigma=M+9,\qquad t=339+\sum_{r=0}^3 H_r(1,b_r)+H_4(6,b). $$

At head position $x$ track the left boundary $x-2r-a-k-1$ at $X$ and $x-2r$ at $I$. The positive-column scan to $I$, the reflection to $I$ and the eight-step reset prefix shift the head by $-a-k-1,-a-3,-2$ respectively and preserve this boundary. D3 also preserves it. Row 0 reset and row 0 column 0 evaluation each extend it left by one. A row change extends it by $1+\delta_r$. The displayed strings stay at most two cells farther left, and the last 3 at coordinate 2 bounds the right side. The final $X$ before D2 has boundary $-M-11$. Including the startup interval $[-17,2]$, all visits lie in $[-M-13,2]$. Thus for $M\ge64$
$$t<6(M+16)5^{M+16}<2^{4M}< f_3(m).$$

### 3.3 A one-unit interval in the argument

Use $F_{r,k}=f_{\omega r+k}$ and $T_i=F_{4,i}$. By induction
$$ W_{r,k}(a)\ge a+2,\qquad W_{r,k}(b_r)\ge b_r+2(k+1),
\qquad W_{r,k}(a)\ge 2F_{r,k}(u)\quad(1\le2u\le a).$$
At a successor column $b_r+1\ge2$ iterations give the second bound. For the third, first use $u$ calls to reach $2u$, then $u$ more. At a change of row, the innermost column $a+2$ gives at least $b_r+2(a+3)$, and column $a+1$ then gives
$$ W_{r+1,0}(a)\ge 2F_{r,a+1}(a+2)>2F_{r+1,0}(a+1), $$
which starts all three bounds for that row. Since $b_1=7$ and $b_{r+1}\ge b_r+5$, $b\ge22$. The stronger start implies $W_{4,i}(b)\ge2T_i(b+1)$, using this estimate on the first of $b+1$ calls and the third bound on the other $b$. Put $s=W_{4,6}(b)$. Then
$$ m\ge W_{4,5}(s)\ge2T_5(T_6(b+1))>2T_6(b+1). $$

For the other side take $D(v)=2v+5$ and $\eta_0=1,\eta_r=0$ for $r>0$. Then
$$ D(W_{r,k}(a))\le F_{r,k+\eta_r}(D(a))\qquad(a\ge b_r). $$
Indeed $D(a+2)\le2D(a)$, and the iteration count $a+1$ fits at $D(a)$. For row $r+1$ column 0, let $p=a+2$. Its $p$ factors from row $r$ and the final addition are controlled by $p+1$ calls of $F_{r,p+1}$ at $D(a)$, since $b_r\le b_{r+1}\le a$. As $p+2\le D(a)$ this fits the next diagonal. Also $D(b_r)<F_{r,0}(4)$ for $r\ge1$. The base is $19<f_\omega(4)$, then
$$ D(b_{r+1})\le F_{r,1}(D(b_r))+2<F_{r,1}^{[4]}(4)<F_{r+1,0}(4). $$
Now $D(W_{4,5}(b))\le T_4^{[b+1]}(D(b))<T_5(b+2)$ since $D(b)<T_4(b+2)$. Use this on the first call within $s$ and the general bound on the other $b$ to get $D(s)<Y=T_5^{[b+1]}(b+2)$. Descending from $s$ needs $s+1$ calls at column 4 and four further columns, hence $D(m)<T_4^{[s+5]}(Y)$. As $s+6<D(s)<Y$,
$$
t<f_3(m)<T_4(D(m))<T_4^{[s+6]}(Y)<T_5(Y)=T_6(b+2)<T_6^{[2]}(4).
$$
The last inequality uses $b+2<D(b)<T_0(4)$.


## 4. Comparison with listed machines

The snapshots used here are the [instruction table, revision 12758](https://wiki.bbchallenge.org/w/index.php?oldid=12758), [Main Page, revision 12801](https://wiki.bbchallenge.org/w/index.php?oldid=12801) and [Champions, revision 12808](https://wiki.bbchallenge.org/w/index.php?oldid=12808), checked on 2026-12-13 at 15:03:31 UTC. The [machine list](machines.txt) identifies the comparison tables by their full strings. The [baseline proofs](../../background/instruction-baselines.md) supply the time estimates for the older BBi18–21 and 5×5 strings. Section 2.3 above treats the older BBi22 string directly.

Use $h=f_\omega$, $g_j=f_{\omega+j}$, $n=2\uparrow^{23}4$, $x=h(2\uparrow^{31}4)$. These are strict bounds, with the upper column applying to each earlier **machine**. There was no separate entry at 23, so 22 is a comparison by inclusion.

|Budget|Listed lower bound|Earlier time below|New score above|
|---|---|---|---|
|BBi18|$g_3(n)$|$g_3(4n-17)$|$2g_{21}(4)$|
|BBi19|$g_3(h(n))$|$J_2(30)$|$J_2(n)$|
|BBi20|$g_4(n)$|$g_4(2n-8)$|$2f_{\omega\cdot2+1}^{[2]}(4)$|
|BBi21|$g_4(n)$|$g_4(2n-8)$|$2J_3(g_2(4))$|
|BBi22|$J_2(x)$|$J_2^{[2]}(4)$|$2J_3(g_{21}(4))$|
|BBi23|—|$J_2^{[2]}(4)$ (22)|$J_3(g_{34}(x))$|
|5×5|$J_3(4)$|$J_3^{[2]}(4)$|$2f_{\omega\cdot4+6}(6)$|

For 18, $4n-17<g_3(n)$ and $n<h(26)<g_1(5)$, whence $t_{\rm old}<g_4(n)<g_4^{[2]}(5)<g_5(5)<g_{21}(4)$. For 19, $g_4(h(n))<g_5(n)<J_2(n)$. For 20 and 21, $g_4(2n-8)<g_5(n)<g_5^{[2]}(26)<J_2(30)$. For 22, $2\uparrow^{31}4\le f_{32}(4)<h^{[2]}(4)$ implies $x<h^{[3]}(4)<J_2(4)$ and $f_{\omega\cdot2+1}(x)<f_{\omega\cdot2+2}(4)<J_3(4)$. These comparisons follow within a finite successor block and at its diagonal, using e.g. $g_5(4)>5$. The new 23 score also exceeds the new 22 time since $K_{22}<g_{21}(5)<g_{34}(x)<K_{23}-1$. For 5×5 we have $J_3^{[2]}(4)<f_{\omega\cdot3+1}(4)<J_4(4)$.

### Proof coverage and origins

The seven new physical strings each have a separate Lean proof of blank-tape halting and exact score. In §1 the four machine theorems, in order 18, 20, 21, 22, are BB.TwentyTwo.accepted, BB.Triple.accepted, BB.Double.accepted and BB.TwentyTwo.Third.accepted. Their common indexing starts $Y(0)$ at $Q_1$, so the descending composition omits that index. BBi19 and BBi23 use separate proofs in BB.Seventeen. The earlier 22-entry comparison in the latter formal development concerns a different string. For 5×5, BB.Pairs.accepted also gives the lower bound $2f_{\omega\cdot4+6}(6)<M$. The exact time recurrences, full time bounds and comparisons with the older tables here are mathematical proofs.

The constructions use finite columns in the tradition of Pavel Kropitz and row recursion by rorogamin. The shared marker of the older 4×6 machine by ctpoyo and GPT-6.2 Astra motivates §2. The listed BBi18–21 and 5×5 comparison tables are credited on the linked pages to ctpoyo and GPT-6.3 Astra (GPT Astra in the 5×5 entry).

