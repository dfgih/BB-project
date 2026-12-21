# Seven earlier machines and their actual running times

At $n=10^{10}$, **all seven runs have $t<F_{\varepsilon_0+1}(n)$**. Here $t$ counts transitions and $\sigma$ counts nonzero cells at halt. These are bounds for specific machines, not upper bounds on Busy Beaver functions. Sections 2–4 prove termination and the tighter bounds below. Section 5 puts them on the shifted scale used for comparison. These are ordinary mathematical proofs with finite replay checkpoints.

## 1. Records, inputs and conventions

Sources checked on 2026-12-13 at 15:03:31 UTC were the [main table](https://wiki.bbchallenge.org/w/index.php?oldid=12801), [Champions](https://wiki.bbchallenge.org/w/index.php?oldid=12808) and [Instruction-Limited Busy Beaver](https://wiki.bbchallenge.org/w/index.php?oldid=12758). The second column transcribes their lower bounds with the original arguments. The third follows from the table strings in this note. Champions marks the first three entries as lacking independent verification. The instruction table flags BBi29 as a variant of the Ternary Conjecture. Section 3 verifies this particular run directly.

$$
\begin{gathered}
h=f_\omega,\quad B=f_{\omega+1},\quad H=f_{\omega^2},\quad W=f_{\omega^2+1},\\
u=10\uparrow\uparrow9,\qquad \alpha=\omega^{\omega^{\omega+2}+1},\qquad x_*=f_\alpha(u),\\
T_0=1,\qquad T_{i+1}=\omega^{T_i},\qquad V=F_{T_4}(10^{10}).
\end{gathered}
$$

|Machine|Published lower bound|Bounds proved here|Credit|
|---|---|---|---|
|5×6|$>H^{[2]}(3)$|$H^{[2]}(3)<\sigma\le t<H^{[2]}(4)$|ctpoyo, GPT-6.2 Astra|
|6×5|$>H^{[2]}(3)$|$H^{[2]}(3)<\sigma\le t<H^{[2]}(4)$|ctpoyo, GPT-6.2 Astra|
|7×5|$>W(12)$|$W(12)<\sigma\le t<W(13)$|Loader3229|
|BBi28|$>H(B(9))$|$H(B(10))<\sigma\le t<H(B(11))$|Loader3229|
|BBi29|$>H^{[2]}(8)$|$H^{[2]}(8)<\sigma\le t<H^{[2]}(10)$|Loader3229|
|BBi30|$>x_*$|$\sigma=M_2+1\le t<V$|maxilism|
|BBi31|$>f_{\varepsilon_0}(x_*)$|$\sigma=M_3+1\le t<F_{\varepsilon_0}(V)$|maxilism|

$M_2,M_3$ are exact terminal widths defined in §4. For these two machines we use only the proved upper bounds in the comparison. We do not reprove the two published numerical lower bounds here.

Write $g^{[m]}$ for $m$ iterations. Both hierarchies start with $x\mapsto x+1$. At a successor iterate the previous function on $x$ exactly $x$ times for $f$, and $x+1$ times for $F$. At a limit use the function indexed by the fundamental sequence term at $x$, on the same argument. In expanded Cantor normal form keep the prefix and change the final power by

$$
\omega^{\delta+1}\mapsto\omega^\delta c,\qquad
\omega^\lambda\mapsto\omega^{\lambda[x]}\quad(\lambda\text{ limit}),\qquad
c=x\ (f),\quad c=x+1\ (F).
$$

Use $\varepsilon_0[x]=T_x$ for $F$. For a lower-scale index $\varepsilon_0$ either $T_x$ or $T_{x-1}$ at positive $x$ suffices for our comparison. Set $g_{r,j}=f_{\omega r+j}$. Then $g_{r+1,0}(x)=g_{r,x}(x)$, $H(x)=g_{x,0}(x)$. On positive inputs the functions in each row are strictly increasing in the input, nondecreasing in the column, and nondecreasing from row to row at a fixed column. Induct on rows and columns, using the diagonal for the next row and the fact that every call adds at least one. In particular $f_2(x)=x2^x$.

All tables start in A at coordinate zero on a two-way blank tape. Rows in alphabetical order are separated by underscores. Triples within each row are in symbol order starting at 0 and give write, move and next state. A move to Z counts. A missing triple (---) halts without a move or write. Brackets precede the scanned cell. Undisplayed tape is zero. SHA-256 hashes cover the ASCII table line alone, without a line ending.

To reproduce any blank-tape checkpoint, repeat the following operation the indicated number of times. The proofs of the subsequent loops use read sequences such as A1 B2, where each pair specifies a state and the digit it reads. Powers repeat a sequence.

~~~
q = A, head = 0, tape = zero by default
repeat:
    (w,d,r) = table[q, tape[head]]     # must be defined
    tape[head] = w
    head += 1 if d == R else -1
    q = r
~~~

## 2. Five states and six symbols

~~~
5LD3LB1RZ2RA4LB5LA_1LA3RB1LC2RA3LE5RB_3RB1LB3LC2RC4LC2RD_5RB3RD4LE4LC3LE2RC_5RB5RE1LA1LE2RD5RE
d22109fddd287b260e39a69ac5dd2d4866f050464ad8acbf904b8596986c73a2
~~~

Use $S(r,k,m)=5^r3^{2m+1}2^{k+1}[A]$ followed by the command and suffix. Define

$$
\begin{aligned}
Q_{0,0}(m)&=m+1,&Q_{r,k+1}(m)&=Q_{r,k}^{[2m+2]}(r),\\
E_r(0,m)&=m+1,&E_r(k+1,m)&=E_r(k,Q_{r,k+1}(m)),\\
Q_{r+1,0}(m)&=E_r(2m+2,r).
\end{aligned}
$$

A 1 replaces $m$ by $Q_{r,k}(m)$. A 4 exits to $S(r+1,0,E_r(k,m))$. Here are the scans proving both rules, with $p=2m+1$.

* A1 or A4 leaves $e=3$ or $4$ respectively. Repeat $B2\,C2^k\,C3^{k+1}\,C1$ exactly $p$ times, forming $1^pe$ on the right. For $k>0$, $B2\,C2^{k-1}$ gives $5^r[C]2\,3^{k-1}1^{p+1}e$. The reset $5^r[C]2\,3^q\to S(r,q,r)$ below leaves $p+1$ calls at the lower column. A3 restores the column for $e=3$. Otherwise the 4 continues the exit at that lower column.
* At $k=0$ execute B2. If $r=0$, $C0\,B1^{p+1}$ gives $3^{p+2}[B]e$. B3 finishes the increment, or $B4\,E3^{p+2}\,E0\,B1^{p+2}\,B3$ increments and raises the row. If $r>0$, $C5\,D1^{p+1}$ gives $5^{r-1}2\,3^{p+1}[D]e$. For $e=4$ use $D4\,E3^{p+1}\,E2\,A5^{r-1}\,A0\,D0\,B5^r\,B1^{p+2}\,B3$ to increment and raise the row. For $e=3$, D3 followed by $C3^i\,C4\,C2^i$ for $i=1,\ldots,p+1$ yields $5^{r-1}[C]2\,3^{p+1}4$, a reset and exit one row lower.
* To reset, $(C2\,C5\,D3)^r$ trades the 5s for 4s. Then $C2\,C0\,B3$ gives $S(0,0,0)4^r3^q$. Apply the zero-column row increments just proved and then $A3^q$. These increments required no reset. Lexicographic induction on $(r,k)$ now proves termination of both commands and preservation of their suffix.

At step 14 the head is at 2 and we have $5^4 2[A]1$. The next reads $A1\,B2\,C5\,D1\,D3\,C3\,C4\,C2$ give $5^3[C]2\,3\,4$. Resetting and exiting gives $S(4,0,u_0)$ with $u_0=1+Q_{3,1}(3)$. Put $R=2u_0+5$. Then

$$A0\,D2\,E3^{2u_0+1}\,E5\,E1^{2u_0+1}\,E4\,D5\,C0\,B0\,A3$$

gives $5^R222[A]1$. After $A1\,B2\,C2$ and a reset we have $S(R,1,R)13$. Put $w=Q_{R,1}(R)$. After the 1, the final reads $A3\,A0\,D2\,E2\,A2$ give $5^R3^{2w+1}1[Z]145$, so $\sigma=R+2w+5$.

By induction $Q_{r,k}(m)\ge m+1$, $Q_{r,k}(r)\ge r+k+1$, and for $m\ge1$, $Q_{r,k}(m)\ge g_{r,k}(m)$. Each column takes at least two calls, giving the first two estimates. For the third, use $m+2$ calls to reach at least $m$ and the remaining $m$ calls for the successor. In the row step the first output at column $2m+2$ is at least $r+2m+3$, so column $2m+1$ covers $g_{r,m}(m)$. Thus $R>H(3)$ and $w\ge H(R)$.

Let $b_r(m)=2\max(r,m)+4$ and $\eta_r=1$ for $r=0$, otherwise 0. Then

$$b_r(Q_{r,k}(m))\le g_{r,k+\eta_r}(b_r(m)).$$

The base adds two. At a column step the start and iteration count fit within $b_r(m)$. At a row step use $v=b_{r+1}(m)$. The $2m+2$ calls and the final increment are each covered by $g_{r,2m+3}$ on the scaled argument, and $2m+4\le v$. The output is at least $r+1$, so both scalings agree there. Put $g=g_{3,0},G=g_{R,0},a=2R+4,b=2w+4$. We get

$$a\le4g^{[10]}(10)+18<g^{[11]}(10)<H(4),\qquad b\le G^{[a]}(a).$$

Indeed $p=g^{[4]}(4)>11$ gives $g^{[11]}(10)<g^{[p]}(p)\le g_{3,2}(4)<H(4)$. Every write is nonzero. The support is an interval of length at most $\sigma\le2b$, with the head inside it or adjacent. A repeated configuration relative to the head would preclude halting, so counting the state and $2\sigma+1$ cells gives

$$t\le30\cdot6^{2\sigma}<f_3(b)\le G(b)\le G^{[a+1]}(a)\le g_{R,2}(a)\le H(a)<H^{[2]}(4).$$

Two calls of $f_2$ already absorb the exponential. The comparison with $H(a)$ uses $R+1\le a$.

## 3. Four machines with a common row and column calculation

### 3.1. Tables and blank starts

6×5

~~~
1RE3RA1LD4LC3LE_3LF3RB1LC2RD3LE_3RB4RB3LC2RF2RA_1RZ3LB3LF2RD4LB_4RB4RE4RC1LE4RE_2LB1LB2LE2RF4LC
be2afd1c44f15b868c60297ea24a815ae20b53dab7018889b6410649ad0c3043
~~~

7×5

~~~
1RF3RA2RC4LC3LE_2LC3RB1LC2RD3LE_3RB4RB3LC2RF2RA_1RZ3LB1LG2RD4LB_4RB---4RC1LE---_2RE1LB2LF2RF4LC_3LC---4LG4LG4LG
142390461cc09c527ad21c75b608ec08927f473cc82fcd52320b54c525add0c6
~~~

BBi28

~~~
1LE3RA2LC4LC3LE_0RF3RB1LC2RD3LE_3RB4RB3LC2RF2RA_---3LB1LA2RD4LB_4RB---4RC1LE2LC_2LA1LB4LA2RF4LC
4493b6dbc52933ee9d429441bdf0bd52c7cf3fcec8a04b948bc36c09ede04d1d
~~~

BBi29

~~~
1RB3RA---4LC3LE_2LE3RB1LC2RD3LE_3RB4RB3LC2RF2RA_---3LB1LG2RD4LB_4RB2LA4RC1LE---_---1LB---2RF4LC_3LC---4LG4LG4LG
ce0e26e716d8bc0dac08b7c984f65647eaf5eeebcb009f00abc9530d5c947a23
~~~

|Machine|Steps|Head|Configuration|
|---|---:|---:|---|
|6×5|106|4|$4443332[D]12$|
|7×5|263|−9|$32[D]114\,2^{13}$|
|BBi28|156|−4|$43332[D]1^{11}2$|
|BBi29|102|2|$4\,3^7 2[D]22$|

### 3.2. The common commands

Use $D(r,j,x;R)=4^r3^a2^{j+1}[D]R$ with $a=2x+1$ and left length $L=r+a+j+1$. Command 3 adds one to $j$. For command 1 or 4 let $e=3$ or 4 respectively. The following are successive returns to D, before interpreting any new commands just produced.

|Input|Condition|Return|Steps|
|---|---|---|---:|
|$1R,4R$|$j>0$|$D(0,0,0;4^r3^{j-1}1^{a+1}eR)$|$(2j+3)a+j+4+3r$|
|$1R$|$j=r=0$|$D(0,0,x+1;R)$|$4a+5$|
|$4R$|$j=r=0$|$D(1,0,x+1;R)$|$6a+11$|
|$4R$|$j=0,r>0$|$D(r+1,0,x;R)$|$6a+9$|
|$1R$|$j=0,r>0$|$D(0,0,0;4^{r-1}3^{a+1}4R)$|$(a+2)^2+4a+4+3r$|

After the initial D step each $B2\,C2^j\,C3\,F3^j\,F1$ moves a 3 through the 2s and changes it to 1. Do this $a$ times, then $B2\,C2^j$. C now reads the last 4 or the left blank with $3^j1^{a+1}eR$ on its right.

* If $j>0$, $(C4\,A3\,C2)^r$ moves the first 3 to the left past the 4s, one cell per triple. Finish with C0 B3.
* If $r=j=0$, $C0\,B1^{a+1}$ gives $3^{a+2}[B]eR$. Finish with B3 or $B4\,E3^{a+2}\,E0\,B1^{a+2}\,B3$.
* If $j=0,r>0$, $C4\,A1^{a+1}$ gives $4^{r-1}2\,3^{a+1}[A]eR$. For $e=4$ use $A4\,E3^{a+1}\,E2\,C1\,B1^a\,B3$. For $e=3$ use A3 and $C3\,F3^{i-1}\,F4\,C2^i$ for $i=1,\ldots,a+1$, restoring $3^i4$ while C retreats one cell each time. Then use $C2\,(C4\,A3\,C2)^{r-1}\,C0\,B3$.

For this section let $b_0=0$, $b_r=1$ for $r>0$, $\delta_r=1-b_r$, and define

$$
\begin{aligned}
U_{0,0}(x)&=x+1,& E_{r,0}(x)&=x+\delta_r,\\
U_{r+1,0}(x)&=E_{r,2x+2}(b_r),\\
U_{r,j+1}(x)&=U_{r,j}^{[2x+2]}(b_r),&
E_{r,j+1}(x)&=E_{r,j}(U_{r,j+1}(x)).
\end{aligned}
$$

The full 1 command replaces $x$ by $U_{r,j}(x)$, and the full 4 command returns $D(r+1,0,E_{r,j}(x);R)$. Indeed $4^s3^k$ from $(0,0,0)$ gives $(s,k,b_s)$. For a positive column the first return therefore starts $a+1$ calls one column lower, after which 3 restores the column or 4 continues the exit. At a positive row and column zero, a 1 starts the exit at column $a+1$ one row lower. This proves the claim by lexicographic induction on $(r,j)$ with the unused suffix intact.

### 3.3. The four completions

**7×5 and BBi29.** For 7×5, reading 114 gives $(1,0,3)$ with $L_0=9$. BBi29 already starts there. Each 2 writes 1 and sends G across $L$ cells to the left, changing them to 4. G0 C0 B3 rebuilds 32, a total of $L+4$ steps to $D(0,0,0;4^L1R)$. Thus each 2 gives

$$L_{i+1}=N(L_i),\qquad N(l)=l+2U_{l,0}(1)+2.$$

After $q=13,2$ such commands respectively the left word is $4^{L_{q-1}}3^{2U_{L_{q-1},0}(1)+1}2$. The 7×5 D0 writes 1 and halts, giving $\sigma=L_{13}+1$. BBi29 halts at missing D0 with $\sigma=L_2$.

**6×5.** The first 1 gives $X=U_{3,0}(1)$, $a=2X+1$. From $4^3 3^a2[D]2$ read

~~~
D2 F2 E3^a E4 E1^a E2 C3 F0 B2 C4 A1 A2 D3 D1 B2 C2 (C4 A3 C2)^(a+3) C0 B3
~~~

The two E scans replace the 3s by 4s. The final triples pass the block of $R=a+3$ fours, giving $32[D]4^R13$ in $5a+25$ steps. The 4s rebuild row $R$, 1 gives $Y=U_{R,0}(1)$ and 3 adds one column. D0 writes a final 1, giving $4^R3^{2Y+1}221$ and $\sigma=R+2Y+4=N(R)+2$.

**BBi28.** Let $m=U_{1,0}^{[11]}(1)$ and $a=2m+1$. From $4\,3^a2[D]2$ the following two lines reach $32[D]2\,4^a1$ in $3a+7$ steps and then $43332[D]1\,4^a1$ in 22 steps. Each triple in the first line consumes a 3 and leaves a 4. The second line never needs to read the suffix $4^a1$.

~~~
D2 A2 (C3 F2 A2)^a C4 A2 C2 C0 B3
D2 A2 C3 F2 A2 C0 B2 C3 F1 B2 C0 B1 B1 B4 E3 E3 E3 E0 B1 B1 B1 B3
~~~

The first 1 gives $v=U_{1,0}(1)$. The next $a$ fours preserve $v$ and give row $R=a+1$. The last 1 gives $z=U_{R,0}(v)$, so missing D0 leaves $4^R3^{2z+1}2$ with $\sigma=R+2z+2$.

**Clock.** Count each special D2 line as one segment and other visits as in §3.2. The number of nonzero cells never decreases between endpoints. For 6×5 the special segment goes from $a+5$ to $a+7$, for BBi28 the counts are $a+3,a+4,a+7$. At equal counts the left length increases by one (D3 or a positive-row zero-column D4). Hence at most $(\sigma+1)^2$ segments are needed, each costing at most $10(\sigma+1)^2$ by the displayed counts. Including startup and the last move gives

$$t\le1000+10(\sigma+1)^4.$$

### 3.4. Bounds at the original inputs

For $x\ge1$ we have

$$g_{r,j}(x)\le U_{r,j}(x),\qquad 4U_{r,j}(x)+4\le g_{r,j+\delta_r}(4x+4).$$

Each $U$ is strictly increasing and adds at least one, by induction. In particular, increasing the column of $E$ by one adds at least one, so the new row starts at a function at least $2x+2$. Also $U_{r,j}(0)\ge j+1$ by the two calls at zero. In a column step, reach $x$ before the last $x$ calls. In a row step, writing $k=2x+2$,

$$E_{r,k}(b_r)\ge U_{r,k}(b_r)\ge U_{r,k-1}(k)\ge g_{r,k-1}(k)\ge g_{r,x}(x).$$

For the upper estimate the base uses $4x+8\le2(4x+4)$. At a column step enlarge the starting input $b_r$ to $x$ and use at most $4x+4$ calls. At a row step likewise enlarge the start, use $g_{r,k+1}$ for each of the $k$ calls and once more for the final $4\delta_r$ on the scaled argument. Since $k+2\le4x+4$, the diagonal covers all these calls.

Columns of $U$ are nondecreasing at fixed input, since the last inner call has reached that input. The exit $E_{r,4}(b_r)$ makes at least two calls dominating $U_{r,0}$ after reaching 1. Thus $U_{r,0}(1)\ge r+2$ by induction, and for $l\ge9$,

$$U_{l,0}(1)\ge U_{l-1,0}^{[2]}(1)\ge g_{l-1,0}(l)\ge H(l-1).$$

Consequently $N(l)-1>H(l-1)$. With $Z=g_{l,1}(l+1)$, the upper estimate $4U_{l,0}(1)+4\le g_{l,0}(8)$ gives $N(l)+3\le2Z$. As $Z>64$,

$$1000+10(2Z)^4< Z2^Z\le g_{l,1}(Z)\le g_{l,2}(l+1)\le H(l+1).$$

For BBi29 iterate these bounds twice starting at 9. For 7×5, $L_1-1>H(8)>12$, so the remaining twelve iterations beat $H^{[12]}(12)$, while the upper bound is $H^{[13]}(10)<W(13)$. In each case use the polynomial estimate only at the last iteration.

For 6×5, $X=E_{2,4}(1)\ge U_{2,3}(4)>g_{2,3}(3)=H(3)$ since the fourth call in $U_{2,4}(1)$ starts at least at 4. Also $R+1\le4X+4\le g_{3,0}(8)<g_{3,4}(4)=H(4)$, using $g_{3,0}(4)>8$. Apply the last-round bounds at $l=R$.

For BBi28, $v=E_{0,4}(0)>11$ (already $U_{0,2}(x)=2^{2x+3}-2$). Thus $m\ge h^{[10]}(v)>B(10)$ and $R+1<4m+4\le h^{[11]}(8)<B(11)$. We have $z\ge H(R-1)$ and

$$4z+4\le g_{R,0}(4v+4)<g_{R,0}(H(R))\le g_{R,1}(R+1),$$

since $4v+4\le h(8)$. This again gives $\sigma+1\le2Z$ at $l=R$ and $t<H(R+1)$, completing the four bounds.

## 4. The two FOREST machines

These are maxilism's machines built on hzyhhzy's FOREST. The table encoding and forest interpretation are adapted from the [fixed verification materials](https://github.com/maxilism/busy-beaver-research/tree/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-f28-30-34-milestones), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We give the scans in common state names and derive a time bound for each blank start.

BBi30

~~~
1RB------------_0RC------------_2RD---4LC2LG2LC_2LD---3RE---0RH_3LF---4RE2LJ2RE_------3LF0LC0LG_0RD1RD3LG3RH3RH_2RI---4RH4LC2RH_0LC------2LJ---_------4LJ3RD2LJ
ef895a12e83cfa0856c4df16d719ff7c5d25d81cad151bd85fc4fbc938567c77
~~~

BBi31

~~~
1RB------------_0RC------------_0RD------------_2RE---4LD2LH2LD_2LE---3RF---0RI_3LG---4RF2LK2RF_------3LG0LD0LH_0RE1RE3LH3RI3RI_2RJ---4RI4LD2RI_0LD------2LK---_------4LK3RE2LK
b655cf634856db16f8d91b14bd1353d6419d991a58a4f4c7e5ba49747072473f
~~~

### 4.1. Entry and reloading

The sentinel 1 stays at coordinate 0. This table uses physical states.

|BBi30|BBi31|
|---|---|
|$t=3:\quad102[D]0$|$t=4:\quad1002[E]0$|
|$t=34:\quad12[D]0\,3^4$|$t=35:\quad102[E]0\,3^4$|
|$t=59:\quad1\,3^4[G]3\,03$|$t=60:\quad10\,3^4[H]3\,03$|

In the rest of §4 use names $B,K,A,T,S,P,F,R$ for physical C through J in BBi30 and D through K in BBi31. Symbols $Z,O,X,C$ denote blank 0, open 4, shadow 3 and close 2. Here $Z$ denotes a tape letter. Both final checkpoints start the second forest, a six-node chain of width 6.

Suppose $B$ reads a blank at $o$, followed by another blank and $M$ shadows. $B,K$ write two closes and return in $K$ to the first. $K$ changes the first to $X$ and $A$ changes the second to $O$. If a shadow remains, $A$ writes $C$ there, $R$ changes $O$ back to $C$ and returns from $X$ to $K$. These five moves shift the pair right and use one shadow. At the end $A$ writes $X$ on blank and $T$ blanks the last $O$, entering $S$. The $6+5M$ moves produce $X^{M+1}ZX$ starting at $o$, with $S$ on the last shadow before $Z$.

### 4.2. One forest round

Encode an ordered forest of $m$ nodes by opening each node in preorder and closing subtrees when leaving them. Omit the final open and all subsequent closes. If the final depth is $d$ (roots have depth zero), the remaining word $w$ has length $L=2m-2-d$. For a width $h_0>L$ put $s=h_0-L$. The configuration is $wZX^s$, with $S$ on the last letter of $w$. Unprocessed opens can be stored as $X$. A second encoding allows the final pair $OC$ of $w$ to be stored as $CO$, with $S$ two cells further left.

Write $\bar y$ for interchanging opens and closes. Crossing a complete subtree $OyC$ to the left, $S$ leaves $C\bar y O$. Indeed it marks the last close with $X$, processes $y$ by induction, marks the first open with $X$, and sends $P$ right across $\bar y$ swapping each letter. At the right $X$, $P$ writes $O$ and sends $B$ left to swap back across $y$ and replace the first $X$ by $C$. For $y$ empty this is exactly the second encoding.

**Last point a root.** Now $w$ consists of complete subtrees. On the blank or sentinel to their left, $S$ preserves the letter and sends $K$ right into $\bar w$. $K$ turns the first close into $X$, $A$ restores the remainder and writes $X$ on $Z$. Moving left, $T$ turns trailing closes into shadows, blanks the last open and hands control to $S$. This deletes the hidden root, preserving width. If only one other node remained, $w=OC$. Then $T$ meets the leading $X$, blanks it and enters $B$ at $o-1$, followed by one blank and $h_0$ shadows. This ends the forest.

**Last point not a root.** Delete the hidden leaf from its parent tree. Let the resulting parent tree have $b$ nodes and complete word $P_0=OyC$, so $w=UOy$. After $S$ processes $y$ it marks the parent open with $X$. $P$ restores $y$ and writes $C$ on $Z$, $F$ writes $C$ on the first spare $X$, and $R$ swaps letters back to the parent marker. This gives

$$U X[K]\bar y O C X^{s-1}.$$

The $2b$ letters under and after $K$ are the complement of $yCO$. While a spare shadow remains, rotate this word one place left and output the complement of its first letter to the left of the new word, with opens stored as shadows. For a leading $C$, $K$ writes $X$, $A$ swaps the rest, changes a spare $X$ to $C$, and $R$ swaps back to the new $X$. For a leading $O$, $K$ writes $Z$, $P$ swaps the rest and writes $O$ over the spare shadow, and $B$ swaps back to $Z$ and changes it to $C$. Together with the parent marker the output now consists of the first $s$ letters of $P_0^\infty$.

With no spare shadow, a leading $O$ still rotates. $P$ writes $C$ on blank, $F$ returns left from the next blank, and $B$ changes that $C$ to $O$ before swapping back. Let $e$ be the first position **strictly after** $s$ carrying an open in $P_0^\infty$, numbered from 1. At that position $K$ sees $C$, writes $X$, and $A$ swaps the rest and adds $X$ on blank. After $U$ we now have $e-1+2b$ letters of the repeated word and a spare $X$. $T$ removes trailing closes and blanks the last open. For $b>1$ this open lies in the part restored by $A$. For $b=1$ it is the $X$ just written by $K$ and its preceding pair is $XC$ since $s\ge1$. After blanking this $X$, $B$ converts the preceding pair to $CO$, the second encoding.

Thus after $U$ the new forest contains one complete $P_0$ followed by the nodes opened in the first $s$ letters of its repetitions, since positions $s+1$ through $e-1$ are all closes. The last node is hidden. The width is $h'_0=L+e\le3h_0$, as $e\le s+2b$ and $b\le h_0$. At least one node is appended, so a start with at least two nodes can end only at two roots.

Each round costs less than $1000(h_0+10)^2$ transitions. Matching visits at most $h_0$ pairs and the rotation loop runs at most $3h_0+1$ times. Each uses at most two full passes over $3h_0+3$ cells plus at most ten turns or endpoint moves, with a further constant number of scans for setup and cleanup.

### 4.3. Termination and the exact output

Assign a tree the rank $\omega^\beta$ where $\beta$ is the rank of its child forest. The empty forest has rank zero. Add tree ranks by natural sum, i.e. collect all powers in decreasing exponent order. Deleting a root decreases the rank. Replacing a parent tree by copies of its proper pruning and a possible prefix replaces one power by finitely many strictly smaller powers. The decrease persists through every ancestor. Ranks are below $\varepsilon_0$, so each forest ends.

Let $M_2$ be the final width from the six-node chain. The two second forests agree because $S$ preserves either a blank or a sentinel at the left boundary. In BBi30, $o=1$, so the terminal $B$ scans the sentinel and physical C1 is missing. In BBi31, $o=2$, so $B$ scans a blank. The $6+5M_2$ moves in §4.1 load a chain of $M_2+2$ nodes and width $M_2+2$ at $o=1$. Call its final width $M_3$. Physical D1 is now missing. In each case the head stops at zero on $1\,0\,3^{M_i}$, giving exactly $M_i+1$ nonzero cells. All preceding scans above have defined transitions.

## 5. Time on the shifted scale

### 5.1. Comparing indices

For ordinals below $\varepsilon_0$, count one node per power in expanded Cantor normal form, plus recursively the nodes in its exponent. Write this count as $\|\beta\|$. At fixed input $x$, a descent takes a predecessor or the term at $x$ of a shifted fundamental sequence. Two facts suffice.

1. If $\beta<\alpha\le\varepsilon_0$ and $\|\beta\|<x$, descent reaches $\beta$. A successor cannot skip the target. At a limit the next term is strictly above the target. Indeed, in the final power with successor exponent, $x+1$ copies of the lower power exceed the possible multiplicity. For a limit exponent apply the same argument recursively to the first smaller exponent of the target, if needed. At $\varepsilon_0$ the tower $T_x$ exceeds every term with fewer than $x$ nodes. Well-foundedness finishes the argument.
2. For $y>x$, descent at $y$ from $\lambda[y]$ reaches $\lambda[x]$. At a successor exponent exhaust the extra rightmost copies. At a limit exponent use this property recursively inside the exponent. A predecessor step there is realized by expanding the power and exhausting all but one copy, and a limit step is immediate. At $\varepsilon_0$ descend one tower level at a time by the same lifting of the descent from $\omega$ to 1.

All shifted calls increase their input. A descent step cannot increase the function value at that input, by the first call in a successor iteration. Thus fact 2 proves strict input monotonicity by induction on the index. The unshifted sequence at positive $x$ below $\varepsilon_0$ equals the shifted sequence at $x-1$. By fact 2 and induction (using one fewer iteration at successors), $f_\beta(x)\le F_\beta(x)$ through $\varepsilon_0$ with the conventions in §1. No general pointwise ordering by ordinal alone is used.

### 5.2. Paying for each forest round

If the forest rank is $\sum_i\omega^{\beta_i}$ in decreasing order, form a stack $C=\sum_i\omega^{3+\beta_i}$. Define $J(C,x)$ by applying $F_{3+\beta_i}$ from right to left, beginning at $x$, with $J(0,x)=x$. Addition of 3 on the left is strictly increasing as a function of $\beta_i$. The stack therefore decreases strictly with the forest rank. It has at most $4m\le4h_0$ nodes, since the rank counts the $m$ forest points once each.

Expanding the final power of the stack by the shifted fundamental sequence at $x$ preserves $J(C,x)$ whenever its exponent is positive. This is exactly a successor iteration or a limit call. Dropping a final unit cannot increase $J$ by input monotonicity. Thus the same small-target descent as in fact 1 gives $J(A,x)\ge J(B,x)$ when $B\le A$ and $\|B\|<x$.

At the start of a round, with elapsed time $t_0$, use $x\ge t_0+10^6(h_0+10)^2$. Let $C'$ be the next stack in this forest, or zero at exit. Then $\|C'\|\le12h_0<x$. Expand the last power at fixed $x$ until its exponent is 3. Each expansion stays strictly above $C'$ by the limit case of fact 1. Removing that last $\omega^3$ now leaves a stack at least $C'$, because $C'$ has no exponent below 3. Thus

$$J(C,x)\ge J(C',F_3(x)).$$

Here $F_3(x)>100x$ easily covers the round cost $1000(h_0+10)^2$, the new width at most $3h_0$, and even a final reload of cost $6+5h_0$ to width $h_0+2$. Thus $F_3(x)$ meets the next round's inequality with strict slack. Induction on the stack gives a strict bound on the time through exit, including the next reload and its starting budget if required.

For both six-node chains the initial $60+10^6(6+10)^2<n$. Their rank and stack are $T_5$, since $3+T_4=T_4$. Thus $t_{30}<J(T_5,n)=V$. For BBi31, $V$ already covers the third start, so $M_2+2<V$. The third chain has stack $T_{M_2+1}$ and gives

$$t_{31}<J(T_{M_2+1},V)=F_{T_{M_2}}(V)\le F_{T_V}(V)=F_{\varepsilon_0}(V).$$

The last comparison uses fact 1, since $T_{M_2}$ has $M_2+1$ nodes.

### 5.3. A common strict bound

The first five upper endpoints are at most $W(13)$, using $B(11)\le H(11)$. By §5.1 this is below $V$, descending from $T_4$ to $\omega^2+1$ at $n$. For the original tower input of the last two machines, $\alpha+1<T_4$ has fewer than $n$ nodes. Hence

$$V\ge F_{\alpha+1}(n)=F_\alpha^{[n+1]}(n)>f_\alpha(u)=x_*.$$

Indeed the first call is at least $F_3(n)>u$ since $F_2(y)>2^y$. The second exceeds $x_*$. Thus $f_{\varepsilon_0}(x_*)<F_{\varepsilon_0}(V)$. Finally $T_n$ descends at $n$ to $T_4+1$, giving $V<F_{\varepsilon_0}(n)$. For **every** run above,

$$\sigma\le t<F_{\varepsilon_0}(V)<F_{\varepsilon_0}^{[2]}(n)<F_{\varepsilon_0+1}(n),\qquad n=10^{10}.$$

In particular even $F_{\varepsilon_0+1}^{[2]}(n)<F_{\varepsilon_0+2}(n)$, directly by the successor definition. These comparisons use explicit fundamental sequences throughout.
