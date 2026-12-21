# Boundary rules · 544 and the four open cases

Use [original table names](index.txt) and [the notation of the final cases](last.md). A finite run up to any bound leaves a case open unless a stopping or infinite continuation argument applies.

## 544 and 547

Put $F(m,j,k)=1^m(12)^j(21)^k[B]0$ for $j,k\ge0$, $Q(m,x)=F(m,0,x-1)$ for $x\ge1$. A negative $m=-1$ with $j\ge1$ deletes the first 1 of the first pair. Both start with A0 reaching $F(1,0,0)$. The two tables differ at D0. Entries below are the next triples. The unused row for 544 will be excluded by induction.

|$(m,j)$|544|547|
|---|---|---|
|$0,0$|C0|C0|
|$1,0$|$(2k+1,0,2)$|$(2k+1,0,3)$|
|$m\ge2,0$|$(m-2,k,2)$|$(m-2,k,2)$|
|$m\ge2,j\ge1$ or $m=1,j\ge2$|$(m-2,j-1,k+3)$|$(m-2,j-1,k+3)$|
|$1,1$|$(2k+6,0,0)$|$(2,0,k+2)$|
|$0,1$|$(1,0,k+3)$|$(2k+5,0,0)$|
|$0,j\ge2$|$(2j-1,0,k+3)$|$(1,j-2,k+3)$|
|$-1,1$|unused / 未用|$(0,0,k+2)$|
|$-1,j\ge2$|$(2j+2k+4,0,0)$|$(2j-2,0,k+4)$|

Here are the action strings to verify the table for arbitrary lengths. U converts the trailing 21 pairs to 11, appends 2 and ends in C on the preceding cell. J converts 11 to 12 to the right. H converts 12 to 11 to the left starting in D on 2. V replaces a final 11 at B0 by two 21 pairs. Define

$$U=B0(C1\,A2)^k,\quad J=A1\,D1,\quad H=D2\,D1\,A2\,C2,$$
$$V=B0\,C1\,J\,A2\,C2\,D1\,J\,A0,\quad L=A1\,D0\,A1\,D1\,A0,\quad Z=D1\,J^{k+2} A0.$$

For $j=0$ use U, then stop at C0 for $m=0$. For $m\ge2$ continue by $C1\,J^{k+1} A2\,C2\,D1\,J\,A0$. For $m=1$ continue by $C1\,A0\,B1^{2k+1}B2\,C1\,J$ then L for 544 or $A1\,D0\,A0\,V$ for 547.

For $j\ge1$, write the prefix as $X12$ and use $U\,C2\,D1\,J^k A1\,H^{k+1}$, leaving $X[D]2\,1^{2k+2}$. Only $m=-1,j=1$ lacks the first 1. For this row in 547 replace the first D1 by D0, leaving $[D]1\,1^{2k+2}$, then do $D1\,J^{k+1}A0$. For the other rows the following continuations give the indicated triples.

* $m\ge0$ begins with $D2\,H^{j-1}$, leaving $1^{2j-2}2\,1^{2k+2}$ to the right of D. For positive m use $D1\,J^{j-1} A2\,C2\,Z$ except at $m=j=1$. There the final Z changes to $D0\,A0\,B1^{2k+5}$ for 544 and $D0\,J^{k+2}A0$ for 547.
* For $m=0$ follow the same opening $D2\,H^{j-1}$ with $D0\,A0\,B1^{2j-1} B2\,C1\,J^{k+2} L$ for 544. For 547 follow it with $D0\,A2\,C1\,A0\,B1^{2k+4}$ at $j=1$ and $D0\,J^{j-1} A2\,C2\,Z$ otherwise.
* For $m=-1,j\ge2$ use $D2\,H^{j-2} D2$ to reach $[D]0\,2\,1^{2j-4}2\,1^{2k+2}$. Finish respectively with

$$D0\,A0\,B1\,B2\,C1\,J^{j-1}A1\,H^j D0\,A0\,B1^{2j+2k+3},$$
$$D0\,A2\,C1\,A0\,B1^{2j-2} B2\,C1\,J^{k+2} A1\,D0\,A0\,V.$$

**544 runs forever.** Step 166 gives $Q(16,1)$ at head 12. If $m\ge2x$, rows 3 and 4 give $Q(m-2x,3x)$ in $x$ returns. For $i\ge0$ put $P=3^{i+2}, r=(P+18i+7)/4,s=P-r-1$. Both r and s start at 4 and increase by $(P+9)/2,(3P-9)/2$ respectively. From $Q(P+2r-1,1)$ triple $i+2$ times to $Q(2r,P)$. This is legal since $m+x$ stays fixed and before each step $3x\le P$. Now apply rows 3, then 4 repeated $r-1$ times, then the zero-m row to get

$$F(0,P-r,3r-1)\to Q(2s+1,X),\qquad X=3(r+1).$$

Here $j=X-s=18i+11$. Again use row 3, then $s-1$ repetitions of row 4. The remaining steps are

$$F(1,j,3s-1)\to F(-1,j-1,3s+2)\to Q(2j+6s+6,1)=Q(4P+2r+8,1).$$

This is the starting form with $i$ increased by one. Neither C0 nor the unused row occurs. **547 is open.** From $(1,0,0)$ its complete integer table reaches $(2,0,10)$ at step 299. It halts exactly when the triple reaches $m=j=0$. The 544 induction does not apply across the changed D0 boundary.

## 545, 546 · one integer trajectory, two clocks

In this section write $Q(U,k)=U(21)^k[B]0$, $P(U,k)=U(21)^k[D]0$, and R for Q whose initial B0 is replaced by 1LC. Let $\eta=0,2$ for 545,546 respectively. D2 here always has left neighbor 1, so D2 B1 B2 in 546 has the effect of D2 in 545. Let $J=A1\,D1$ as before.

* $Q(U11,k)\to Q(U(12)^k,2)$ by $B0(C1\,A2)^k C1\,J^{k+1} A2\,C2\,D1\,J\,A0$. For $Q(U12,k)$ use $B0(C1\,A2)^k C2\,D1\,J^k A1$ to reach $U(21)^{k+1}[D]2$. Continue as $R(U,k+1)$ with surcharge $\eta$.
* R first writes 1LC then uses $(C1\,A2)^k$. With prefix $U12$ continue $C2\,D1\,J^{k+1}A0$ to $Q(U,k+2)$. With $U11$ continue $C1\,J^{k+1}A1$ to $P(U1,k+1)$. With just 1 continue $C1\,A0\,B1^{2k+2}$ to $Q(1^{2k+3},0)$. Empty prefix for Q or R reaches C0 after $2k+1$ steps.
* $P(U,j)$ uses D0 A0 and the first Q rule at $k=0$ to reach $Q(U,j+2)$ in 12 steps. $Q(1,k)$ uses $B0(C1\,A2)^k C1\,A0\,B1^{2k+1} B2\,C1\,J\,A1$ to reach $P(1^{2k+1},1)$.

Write $(m,k)=Q(1^m,k)$, starting at $(1,0)$ after A0. Zero m halts as above. For $m=1$ return to $(2k+1,3)$ in $4k+21$ steps. For $m\ge2$ use the first rule, then consume pairs of 12 blocks via Q and R. Put $h=\lfloor k/2\rfloor$, $i=2+3h$. Cost so far is $4k+10+(30+\eta)h+12h(h-1)$.

|condition / 条件|out / 出口|extra / 另费|
|---|---|---|
|$k$ even / 偶|$(m-2,i)$|0|
|$k$ odd / 奇, $m=2$|C0|$6i+7+\eta$|
|$k$ odd / 奇, $m=3$|$(2i+5,0)$|$8i+13+\eta$|
|$k$ odd / 奇, $m\ge4$|$(m-3,i+4)$|$8i+25+\eta$|

[cases.py](cases.py) reaches node 2472 from node zero with $m=1$ and a 1438-bit $k_*$. The next node is $(2k_*+1,3)$. Writing $y=k+4$ gives $y_0=7$, $y_{t+1}=(3y_t+5(y_t\bmod2))/2$. While ordinary decrements apply the cumulative decrement is $S_t=2t+\sum_{j<t}(y_j\bmod2)$. This phase halts exactly if $S_t=2k_*-1$ for some t, since reaching $m=2$ always leads to C0. Skipping that target gives a reset at 1 or at odd k with $m=3$. **Neither case is decided.**

## 596 · word criterion

In $Y(U,V)$ the tape is UV over 1,2 and D reads the last cell of U or the blank immediately before V when U is empty. Start at $Y(\epsilon,\epsilon)$. Put $K(U)=U21[B]0$. The letter $d$ denotes one symbol.

|in / 入|out / 出|actions / 动作|
|---|---|---|
|$Y(U2,V)$|$Y(U,2V)$|D2|
|$Y(U1,2V)$|$Y(U,11V)$|D1 A2 C2|
|$Y(U1,1dV)$|$Y(U21d,V)$|D1 A1|
|$Y(U1,\epsilon)$|$K(U)$|D1 A0|
|$Y(U1,1)$|$K(U21)$|D1 A1 D0 A1 D1 A0|

From $Y(\epsilon,1^m2W)$ use $D0\,A0\,B1^{m+1} B2\,C1\,A1\,D2\,D1\,A2\,C2$ to get $Y(1^m,111W)$. If V has no 2, insert B0 B1 before B2 with empty W. At $K(U)$ write $U=Z(21)^k$ with maximal k. Then $B0\,B1\,B2\,C1(A2\,C1)^k$ gives $Z[A]2R$ with $R=(21)^{k+1}$.

|$Z$|actions / 动作|out / 出|
|---|---|---|
|$\epsilon$|A2|$[C]0\,1R$|
|$P2$|A2 C2|$Y(P,11R)$|
|$P11$|A2 C1 A1 D2 D1 A2 C2|$Y(P,111R)$|
|1|A2 C1|$[A]0\,21R$|

These exhaust Z since it cannot end in 21. The last row runs forever by $[A]0\,2V\to[A]0\,21V$ via A0 B2 C1 moving one cell left. Thus the machine halts exactly if the orbit reaches $K((21)^k)$ for some k. **Actual reachability is open.**
