# The final fifteen cases · one halt and ten infinite runs

Use the original names and start states in [index.txt](index.txt). Outside a displayed word the tape is zero. A bracketed state reads the next cell to its right, so a trailing bracket reads zero. A label such as A2 means one execution of that instruction. Powers denote repetition. [cases.py](cases.py) checks finite entries, sample rewrites and the finite arithmetic used below. The proofs for 544 and for the four open cases are in [boundaries.md](boundaries.md).

## 29 · the disappearing marker

Start in C. Put $X(e,u,b)=2^e1^u2^b[D]0$, with left end $L$, $e=0,1$ and even $b\ge2$. Step 19 gives $X(1,2,2)$ at $L=-2$. To process a block of $v$ twos, D0 B0 B0 then B2 followed by alternating C2 and D2 turn those twos into ones in $v+3$ steps, leaving two new twos. The head reads the last of $s$ leading ones with $1^a2^j$ to its right, initially $(s,a,j)=(u,v,2)$. State D for even $v$ requires $s\ge1$. State C for odd $v$ requires $s\ge2$ and pays two extra steps C1 A1 before each scan.

For $j>0$, D1 crosses $a+1$ cells, then alternating D2 and C2 rewrite $a+2$ cells to the left, giving $(s-1,a+2,j-1)$ in the same state. Cost $2a+3$ before the odd surcharge. At $j=0$ the last $a+1$ D1 steps reach X. Thus a full pass sends $(u,v)$ to $(u-3,v+5)$ at cost $6v+18$ for even $v,u\ge3$ or $6v+24$ for odd $v,u\ge4$. Write $u=6q+r$, **$1\le r\le6$**. After $q$ pairs of passes $v=b+10q$ and the cost is $q(12b+72)+60q(q-1)$.

For $e=1$ the head next reaches the blank just left of the marker with $1^x2^j$ to the right. The rows for $r=1,2$ run $r$ scans then D2. Row 3 completes the even pass then reads C2 at the marker on the odd pass. Rows 4–6 complete the even pass, use $r-4$ odd scans and finish with C1 A2.

|$r$|state / 态|$x$|$j$|steps / 步|
|---|---|---|---|---|
|1|C|$v+3$|1|$3v+7$|
|2|C|$v+5$|0|$5v+14$|
|3|D|$v+6$|2|$7v+27$|
|4|C|$v+7$|2|$7v+28$|
|5|C|$v+9$|1|$9v+43$|
|6|C|$v+11$|0|$11v+62$|

C0 creates a marker ($e'=1$), D0 leaves a blank ($e'=0$). Set $L'=L-e'$. Both scan $x$ ones by B1. For $j=1$ finish with B2 C1 A1 D1 D1 to reach $X(e',x-1,2)$, cost $x+6$ including the first step. For $j=0$ insert B0 B1 before B2, cost $x+8$. For $j=2$ append D2 C2 D2 C1 A1 and four D1 to the $j=1$ path, reaching $X(e',x-2,4)$ for $x+15$.

Exactly 31 returns put the machine in $X(0,40357398,4)$ at step 1526924780697344 with $L=-32$. Now $r=6,v=67262324$. Without the marker the last C1 reads into the missing A0 instead of A2, costing $11v+61$ after the pairs. The result is $1^{v+10}$ at head $L-1$, hence **4,241,457,739,226,329 work steps and 67,262,334 nonzeros**. Filling the hole by 1RZ adds one to each number here.

## 5 · alternating returns

$$
Q(U,k)=U(12)^k1[D]0,\quad M(U,n)=U[A]0\,1^n2,\quad
S(n)=[A]00\,1^n2,\quad P(r)=[A]0(01)^r,
$$
$$J(U,a)=U[D]010\,1^a2,\qquad R(a)=[A]0010\,1^a2.$$

Write $T=A2\,C2$. From $U[A](01)^k$ execute $(A0\,D1)^k A0$ to obtain $Q(U,k)$. From $M(U,2k+3)$ execute $A0\,D1\,A1^{2k+2}T^{k+2}A1$ to obtain $U2[A](01)^{k+2}$. Starting at Q, execute $D0\,B0\,B0\,B1\,B2\,C1\,(A2\,C1)^k$. Now A reads the last cell of $U$, with $1^{2k+2}2$ to the right. With $a=2k+3$ the following direct continuations suffice. $W$ denotes any unchanged prefix.

|$U$|actions / 动作|result / 出口|
|---|---|---|
|$W11222$|$T\,A2\,C1\,A1^3$|$M(W222,a)$|
|$W12222$|$T^2A1\,A0\,D1$|$M(W212,a)$|
|$W2122$|$T\,A1$|$M(W22,a)$|
|101222|$T\,A2\,C1\,A0\,D1\,A1$|$M(1122,a)$|
|102222|$T^2A0$|$J(11,a)$|
|2222|$T^2$|$R(a)$|
|22|$T$|$S(a)$|
|122|$T\,A1$|$M(2,a)$|
|12|$A2\,C1$|$M(\epsilon,2k+4)$|
|112|$A2\,C1\,A1^{2k+5}T^{k+3}$|$P(k+3)$|

Let $Z=D0\,B1\,B0\,B1\,B2\,C1$. For odd $a>0$, $J(U,a)$ uses Z to reach $M(U,a+2)$, then $Q(U2,(a+3)/2)$. For $r\ge2$, $P(r)$ uses $A0\,Z\,A0\,D1\,A1^2$ to reach $11222[A](01)^{r-2}$, then $Q(11222,r-2)$. For $r\ge1$, $M(\epsilon,2r)$ uses $A0\,D1\,A1^{2r-1}T^r A2\,C1\,A0\,D1\,A1$ to reach $122[A](01)^r$, then $Q(122,r)$.

Put $X(t,k)=Q(10\,1^t222,k)$. From $S(n)$ use $A0\,D0\,B1^n B2\,C1\,A1^3 A0$ to reach $X(n-2,0)$. The first three rows then give $X(t,k)\to X(t-3,k+6)$ for $t\ge3$. At $n\equiv3\bmod6$ this ends at $X(1,2n-6)$ and rows 4,1,6 yield $R(4n-1)$. At $n\equiv1\bmod6,n\ge7$ it ends at $X(2,2n-8)$, then rows 1,5 give $J(11,4n-9)$, followed by $Q(112,2n-3),P(2n),Q(11222,2n-2),Q(2222,2n),R(4n+3)$.

Both paths with $m=(a+3)/2$ finish as follows.

$$R(a)\to J(1,a)\to Q(12,m)\to M(\epsilon,2m+4)\to Q(122,m+2)\to Q(22,m+4)\to S(a+14).$$

Step 65 gives $S(9)$ at head $-3$. The two maps $n\mapsto4n+13,4n+17$ alternate residues 3 and 1 modulo six forever.

## 8 · a word invariant

Split the tape as $LR$. Left blocks are $x=12,y=2,z=0$, with a $z$ between consecutive occurrences of $y$. Extend left by infinitely many $z$. Right blocks are 1, 01 and 2, followed by zeros. In $P(L,R)$ state A reads the first right cell and there must be a $z$ after the last $y$ if present. In $a,b$ the corresponding state A,B reads the last left cell. For $a$ additionally require $R=11U$ with U legal. The blank start is $P(\epsilon,\epsilon)$. In the table $s=a,b$ with state $S=A,B$.

|in / 入|actions / 动作|out / 出|
|---|---|---|
|$P(L,1R)$|A1|$P(Lz,R)$|
|$P(L,01R)$|A0 D1|$P(Lx,R)$|
|$P(L,\epsilon)$|A0 D0 B0 B0 B1 B2 C1|$a(L,112)$|
|$P(Lz,2R)$|A2 C0|$b(L,01R)$|
|$P(Lx,2R)$|A2 C2 D1 A1 A1|$P(Lyzz,R)$|
|$a(Lz,11R)$|A0 D1 A1|$P(Lxz,R)$|
|$b(Lz,R)$|B0|$b(L,2R)$|
|$s(Lx,R)$|S2 C1|$a(L,11R)$|
|$s(Lzy,R)$|S2 C0|$b(L,01R)$|
|$s(Lxy,R)$|S2 C2 D1 A1 A1|$P(Lyzz,R)$|

P cannot have a final left $y$, and a final $y$ in the backward cases cannot follow another $y$. Thus the table is exhaustive. In the two rows appending $yzz$, the required separator is already in L by the P condition or the previous separation. Other rows preserve separation by truncating L or appending x and z. Every new a starts its right word with 11. Each legal step uses one to seven working instructions, proving infinite execution even in an endless left scan.
