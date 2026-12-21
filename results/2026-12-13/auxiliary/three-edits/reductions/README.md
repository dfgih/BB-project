# Fourteen cases in the three-edit neighborhood

For these 14 table/start pairs in the fixed-name three-edit neighborhood of Kropitz's four-state, three-symbol machine, 12 halt and cases 496 and 497 run forever. The conclusions apply only to the indicated pairs.

IDs are one-based line numbers in the [original tables and starts](../index.txt). Swapping the named start with A in both rows and destinations gives the corresponding [A-start table and SHA-256 digest](../cases.json). The digest covers the ASCII table with a missing instruction, without a newline. The proofs use the original state names. Rows run from A through D and columns from 0 through 2. Each run starts at the origin on a two-way infinite tape of zeros. At a missing instruction the machine stops without writing, moving or taking a step. An explicit halt replaces that entry by 1RZ, writing 1, moving right and entering Z in one more step. The score counts nonzero cells, so the extra step increases the score by one only on a 0.

Write $Q(U,k)=U(21)^k[B]0$ and $P(U,k)=U(21)^k[D]0$. Brackets precede the scanned cell. Omitted ends are blank, word powers denote repetition and $\epsilon$ is empty. B0 denotes executing the corresponding instruction. Read instruction sequences left to right. Additional notation is local to each section.

Run `python check14.py` here with Python 3.10+ and assertions enabled. The [checker](check14.py) verifies the renamings and hashes, replays all 14 entries from blank in both namings, and checks 2,215 sample transitions, clock arithmetic and finite residue tests. Each sample compares the entire nonzero tape and final state. Fixed-time tests also compare displacement. Very large exponents remain symbolic. The unbounded scans and infinite returns rely on the mathematical proofs below. No Lean verification is claimed.

## Eight halts at B2

The common template is `1RB1RD1LC_b1RB---_c1LA1LD_2LC2RA2RD`, with b and c each occupying three characters. All entries are $Q(1^m,0)$.

|ID|Start|b|c|Entry time|Head|m|
|---|---|---|---|---:|---:|---:|
|470|A|1LC|0LA|5365|117|124|
|471|C|1LC|0LA|5366|116|124|
|475|A|1LC|0RC|1332|56|59|
|476|A|1LC|1RB|1330|56|59|
|477|C|1LC|1RB|1330|56|59|
|492|A|2RC|0LA|5483|117|124|
|493|C|2RC|0LA|5484|116|124|
|494|D|2RC|0LA|45|5|10|

When b is 2RC, B0 C0 A2 on the right blank has the effect of 1LC at a surcharge $\delta=2$. Otherwise $\delta=0$. Expand B0 accordingly throughout this section.

1. From $Q(U11,k)$ use $B0\,(C1\,A2)^k C1\,(A1\,D1)^{k+1} A1$ to reach $P(U1,k+1)$ in $4k+5+\delta$ steps. For $Q(1,k)$ follow the last C1 with $A0\,(B1)^{2k+2}$ instead, reaching $Q(1^{2k+3},0)$ at the same cost.
2. From $P(U11,j)$ use $D0\,(C1\,A2)^j C1\,(A1\,D1)^{j+1} A2\,C2\,D1\,A1\,D1\,A0$ to reach $Q(U(12)^j,2)$ in $4j+10$ steps. For $P(1,j)$ follow the last C1 with $A0\,(B1)^{2j+1}$ to reach $1^{2j+2}[B]2$ in $4j+4$ steps.
3. From $Q(U12,i)$ use $B0\,(C1\,A2)^i C2\,D1\,(A1\,D1)^{i+1} A0$ to reach $Q(U,i+2)$ in $4i+6+\delta$ steps.

Write $(m,k)=Q(1^m,k)$. For $m\ge3$, rules 1 and 2 followed by $k+1$ applications of rule 3 give

$$
(m,k)\longmapsto(m-3,2k+4),\quad
C(k)=4k^2+26k+33+\delta(k+2).
$$

Starting at $k=0$, put $a=\lfloor m/3\rfloor$. After $a$ applications we have $k_a=4(2^a-1)$. The accumulated cost is

$$
T_\delta(a)=\sum_{i=0}^{a-1} C(k_i)=64(4^a-1)/3+(4\delta-24)(2^a-1)-(7+2\delta)a.
$$

Start the clock at the entry time. For remainder 1, add $T_\delta(a)+4k_a+5+\delta$ by rule 1 and restart with $m=2^{a+3}-5$. For remainder 2, rules 1 and 2 give the first missing B2. Add $T_\delta(a)+8k_a+13+\delta$ for the missing-instruction time. The score is $2k_a+5=2^{a+3}-3$.

* From 124 the quotient is 41 with remainder 1. The next value $2^{44}-5$ has remainder 2 and final quotient $(2^{44}-7)/3$.
* From 10 the quotient is 3 with remainder 1. The next value 59 has quotient 19 and remainder 2. For example, 475 starts at 59 and halts in 5864066210292 working steps with score 4194301.

## 490 and 556

|ID|Missing time|Explicit time|Score in both conventions|
|---|---:|---:|---:|
|490|357946985|357946986|32767|
|556|216518761086059691585737489157679147059100488207|216518761086059691585737489157679147059100488208|805950546409752783137454|

Case 490 starts in the original B and swaps A and B for the physical table. Case 556 keeps the original naming. Both finish on a nonzero cell.

### Common suffix

Use $k\ge0$ for 490 and $k\ge1$ for 556. Set $\delta=0,2$ respectively. The two scans

$$
J_{490}(k)=B0\,(C1\,A2)^k,\qquad
J_{556}(k)=B0\,B1\,D2\,D0\,A2\,(C1\,A2)^{k-1}.
$$

take $Q(U,k)$ to C scanning the last cell of $U$ with $1^{2k}2$ on its right in $2k+1+\delta$ steps. If $U$ is empty, C scans the left blank.

For both machines

$$
Q(U1212,k)\to Q(U,k+4),\qquad 8k+20+\delta\text{ steps, displacement }4.
$$

First execute

$$
H(k)=J(k)\,C2\,D1\,(A1\,D1)^k A1\,D2\,D0\,A2\,(C1\,A2)^{k+1}.
$$

Just after D2 we have $U12(21)^{k+1}2[D]0$. The D0 A2 pair and the remaining left scan put C on the last cell of $U12$ with $1^{2k+4}$ on its right. Finish with

$$
C2\,D1\,(A1\,D1)^{k+2} A1\,D0\,A1\,D1\,A0.
$$

to obtain the stated Q without reading $U$.

### 490

For $Q(U11,k)$ follow $J(k)$ with

$$
C1\,(A1\,D1)^{k+1} A2\,C2\,D1\,A1\,D1\,A0,
$$

to reach $Q(U(12)^k,2)$ in $4k+10$ steps with displacement 2. For $k=2a$ and $m\ge2$, apply the common suffix rule $a$ times to get

$$
Q(1^m,k)\to Q(1^{m-2},2k+2),\qquad
t=4k+10+\sum_{i=0}^{a-1}(8(2+4i)+20),\qquad \Delta x=2+4a.
$$

The first nine steps B0 C0 A2 C2 D0 A0 B1 B1 B1 give $Q(1^4,0)$ at head 1. Two doublings give $Q(\epsilon,6)$ at time 73 and head 9. A direct segment of 234 steps with displacement 12 visits

$$
Q(2(12)^5,2),\quad Q(2(12)^3,6),\quad Q(212,10),\quad Q(1^{27},0).
$$

at successive costs 32, 36, 68 and 98. Another 13 doublings give $Q(1,16382)$ at time 357881453 and head 32759. From $Q(1,k)$ use $J(k)$ then $C1\,A0\,(B1)^{2k+1} B2$ in $4k+5$ steps. The explicit halt leaves $1^{32767}$ starting at −7, head 32760. With a missing instruction the final cell remains 2.

### 556

At time 834 and head 36 the configuration is $Q(2^{40},1)$ with left edge −6.

* For $m\ge2$, from $Q(2^m,k)$ append $C2\,D2\,D1\,(A1\,D1)^k A2\,C2\,D1\,A1\,D1\,A0$ to $J(k)$ to reach $Q(2^m(12)^{k-1},2)$ in $4k+12$ steps with displacement 2.
* For $m\ge2$, from $Q(2^m12,k)$ append $C2\,D2\,D1\,(A1\,D1)^{k+2} A0$ to $H(k)$ to reach $Q(2^{m-1},k+3)$ in $8k+19$ steps with displacement 3.
* From $Q(2,k)$ append $C2\,D0\,A0\,(B1\,D1\,A0)^{2k+2} B2$ to $J(k)$ to finish at $2^{2k+2}11[Z]$ in $8k+13$ steps with displacement 1.

Let $a=\lfloor(k-1)/2\rfloor$. The first rule followed by $a$ common suffix replacements costs

$$
4k+12+\sum_{i=0}^{a-1}(8(2+4i)+22)=4k+12+38a+16a(a-1).
$$

with displacement $2+4a$. Odd $k$ gives $Q(2^m,2k)$. For even $k$ one 12 remains. Rule 2 costs another $8(2k-2)+19$ with displacement 3 and gives $Q(2^{m-1},2k+1)$.

Thus a pair of rounds starting at odd $k$ subtracts one from $m$ and maps $k$ to $4k+1$. From $(40,1)$, 39 pairs yield $m=1$, $k=(4^{40}-1)/3=402975273204876391568725$. The time is 216518761086059691585734265355493508047967938395 and the head is at 805950546409752783137445. Rule 3 gives the reported result, with explicit final head 805950546409752783137446 and left edge −8.

## 498 removes four leading ones

Set

$$
I_k=B0\,(C1\,A2)^k,\qquad J_k=D0\,B0\,C0\,(C1\,A2)^k.
$$

From Q and P respectively, these put C on the last cell of $U$ with right words $1^{2k+1}$ and $1^{2k}21$. For $k\ge0$, the first five rules leave the prefix $U$ untouched. The last requires blanks on the left.

|Start|Instructions|End|Steps|Displacement|
|---|---|---|---:|---:|
|$Q(U11,k)$|$I_k\,C1\,(A1\,D1)^{k+1} A1$|$P(U1,k+1)$|$4k+5$|1|
|$Q(U12,k)$|$I_k\,C2\,D1\,(A1\,D1)^{k+1} A0$|$Q(U,k+2)$|$4k+6$|2|
|$Q(U122,k)$|$I_k\,C2\,D2\,D1\,(A1\,D1)^{k+1} A1$|$P(U,k+2)$|$4k+7$|1|
|$P(U11,k)$|$J_k\,C1\,(A1\,D1)^{k+1} A2\,C2\,D1\,A1\,D1\,A1$|$P(U(12)^k,2)$|$4k+12$|2|
|$P(U12,k)$|$J_k\,C2\,D1\,(A1\,D1)^k A1\,D2\,D1\,A1\,D1\,A0$|$Q(U2(12)^k,2)$|$4k+11$|3|
|$P(1,k)$|$J_k\,C1\,A0\,(B1)^{2k+1} B2$|$1^{2k+3}[Z]1$|$4k+7$|1|

In $J_k$, C0 reads a temporary zero on the right. The following C1 A2 pairs stay inside the word.

From $Q(1^m,k)$ with $m\ge4$, $k=2a$, rules 1 and 4 yield $P(1^{m-3}(12)^{k+1},2)$ in $8k+21$ steps with displacement 3. Rule 5 followed by $j$ instances of rule 2 gives

$$
P(U12,j)\to Q(U2,2j+2),\qquad
4j+11+\sum_{i<j}(4(2+2i)+6)=4j^2+14j+11,\quad\Delta x=2j+3.
$$

If $U$ still ends in 12, rule 3 removes another pair and gives $j'=2j+4$. Thus $j_i=6\cdot2^i-4$ for $0\le i\le a$. On the last pass $U=1^{m-3}$ and rule 2 applies instead. The full round ends at

$$
Q(1^{m-4},12\cdot2^a-4),
$$

$$
t=8k+20+\sum_{i=0}^a(4j_i^2+22j_i+26),\qquad
\Delta x=4+\sum_{i=0}^a(2j_i+4).
$$

The new parameter is even.

At time 111, head 13, the machine reaches $Q(1^{14},0)$. The pairs $(m,k)$ are $(14,0),(10,8),(6,188),(2,K)$ with $K=12\cdot2^{94}-4$. Rule 1 now gives $P(1,K+1)$ and the last rule halts, together costing $8K+16$. Summing gives the explicit result

$$
t=75325220824640169166029473078016628018142679308007150502001,\qquad \sigma=2K+6=475368975085586025561263702014.
$$

The final head is at 475368975085586025561263702011 and the left edge is −2. The missing-instruction time and head coordinate are each one less, with the same score.

## 573 removes up to three twos

For $m\ge0$, $k\ge2$ write

$$
S(m,k)=2^m11(21)^k[B]0,\qquad R(U,l)=U(21)^l11[B]0.
$$

At time 74, head 10, the machine reaches $S(2,4)$ with left edge −2. Define

$$
I=B0\,B1\,D2\,A0\,B2\,C1\,A1\,D1\,A1\,D0\,A0,\qquad J_l=B0\,B1\,D1\,A0\,B2\,(C1\,A2)^{l+1}.
$$

$I$ takes $V21[B]0$ to $R(V1,1)$ in 11 steps. In $2l+7$ steps $J_l$ takes $R(U,l)$ to C on the last cell of $U$, with $2l+3$ ones on the right. For $U=V11$, follow with $C1\,(A1\,D1)^{l+2} A1\,D0\,A0$ for a total $4l+15$ steps to $R(V1,l+2)$. Both $I$ and this full R rule displace the head by 3.

From $S(m,k)$ apply $I$ to obtain $R(2^m11(21)^{k-1}1,1)$. The first argument ends in 11 because $k\ge2$. Apply the R rule with $l=1$, then $l=k+2$, passing through $R(2^m11,k+2)$ to $W=R(2^m1,k+4)$ in a total $4k+53$ steps with displacement 9.

From $W$, $J_{k+4}$ puts C on the last 1 of $2^m1$ with $2k+11$ ones on the right. Count the following costs from W.

* For $m\ge2$ append C1 A2 C2 then D0 if $m=2$ and D2 otherwise. Both D instructions are 1RA. Finish with $(A1\,D1)^{k+7} A0$ at $S(\max(0,m-3),k+7)$ in $4k+34$ steps with displacement 2.
* For $m=1$ append C1 A2 C0 to finish at $1[Z]1^{2k+13}$ in $2k+18$ steps with displacement $-2k-12$.
* For $m=0$ append $C1\,A0\,(B1\,D1\,A0)^{2k+12}$ to reach $2^{2k+12}1[B]0$ in $8k+53$ steps with displacement 1. Use $I$, then $J_2\,C2\,D2\,(A1\,D1)^4 A0$ for another 33 steps with displacement 5 to $S(2k+8,4)$.

The full costs and displacements from S are respectively $(8k+87,11)$, $(6k+71,-2k-3)$ and $(12k+139,15)$. Taking the first branch $b$ times costs $b(8k+87)+28b(b-1)$ and increases $k$ by $7b$.

From $S(m,4)$, if $m=3a$ then $a$ such reductions lead to $S(0,4+7a)$ and the restart gives $m'=14a+16$. If $m=3a+2$ one more reduction gives $m'=14a+30$. If $m=3a+1$, the machine halts after $a$ reductions and the final branch. The successive initial values are

$$
2,\quad30,\quad156,\quad744,\quad3488,\quad16298,\quad76078.
$$

The last reductions give $S(1,177517)$ at time 18875888534 and head 355026. The explicit halt has $t=18876953707$, score 355048 and head −11. C0 writes a new 1, so the missing halt has $t=18876953706$, score 355047 and head −12.

## 496 avoids three exceptions

Define $F(b,l,k)=1^b(12)^l(21)^k[B]0$ for $b,l,k\ge0$. Also allow $b=-1$ when $l\ge1$, interpreting $1^{-1}(12)^l$ as $2(12)^{l-1}$. Write $Y(m,k)=F(m,0,k)$. Since B1 and B2 are both 1RB, D on the left blank with a nonzero word $U$ on the right uses D0 and the B sweep to reach $Y(|U|,0)$.

For $m\ge2$, $Y(m,k)$ uses

$$
B0\,(C1\,A2)^k C1\,(A1\,D1)^{k+1} A2\,C2\,D1\,A1\,D1\,A0
$$

to reach $F(m-2,k,2)$. For $m=1$ use $B0\,(C1\,A2)^k C1\,A0$ and sweep right in B to $Y(2k+3,0)$. For $m=0$ the initial $B0\,(C1\,A2)^k$ reaches C0. This is the case to avoid.

### Consuming a 12 pair

For $l\ge1$ put $N=b+2l+2k$. We claim

$$
F(b,l,k)\to
\begin{cases}
F(b-2,l-1,k+3)& b\ge2\ \text{or}\ b=1,\ l\ge2,\\
Y(N+1,0)&\text{otherwise}.
\end{cases}
$$

Start with $B0\,(C1\,A2)^k C2$. D now scans the left neighbor of the rewritten 2. For $b=-1,l=1$ this is blank, so use D0 and sweep right in B. Otherwise the neighbor is 1. Use $(D1\,A1)^{k+1}$ to reach

$$
1^b(12)^{l-1}(21)^{k+1}[D]2.
$$

Each application of D2 D1 A2 C2 takes $21[D]2$ to $[D]211$. After $k+1$ applications and D2, D scans the last cell of $1^b(12)^{l-1}$, or the left blank if empty. Its right word is $2\,1^{2k+2}$.

* If $l=1$ and $b=0$, D is already on the left blank. For $b\ge1$, D1 A2 C2 rewrites the last 1 and the adjacent 2 as 11, leaving D on the preceding cell. This is blank for $b=1$. For $b\ge2$ use $(D1\,A1)^{k+2}D1\,A0$ to reach $F(b-2,0,k+3)$.
* If $l\ge2$, write $j=l-1$. On each 12, D2 D1 A2 C2 acts as $u1[D]2\to[D]u11$ where $u$ is the left neighbor. For $b=-1$ the last unpaired 2 takes D2 to the left blank. For $b\ge0$ after $j$ pairs D scans the last cell of $1^b$ with right word $1^{2j}2\,1^{2k+2}$. For $b=0$ this is the left blank. For $b\ge1$ use $(D1\,A1)^j$ then D1 A2 C2 to obtain

$$
1^{b-1}(21)^{j-1}2[D]1^{2k+5}.
$$

and follow with $(D1\,A1)^{k+2}D1\,A0$ to reach $F(b-2,j,k+3)$.

Whenever D reaches the left blank, exactly $N+1$ nonzeros remain since only the initial B0 added a cell. The right sweep gives $Y(N+1,0)$. This proves the claim without touching C0.

### Return to an all-ones prefix

For $m\ge2k+2$, enter $F(m-2,k,2)$ and consume $k$ pairs normally to obtain

$$
Y(m,k)\to Y(m-2k-2,3k+2).
$$

For $2\le m<2k+2$, the last F operation rewrites the word to ones. Counting it gives $c=\min(k,\lceil m/2\rceil)$ operations, since each ordinary one subtracts two from $b$ and one from $l$. The initial Y to F rule and each ordinary operation add two cells. The last adds one. The result is

$$
Y(m+2k+2c+1,0).
$$

From $Y(M,0)$, after $i$ normal returns, $k=3^i-1$ and $m=M-k$. Take $3^i\le M+1<3^{i+1}$ so that $0\le m<2k+2$ for the first time. The exceptional values $M=3^i-1,3^i,3^{i+1}-2$ give $m=0,1,2k+1$ respectively. Otherwise $c=\lceil m/2\rceil$ and $k$ is even. The return is

$$
Y(M',0),\qquad M'=2M+1+(M\bmod2).
$$

### Excluding the exceptions

At time 168, head 12, the machine reaches $Y(14,0)$. Under the ordinary recurrence, alternating even and odd values satisfy $O_j=2E_j+1$ and $E_{j+1}=4E_j+4$. Hence

$$
3E_j+4=46\cdot4^j,\qquad 3O_j+5=92\cdot4^j,\qquad E_0=14,\quad O_0=29.
$$

An even value could only equal $3^i-1$. For $j\ge1$ this would make $3^{i+1}+1$ divisible by 8, impossible since powers of 3 are 1 or 3 modulo 8. Check $E_0=14$ directly. Either odd exception requires

$$
92\cdot4^j=3^n+5\quad\text{or}\quad 92\cdot4^j=3^n-1.
$$

Modulo $5005=5\cdot7\cdot11\cdot13$, $3^{60}\equiv4^{30}\equiv1$. Checking every $0\le n<60$, $0\le j<30$ gives no solution to either congruence. Thus the recurrence holds inductively, each return is finite and C0 is never reached.

## 497 doubles the number of 11 blocks

Only B2 changes from 496, to 2RB. Let $X=11$ and let $Z$ be a concatenation of blocks $X$ and 2. Define

$$
F(Z,l,k)=Z(12)^l(21)^k[B]0,\qquad Q(Z,k)=F(Z,0,k)
$$

Write $Z^-$ for deletion of the rightmost $X$, retaining any trailing twos.

### Four rules

**1. Rightward D sweep.** The local moves are

$$
V1[D]12\to V2\,1[D]1,\qquad
V1[D]111\to V12\,1[D]1,\qquad
V1[D]10\to V121[B]0.
$$

using D1 A2 C2 D1 A1, D1 A1 and D1 A0 respectively. The first two leave further suffixes untouched and the last requires blanks beyond the word. Thus starting at $V1[D]1$, each following 2 emits 2 and each $X$ emits 12, finally appending 121.

**2. Consuming a pair for $l\ge1$.** We have

$$
F(Z,l,k)\to
\begin{cases}
F(Z^-,l-1,k+3)&Z\text{ contains }X,\\
Q(2^c X^{l-1}2 X^{k+1},0)& Z=2^c .
\end{cases}
$$

Use $B0\,(C1\,A2)^k C2\,(D1\,A1)^{k+1}$ to reach $Z(12)^{l-1}(21)^{k+1}[D]2$. The move D2 D1 A2 C2 takes $u1[D]2$ to $[D]u11$. Repeat $k+1$ times, then D2, then repeat $l-1$ times. D scans the last cell of $Z$ or the left blank, with right word $X^{l-1}2X^{k+1}$.

For $Z=VX2^c$ use D2 across the $c$ trailing twos. Rule 1 turns $V1[D]1\,2^c X^{l-1}2X^{k+1}$ into $V2^c(12)^{l-1}2(12)^{k+1}121[B]0$, the first result. For $Z=2^c$, crossing those twos takes D to the left blank. D0 starts a right sweep in B that preserves the word, giving the second result.

**3. Final $X$.** For $Q(VX,k)\to F(V,k,2)$ use

$$
B0\,(C1\,A2)^k C1\,(A1\,D1)^{k+1} A2\,C2\,D1\,A1\,D1\,A0.
$$

This requires no inspection of $V$ and works even outside the block grammar.

**4. Final 2.** For $a\ge3$ we claim

$$
Q(2^c X^a 2,k)\to F(2^c X^{a-3}2,k+1,5).
$$

There are three returns to B on the right blank. First $B0\,(C1\,A2)^k C2$ puts D on the last cell of $X^a$ with right word $1^{2k+1}2$. Process the first $k$ pairs with rule 1 and use D1 A1 to obtain

$$
2^c X^{a-1}1(21)^{k+1}[D]2.
$$

Use the backward move in rule 2 another $k+1$ times, then D2 D1 A2 C2. D now scans the last cell of $X^{a-1}$ with $X^{k+2}$ on the right. Rule 1 gives $2^c X^{a-2}1(21)^{k+3}[B]0$.

Rule 3 now consumes two ones to give $2^c X^{a-3}1(12)^{k+3}(21)^2[B]0$. The initial and backward moves of rule 2 put D on the isolated 1 with $X^{k+2}2X^3$ on the right. Use $(D1\,A1)^{k+2}$ then D1 A2 C2 to obtain $2^c X^{a-3}(21)^{k+1}2[D]1^9$. Finish with $(D1\,A1)^4 D1\,A0$ as claimed.

### Counting a round

Begin at $Q(2^c X^p 2 X^q,0)$ and set $N=p+q$. Within a round, at $Q(2^c X^u 2 X^v,k)$ put $a=u+v$ and assume for now $a\ge3$. The next $F(Z,l,s)$ has $b$ blocks $X$ in its prefix $Z$.

|Condition|Rule|$b$|$l$|$s$|
|---|---|---:|---:|---:|
|$v>0$|3|$a-1$|$k$|2|
|$v=0$|4|$a-3$|$k+1$|5|

If $b\ge l$, apply rule 2 exactly $l$ times to return normally to Q. Then

$$
(a',k')=
\begin{cases}
(a-k-1,3k+2)&v>0,\\
(a-k-4,3k+8)&v=0 .
\end{cases}
$$

The invariant $2a+k=2N$ persists, $a$ decreases strictly and once $v$ vanishes it stays zero for the rest of the round. If $b<l$, rule 2 exhausts all $b$ blocks and then restarts at

$$
Q(2^{c+1}X^{l-b-1}2X^{s+3b+1},0).
$$

The new count is $l+2b+s=2a+k=2N$. It remains to exclude $a\le2$.

### Excluding small counts

At time 950, head 34, the machine reaches $Q(X^8 2 X^9,0)$. Induct on rounds with $N=17\cdot2^{r-1}$, $r\ge1$. At a hypothetical first small count, all preceding normal returns were valid, hence the current $k$ follows their formulas.

After $i$ normal returns of the first kind $k=3^i-1$. For $a=0,1,2$ this gives respectively

$$
17\cdot2^r=3^i-1,\ 3^i+1,\ \text{or }3^i+3.
$$

The first requires $3^i\equiv1\pmod{17}$. The order of 3 modulo 17 is 16, so $16\mid i$, making the right side divisible by 5. The other two are impossible modulo 8 for $r\ge3$ since powers of 3 are 1 or 3. Direct substitution excludes 34 and 68.

After a further $t\ge1$ normal returns of the second kind, $k=(3^i+3)3^t-4$. For $a=2$ this requires $17\cdot2^r=(3^i+3)3^t$, impossible modulo 3. For $a=0,1$ respectively we would need

$$
17\cdot2^r+d=(3^i+3)3^t,\qquad d=4,\ 2.
$$

Both 2 and 3 have twelfth power 1 modulo $455=5\cdot7\cdot13$. Checking all triples modulo 12 gives the complete list of surviving congruence classes.

|$d$|$(r,i,t)\pmod{12}$|
|---|---|
|2|$(1,0,2),(1,2,1)$|
|4|$(5,1,5)$|

For $r\ge2$ the first row has even $i$, so the right side is divisible by 4 and the left is 2 modulo 4. The second row has odd $i$ and reverses these residues. For $r=1$ the actual $(u,v,k)$ run is $(8,9,0),(8,8,2),(8,5,8),(4,0,26)$. Here $b=1<27$, giving the restart $(25,9,0)$ before any normal return of the second kind.

Thus small counts never occur. Strict descent forces each round to restart in finite time. The machine completes infinitely many rounds and never halts.
