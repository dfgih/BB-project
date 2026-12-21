# Further infinite runs

Use the tape notation and original names of [the first cases](last.md).

## 41

Step 15 reaches $V(1,3)$ at head 3, where $V(a,n)=1^a2^n[D]0$, $n\ge1$. If $a=0$ the machine reaches C0. Otherwise take the first applicable row.

|if / 条件|$(a',n')$|steps / 步|
|---|---|---|
|$a>n$|$(a-n-1,2n+3)$|$2n^2+2n+6$|
|$a=n$|$(2a-1,4)$|$2a^2+2a+10$|
|$a=1$|$(n+2,3)$|$4n+22$|
|$n-a$ even / 偶|$(2a-3,n-a+6)$|$2a^2-2a+4n+18$|
|$a=2$|$(n+6,3)$|$8n+55$|
|otherwise / 其余|$(2a-5,n-a+10)$|$2a^2-6a+8n+52$|

Execute $D0\,B0^2 B2\,C2^{n-1}C1$. At window $i=0$ and thereafter A reads cell $a-i-1$ of the initial ones (one-based, cell 0 blank), with $1^{2i+1}2^{n-i-1}1\,22$ to its right. While $i<\min(a,n)-1$ alternate A1,D1 right for $2i+2$ cells and return by $A2^{2i+3}$, cost $4i+5$. When $a>n$, the last window has $2n+1$ ones including the head. Write twos across them and use D2 twice. When $a=n$, use $A0\,B1^{2a}B2\,C1\,A1\,D1\,A1\,D2$.

For $a<n$ put $k=n-a-1$. Use $A0\,B1^{2a-1}B2\,C1\,A1\,D1\,A1\,D2^k D1\,A2^{k+5}$. From the initial V this costs $2a^2-a+3n+12$. At $a=1$ the result is $[A]0\,1^{k+5}2$, finished by $A0\,B1^{k+5}B2\,C1\,A1\,D1\,A1$. Otherwise it is $1^{2a-3}[A]1^{k+6}2$. Write twos across the ones. For odd $k$ finish by D2. For even $k$ return by $A2^{k+7}$ and write twos across $k+8$ cells to reach $1^{2a-4}2^{k+8}[A]0$. Execute $A0\,B0\,B1\,B2\,C1\,A2^{k+8}$. At $a=2$ finish from $[A]0\,1^{k+10}$ by $A0\,B1^{k+10}B0\,B1\,B2\,C1\,A1\,D1\,A1$. At $a\ge3$ write twos across $k+11$ cells. These lengths give the table.

[cases.py](cases.py) iterates 936 times to $V(1831,910)$ at step 387385069. For $s=936+4j$ rows 1,6,1,4 now apply in order with all entries positive. The last pair is the first with $s$ increased by four.

$$(2s-41,s-26)\to(s-16,2s-49)\to(2s-37,s-23)\to(s-15,2s-43)\to(2s-33,s-22).$$

## 129, 130

These share one table. Start D takes a single D0 to reach start B shifted right by one. From B the 109th step reaches $Q(14)$ at head 11. Put $Q(m)=1^m[B]0$, $X(p,n,S)=1^p2^n[S]0$. For $m\ge7$ the entry is

$$Q(m)\xrightarrow9 X(m-3,4,A)\xrightarrow{16} X(m-4,7,A)\xrightarrow{22} X(m-5,10,D)\xrightarrow{30} X(m-7,14,A).$$

The first arrow uses B0 A1 D2 A2 C1 A1 D1 A1 D1. At X use A0 B0 A1 D2 A2 if S is A, or D0 B0 A0 B2 C1 if D. Two ones appear on the right. Scan $n$ twos left, writing ones while cycling A,C,D. At $n=4,7$ the scan ends in D on a one, then D1,A1 alternate across $n+3$ cells. At 10 it ends in C, so C1 retreats once before the $n+4$ rightward steps.

For $n\equiv2\bmod3$ the left scan ends in S. If $p>0$, alternate across $n+3$ ones, reducing $p$ by one and increasing $n$ by three. State S switches exactly for even $n$. At $p=0$ the left blank yields $Q(n+3)$ for A and $Q(n+2)$ for D by scanning back with B. Each return costs $2n+8$. Starting with $m\equiv2\bmod4$, the cycle A,D,D,A puts A at $p=0,n=3m-7$. Thus $Q(m)\to Q(3m-4)$ in $77+\sum_{j=0}^{m-7}(36+6j)=3m^2-3m-13$ steps and $m_i=2+12\cdot3^i$.

## 423

Step 12 reaches $[B]1122$ at the origin. Require a word on 1 and 2 starting in 1 with at least one 2, never a lone 2 in final position. Write it either $1^a2\,1^b2U$ or $1^a2\,1^b$ with $b\ge1$ in the latter case. Use $B1^a B2\,C1^{b+2}$ followed by C2 in the former case and C0 B0 B0 B2 C2 in the latter. D reads the last 2 of $1^{a-1}2^m V$ with $(m,V)=(b+2,1U)$ or $(b,1122)$ respectively.

D2 C2 converts pairs 22 to 12 from the right. If $m=2k$, repeat D1 A1 D2 C1 C2 D2 C2 exactly $a-1$ times, replacing 112 by 121 and moving D left one place. D0 returns B to the origin on $12\,1^{a-1}(12)^{k-1}V$. For $m=2k+1$ use the spare D2, then repeat C1 C2 D2 exactly $a-1$ times, replacing 12 by 21 and moving C left. C0 B2 C0 returns B to the origin on $1^a(12)^k V$. The first input type has $m\ge2$ and nonempty V. The second ends in 1122 on return. Thus both outputs qualify and all visits to A read 1.

## 565, 566

The respective entries are $12202[B]0$ at step 19, head 3, and $121202[B]0$ at step 36, head 4. We show $202[B]0$ returns one cell farther right with arbitrary finitely supported left context and blank right tail.

B0 B2 C0 gives $[A]2\,212$. A2 with left neighbor 2 uses C2 to start a B scan on 1. Otherwise A2 C0 or A2 C1 prepends 21 or 11 to the suffix 212. While A retreats, the right word is $W212$ with W nonempty, ending in 1 and containing no 22. On 2 repeat this rule. On 0 with W starting in 1 use A0 to start B. If W starts in 2, A0 B2 C1 changes 02 to 11 and retreats one, preserving the condition. On 1 start the rightward A,D scan. Retreat is finite since at most two blank reads suffice beyond the left support.

B reads blocks $1^j2$ for $j\ge1$. Each $B1^j B2\,C2\,B1$ gives $2^{j-1}02$. The last block is 12 and the previous one ends in 2, giving the required tail. In the A,D scan the first A2 follows D1, whose fresh 2 permits C2 and a B scan starting on 1. If this occurs before the final 212 the previous argument applies. On entering 212 in A, A2 C2 leaves B reading 112, which becomes 202. Entering in D gives D2 D1 A2 C2 B1, again 202. Thus D never sees the final blank.

## 569

At step 156 the head is at 6 on $W_3$, where $W_n=1^n2(12)^n[A]0$. The following local actions begin and end in A. The head starts on the left cell except in the last row.

|in / 入|actions / 动作|out / 出|head / 头移|
|---|---|---|---|
|00|A0 B0 B1 A2 C0|21|−1|
|12|A1 D2 B1 A2 C0|21|−1|
|01|A0 B1|10|+2|
|02|A0 B2 C1|11|−1|
|11|A1 D1|12|+2|
|12|A2 C1|11|−2|

Write $P_i=1^{n-1-i}(12)^{n+1}[A]U_i$ for $0\le i<n$, with $U_0=00$ and $U_i=12\,1^i$ otherwise. Starting at $P_0=W_n$, write 21 by the first or second row, scan $n+1$ pairs left by the last row and, if $i<n-1$, $n+1$ pairs right by the fifth row to reach $P_{i+1}$. The final left scan ends at $R_0$, with

$$R_j=1^j[A]0\,1^{2(n+1-j)}2\,1^{n+j}.$$

For $0\le j\le n$, apply row 3, row 5 repeated $n-j$ times, row 2, and row 6 repeated $n-j$ times. This gives $R_{j+1}$. At $R_{n+1}$ apply row 4 and then row 5 exactly $n+2$ times, giving $W_{n+1}$. Summing the lengths gives $6(n+1)(n+2)$ steps and displacement 2, so $W_n$ occurs at step $2n(n+1)(n+2)+36$ for every $n\ge3$.
