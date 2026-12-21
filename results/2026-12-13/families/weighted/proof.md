# Weighted copying with a single final close

These machines store a forest in the heights of successive peaks. A positive round copies a suffix. When the supply of ones runs out, the copier appends **at most one** further closing symbol. This makes the last open, the marker ending a copy and the first operation of another pass share space. The longer programs use the previous output to manufacture the number of remaining passes.

We prove the first halt and the exact nonzero score $\sigma$. The time $t$ counts executed instructions on a two-way blank tape. Start in physical A at coordinate 0. A transition to Z writes and moves. A missing instruction stops without writing, moving or adding a step. Always $\sigma\le t$. Column counts for BBi include only working instructions. Reuse at a larger budget is indicated explicitly.

Our $F$ and finite-index Veblen functions are those of the [closed-counter foundations](../../background/closed-counter-foundations.md), §2. Put
$$
n=10^{10},\qquad \Phi_i=\varphi_i(0),\qquad
G_0(x)=F_{\Phi_x}(x),\qquad G_1(x)=G_0^{\,x+1}(x).
$$
With $\varphi_\omega(0)[x]=\Phi_x$ we have $G_0=F_{\varphi_\omega(0)}$ and $G_1=F_{\varphi_\omega(0)+1}$. Superscripts on functions denote iteration. For example $\Phi_1=\varepsilon_0$. Section 1 defines a terminal width $P'(K)$, and $A(k)=P'(k+2)-1$. Set $y_i=A^i(0)$ and $X=A^3(5)$. In each row **both** the score and time lie strictly between the displayed bounds.

|Budget|Machine|Lower bound|Exact score|Upper bound|
|---|---|---|---|---|
|5×6|N56B|$F_{\Phi_{14}}(n)+100$|$P'(19)+8$|$G_0(15)$|
|6×5, 7×5|N65B, N65Bto75|$F_{\Phi_4}(n)+100$|$P'(9)+2$|$G_0(5)$|
|5×7|P57B|$F_{\Phi_{23}}(n)+100$|$P'(28)+2$|$G_0(24)$|
|6×6|H66|$G_1(D)+100$|$y_{D+6}+3$|$G_1(D+1)$|
|BBi 28|B28|$F_{\Phi_5}(n)+100$|$W$|$G_0(6)$|
|BBi 29–30|N56Bi|$F_{\Phi_{14}}(n)+100$|$P'(19)+8$|$G_0(15)$|
|BBi 31|Z31i|$F_{\Phi_{118}}(n)+100$|$P'(U+1)$|$G_0(U-3)$|
|BBi 32|X32|$G_0(A^2(5)-3)+100$|$X+3$|$G_0(A^2(5)-2)$|
|BBi 33|X33W|$G_0(y_5-3)+100$|$y_6+2$|$G_0(y_5-2)$|
|BBi 34–40|X34D|$G_1(D)+100$|$y_{D+31}+2$|$G_1(D+1)$|

$W,U$ are the first-pass widths of B28 and Z31i from §3. The two instances of $D$ use $D=X/2-5$ for H66 and $D=y_{30}/2-30$ for X34D. In particular $D>G_0^2(58)$ and $D>G_0^{27}(55)$ respectively. N65Bto75 has an extra unreachable row. N56Bi omits just the last instruction of N56B.

[Machine data](machines.json) give complete tables. Rows in alphabetical order are separated by underscores, columns start at 0. SHA-256 covers the ASCII table alone. The string `logical` renames physical states in order. Thus `GCEFH` denotes **five** states with physical A called G. Run `python -B families/weighted/check.py` at the package root for finite blank runs, short rounds, interfaces and auxiliary arithmetic ([sample output](check.txt)). These checks supplement the mathematical proof. No machine-checked termination or growth theorem is assumed.

Construction and proof by GPT-6.3 Astra. We adapt the copying idea in [maxilism’s NO-S1](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-ulprss-32-39-milestones/PROOF.md) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) with different rounding, symbol sharing, entries and control. The rank and stack argument builds on [hzyhhzy, §§3–6](https://github.com/hzyhhzy/busy-beaver-results/blob/f3f23293802694de374fb91fcd3a6323e4512410/bb24-27-30/README.zh-CN.md) via the foundations.

## 1. Exact operation and termination

For a nonempty list $v$ of nonnegative heights starting with zero, start $w(v)$ with one open $O$. At a difference $d$ append $C^{1+\max(0,-d)}O^{1+\max(0,d)}$, where $C$ is a close. Letters $O,C$ in a word are distinct from state names. A round starts with arbitrary left context, a one-cell fence, then
$$w(v)C^e1^f,\qquad e\ge0,\quad f\ge1,\quad k=e+f,\quad S=|w(v)|+k.$$
H reads the cell just before the last $f$ ones. All cells to the right of the word are blank. In particular, the head fixes the split even if $O=1$. Width excludes the fence. The last height determines the rule.

1. At zero delete the final vertex. Keep the width by making all $k$ trailing cells and the removed open into $k+1$ ones. The closes exposed before them form the next tail $e'$. Deleting the only vertex instead leaves the erased open, with H scanning that zero and $S-1$ ones to its right. This ends the pass at width $S$.
2. At $y>0$ let $p$ be the last earlier point of height $h<y$, $U=w(v_{\le p})$. Delete $U$ and the last open from $w(v)$, then append $CO$ to form the period $J$. With indexing from zero the next word, including all tail letters, is
$$
U(J^\infty)_{<|J|+s}\,1,\qquad
s=k-1+\mathbf1_{\{J[(k-1)\bmod |J|]=C\}}.
$$
Here $J$ starts with $C$, so $1\le s\le k$. Read all final closes as the next $e'$ and set $f'=1$. Since $|U|+|J|=|w(v)|+1$, there are at least $S$ letters before the fuel. The width increases by 1 or 2. The full-closure rule of the foundations keeps appending closes until the first open at or after index $k-1$. A cut inside a run of closes can therefore give different widths.

We give the precise dependency on the foundations, §1. The new word consists of complete periods followed by an arbitrary prefix of a period, with at least one complete period. The underlying tree has each zero as a root. A positive vertex is attached to its last strictly lower predecessor, with edge weight the difference. Use exactly the forest value $V$ of that section, grouping children by equal weights and taking the natural sum over roots. The descent for complete periods applies before truncation. Indeed for $r=y-h$ the block from $p$ through the penultimate vertex repeats with offsets $i(r-1)$ if there are intermediate points. If $p$ is adjacent the period $CO^rCO$ gives two equal heights at each new level. The weight-one case gives parallel copies. For larger weights the removed leaf lowers the weight-$r$ group and all new connections have weight at most $r-1$, covered by closure at the old parent's value.

A cut inside a run of closes merely leaves a vertex prefix and some tail closes. A cut inside a rise keeps the next point with a smaller nonnegative height. To see nonnegativity, after the first close of any new step the subsequent closes can descend at most to the new lower endpoint, and the first open reaches at least the height of the lower endpoint. These cuts amount to discarding later points and lowering the last one. Both operations decrease $V$ by §1. The largest positive rise cannot increase. Thus the rank strictly decreases even with one-close rounding. An isolated zero deletes directly. This gives a finite path of rounds to an empty list from **every** legal triple $(v,e,f)$. Each rule is deterministic, hence the final width is unique. Define $P'(K)$ to be that width at $((0,K-2),0,1)$ for $K\ge2$.

Every round retains all vertices before the last and loses at most one vertex. Thus each whole prefix is visited exactly as a list at some time. After a positive round one can wait for the previous list with its last height lowered by one, already present as a prefix of the first full period. Erasing a point of height $y$ costs at least $y$ positive rounds. The final width is nondecreasing in the initial width for fixed $v$. Indeed $s(k)$ is nondecreasing, so after a positive step the two words before fuel are nested prefixes. On the longer run wait for the shorter list, lowering the last vertex if a rise was cut. Width is still at least the shorter new width. Use induction on $V$ there. The zero case is immediate, as is independence from the split of $k$. These arguments also show $P'$ nondecreasing by lowering its initial last height.

## 2. Why the transitions implement this rule

Use $o$ for the raw open, 3 for a close, 4 and 5 for their queued forms. In the following table the five digits are $o,x,y,g,b$ in order, matching `colors`. The fence $d$ may change between passes. A row label such as `Eo` means a state and the symbol it reads. The three characters on the right are the write, direction and next state. The 26 instructions per fence are obtained directly by renaming the physical tables.

| |$oxygb$|$d$|
|---|---|---|
|N56B, N56Bi|14250|5|
|P57B|25164|6 → 0|
|B28|26541|4|
|Z31i|25641|4 → 0|
|X32|26540|1|
|X33W, X34D|26514|1|
|H66|25410|1|

~~~
C0=yRF  C1=5LE  C3=3LE  C4=xRC  C5=yRC
F0=3LG  F1=4LG  F3=3LG  F4=xRF  F5=yRF
Eo=xRC  E3=1LE  Ex=4LE  Ey=5LE  Eb=3RH  Ed=dRH
Go=4LG  G3=bRC  Gx=4LG  Gy=5LG  Gb=3RH  Gg=oRH
Ho=0LE  H3=1LH  H4=gRF  H5=bRC
~~~

**Matching.** H3 absorbs the $e$ closes, then Ho erases the last open. E scans the untouched word leftward. E3 records a pending close as 1. Eo marks an open by $x$ and sends C right across queued 4 and 5, changing them to $x,y$. C1 matches the leftmost pending close and writes 5. E restores exactly that interval to 4 and 5, including the candidate as 4, and continues left into raw letters or the fence. Pending closes can be separated by already processed strings. They are always to the right of the unprocessed part and separated from true fuel by the erased zero. Thus E on $o=1$ still sees a raw open, and C on 1 here sees a pending close. The crossed interval is precisely the recolored one. The six digits $o,3,x,y,b,d$ are distinct, as are $o,3,x,y,b,g$. The source markers can coincide with ordinary queue symbols but never with a return color. A return stops at its own source even when $g=d$.

**Matching fails.** At the end of a peak of height $j$, the balance (opens minus closes) is $j+1$. After erasure it ends at $y$ for final height $y$. At positive height the first open from the right with no pending close is the $(y-h)$-th open in the rise just after $p$. It brings the balance to $y$, and until the erasure the balance never again drops below $y$. It is the last upcrossing to that level. C0 places a swept close in the gap, F1 appends an open at the first fuel cell. G restores the interval and candidate, crosses the remaining raw opens by Go, and sees precisely the first close of $J$. G3 is the first copy operation. The unmodified prefix is $U$.

**Copy and drain.** G3 or H5 marks a close by $b$ and sends C, H4 marks an open by $g$ and sends F. The return from C1 or F1 restores all intervening symbols and the source (by Eb or Gg). Each operation consumes one 1 and appends its letter to the queue. H then moves to the next source. Thus the target stays $|J|$ positions ahead even when the source itself was appended. There are $k-1$ paid letters. At the first blank an open uses F0 to write a terminal 3. A close uses C0 F0, adding a close before that terminal. G returns via Gy and Gb in the latter case. Once sealed, C3 or F3 simply turns back. Each such trip restores one more source without appending. H3 turns the terminal into the last fuel 1, yielding exactly the next boundary of §1.

**Matching succeeds.** At zero height all symbols pair by nonnegative prefix balances. Ed goes directly to H. An empty queue gives the final gap. Otherwise the first queued symbol is 4. H4 leads to F0 at the gap and drains the entire queue as above. This deletes the final zero and leaves the required tail. In particular no H0 is read inside a round.

**Five symbols.** For N65B and its extension use $o=1$, fence 2, queued letters 4 and 2, sweep colors 1 and 4, markers 0 and 3. Split the return in two states. The full list of 26 instructions used in rounds is
~~~
C0=4RF C1=2LX C2=4RC C3=3LX C4=1RC
F0=3LG F1=4LG F2=4RF F3=3LG F4=1RF
G0=1RH G1=4LG G2=4LG G3=3RC G4=2LG
H1=0LE H2=3RC H3=1LH H4=0RF
E1=2RC E2=2RH E3=1LE
X1=4LX X2=4LE X3=3RH X4=2LX
~~~

E1 places a 2. After C1 the first 2 seen by X is this candidate, since the return path contains only 1 and 4. X2 finishes the match. On failure C0 F1 and G4 G1/G4 restore the new pair and the crossed interval. G2 restores the candidate, G1 crosses remaining opens, G3 starts the period. Closures now return via X3. At the one possible extra close C0 F0 G4, G returns to the marked 3 and takes G3 again. This only sweeps to the terminal, where C3 leads back to X3. It appends nothing further. In the zero case E2 hands off directly, as before. Thus the whole rule still holds, with no E4 in its domain.

For either implementation all intervals stay between the fence and the final cell of the new layout (allowing two spare cells). There are at most $S$ matching trips, at most $2S+2$ copy or drain trips, one extra return and linear scans. Each trip costs at most $2(2S+4)+4$ steps. Thus $60(2S+4)^2$ is ample for one round. Only the fence is needed to the left. Induction along the finite path now proves the exact exit for each pass without any earlier stop.

## 3. Entries and first stops

Each row below is an equality obtained by decoding `table` and following the given number of instructions, starting on blank tape. The fields of `entry` are time, head, left coordinate, prefix, list, $e,f$, in that order. Concatenate the literal prefix at the left coordinate with the §1 word. For an empty list write $0\,1^{f-1}$ instead, with H scanning 0. Thus $f$ **includes the gap** in this case. Everything else is blank. The checker compares all ink, state and head. Its `points` give further absolute checkpoints.

|Machine|Time|Head|Left|Prefix|List|$e,f$|
|---|---:|---:|---:|---|---|---|
|N56B, N56Bi|866|18|−6|25|0,0,16,16|0,1|
|N65B, N65Bto75|2474|14|−4|42|0,6|8,2|
|B28|3190|14|−7|4|0,7,0|2,2|
|P57B|604|12|−3|26|0,1,1,1,0,0|1,1|
|Z31i|824|10|−4|24|0,0,2,1,0|0,1|
|H66|242|8|−1|$52(14)^3 1$|$\emptyset$|0,6|
|X32|159|9|−3|$2(15)^3 1$|0,0,0|0,1|
|X33W|123|5|−2|41|0,1,1|0,2|
|X34D|53|3|−4|$22(16)^2 1$|$\emptyset$|0,1|

**N56B.** Ignore the first zero vertex, reserving its two letters $OC$. While the right forest is nonempty, positive rounds act entirely within it, and deleting a zero agrees with the same operation on it until its last deletion. That deletion leaves just the reserved root and converts the intervening close to a tail close. The remaining deletion costs no width. The right forest starts at $(0,16,16)$ with $(e,f)=(0,1)$. After one round of $P'(19)$ this list has $(1,1)$ instead. Since $J[0],J[1]=C,O$, both next cuts have $s=1$. They meet and agree thereafter. At time 23463 the right list is $(0,15,15,30,30)$ with $e=f=1$. The total terminal width is $P'(19)+2$.

Put $r=P'(19)+1$. From $25[H]0\,1^r$, the five transitions H0 C5 C2 C1 E5 give $225[H]5\,1^{r-1}$. On $[H]5\,1^j$, take $j$ triples H5 C1 E0 to get $3^j[H]5$. Follow H5 C0 F0 G2 G0 H5 C3 E0 to $3^{j+2}[H]3$, then $j+3$ times H3 to the previous cell with $1^{j+3}$ to its right. Each traversal costs $4j+11$. Use $j=r-1,r+2$, then H2. This takes $8r+32$ steps and leaves $21[Z]1^{r+5}$ with head at $-4$. N56Bi stops at H2 one step earlier with $2[H]2\,1^{r+5}$. Both score $r+7$.

**N65B.** The entry $(0,6)$ has width 19 and $(e,f)=(8,2)$. Before round nine of $P'(9)$ the split is $(7,3)$ (§4). The list and total $k$ agree, so the next outputs coincide. Time 2805 gives $(0,5,5,10,10)$ with width 21. For $r=P'(9)-1$ the final $42[H]0\,1^r$ takes H0 X1 X0 E4 to $4241[Z]1^{r-1}$, head 0. This is the first E4 after the entry.

**B28.** At step 3703 the list is $(0,7)$ with $(8,5)$, then $(0,6,6,12,12,12)$ with $(0,1)$ at 4096. At 16841 it is $(0,6,6,12,12)$ with $(13,3)$, of width 37. The exit $4[H]0\,1^{W-1}$ is already stopped by missing H0 at $-6$.

**P57B and Z31i.** At 11685 the former has $26[H]0\,1^{26}$. The latter has width 122 after 250 rounds at step 911847, hence exits with $24[H]0\,1^{U-1}$ for some $U\ge122$. Take $j=26,U-1$ respectively. Use H0 F6 or H0 X4 to get $23[H]4\,1^j$. Each H4 F1 Gg moves the queued 4 one cell right, leaving an open behind. After $j$ triples finish with H4 F0 Gg H3. These $3j+6$ steps give $23\,2^{j+1}1$, H on the last open, with new fence 0 at $-4$ or $-5$. This realizes $P'(j+2)$. In particular P57B starts its second pass at 11769 and reaches $(0,24,24,48,48)$ with width 59 at 82874.

For $j'=P'(28)-1$ the P57B terminal $00[H]0\,1^{j'}$ takes the following 14 steps to $11[Z]12\,1^{j'-1}$, head $-3$.
~~~
H0 F0 G0 E3 E0    H1 C0 F2 G4    H1 C3 E6 H3    H6
~~~
For Z31i, $0[H]0\,1^{P'(U+1)-1}$ takes H0 and stops on missing X0 at $-5$, leaving $[X]04\,1^{P'(U+1)-1}$.

### 3.1. Repeating a pass

Read a remaining program just to the left of $1[H]0\,1^k$, rightmost instruction first. An ordinary instruction, called a ticket, is $1p$. A generator instruction is the single symbol $z$. The table gives the literal digits.

| |$p$|$z$|
|---|---|---|
|X32|5|–|
|X33W|6|4|
|X34D|6|2|
|H66|4|2|

On $1p\,1[H]0\,1^k$, H0 B1 Bp B3 F1 Gb give $123[H]4\,1^k$. As in §3, $k$ triples H4 F1 Gg and H4 F0 Gg H3 finish the setup in $3k+10$ steps in total. The first 1 is now the fence, and the body $23\,2^{k+1}1$ with H on the last open realizes $P'(k+2)$. Thus one ticket replaces $k$ by $A(k)$, leaving the remaining program intact. In particular $A(k)\ge k+3$ by initial width and $A(0)=3$ by two zero deletions. Two tickets produce $A^2(0)=58$, witnessed between times 53 and 225195 on X34D with the intermediate 3 at 81.

For $k>0$ there is a last positive round. Its output contains only zero vertices, since these alone are deleted thereafter. All earlier vertices survive that round, and the old final height minus one also occurs. Thus its input was a nonempty run of zeros followed by a single 1. Its prefix through the last zero has odd length, $J=COCO$, and $s$ is odd. Including the last fuel gives an odd width. Hence $A(k)$ is even for every positive $k$.

On $z\,1[H]0\,1^k$, H0 B1 Bz E3 E1 give $1[H]1^{k+2}$. When $k$ is even, H1 E1 on each pair writes $p1$, giving $1(p1)^{k/2+1}[H]0$ in $k+7$ steps in total. This is exactly $k/2+1$ ordinary tickets followed by the fence and an empty counter. Only even inputs are needed here.

* X32 deletes its three zero roots by step 213, leaving three tickets on 5. It reaches $(0,5)$ at 238 and $(0,3,3,6,6)$ at 1560. Its final counter is $X$.
* X33W reaches $41[H]0\,1^{10}$ at 566 and six tickets on zero at 583. Their result is $y_6$.
* H66 first spends three tickets on 5. The even result $X$ produces $X/2+1=D+6$ tickets on zero.
* X34D starts with two generator instructions and two tickets. The 58 gives 30 tickets at 225260. They give $y_{30}$, again even. This produces $y_{30}/2+1=D+31$ tickets on zero.

There are finitely many generators. Each produces finitely many tickets, and each ticket executes one terminating pass. At the very end, write $Y$ for the final counter. X32 uses H0 B1 on $21[H]0\,1^Y$ to stop on missing B2 with $[B]231\,1^Y$ at $-3$. X33W and X34D take H0 B1 on $01[H]0\,1^Y$ to stop on missing B0 with $[B]031\,1^Y$ at head positions $-3,-5$. H66 takes H0 B1 B5 on $51[H]0\,1^Y$ and ends with $1[Z]31\,1^Y$ at head 0. The listed interfaces use only their stated cells and blank extension. Together with §§1–2 and the exact blank entries, this excludes any earlier halt and proves the score column.

## 4. One-pass bounds under the new rounding

We transfer §§4–5 of the foundations by checking the prefix and cost hypotheses. Write $K=a+4$, $a\ge3$. The first positive round from $(0,a+2)$ gives $(0,a+1,a+1)$, $e=f=1$. The next $a+1$ lowerings take $s=1$ because the second letter of $J$ is open. Each retains the split $(1,1)$ and adds one cell. Deleting the last zero gives $(0,a+1)$ with split $(a+2,3)$ at width $2K+1$. The next period has length $K$, $k=K+1$, so $s=K+1$. Thus after $K$ rounds both rules reach
$$
(0,a,a,2a,2a),\quad e=f=1,\quad S=2a+11,\quad
V=\varphi_{a-1}\bigl(\varphi_{a-1}(1)+1\bigr).
$$
The value follows by grouping the two weight-$a$ leaves at the last vertex of height $a$. We call this the common stage.

### 4.1. Upper estimate, including time

Use the small-target lemma of §2 of the foundations and the descent of §4 there. Given rank $V$ and $x\ge\max(100,S^6,\text{elapsed steps})$, $F_{V+2}(x)$ bounds the remaining computation including elapsed steps and final width. Indeed if $V>0$, $u=F_{V+1}(x)\ge F_2(x)=(x+1)2^{x+1}-1$ covers $(2S+1)^6$ and $x+60(2(S+2)+4)^2$. Since $V'<V$ and the expression size of $V'$ is at most $(2S+1)^2$, we have
$$
 F_{V+2}(x)>F_{V+1}(u)\ge F_{V'+2}(u).
$$
Apply induction. At the empty list $F_2(x)$ also pays for the terminal instructions of §3. For N56B use $S,V$ of the **right** forest only. The extra two cells have already been allowed for in the cost. At the empty right forest pay for one more root deletion and the $8(S+1)+32$ exit there. These are bounded by $60(2(S+2)+4)^2+8(S+1)+32$. No extra vertex is added to the rank.

At input $a$ the special descent from $\Phi_a$ to $V+3$ in the foundations, §4, applies to exactly the displayed value, including at $a=3$. Its first $F_{V+2}$ call is at least $F_3(a)>2^{(a+1)2^{a+1}-1}$. This exceeds the sixth power of the common width and $60(a+4)(2(2a+11)+4)^2$, by the initial case and growth. A second call covers all remaining steps. In particular
$$P'(K)< G_0(K-4)\qquad(K\ge7).$$
For N56B, N65B, P57B and B28 use the actual checkpoints $23463,2805,82874,16841$, with $a=15,5,24,6$ respectively. They already include all startup costs. Their widths $41,21,59,37$ and elapsed steps satisfy the same prepayment since $59^6+82874<2^{63}$. B28 uses the same rank at a larger width.

### 4.2. Lower estimate

The stack construction in §5 of the foundations uses the following properties, all proved for the new rule in §1.

* Each positive expansion exposes the same $U J^\infty$ through at least the first $S$ letters, and raises the width by at least one. Hence for a period of length $M$ beginning immediately after a fixed prefix of length $l$, at least $\lfloor(S-l)/M\rfloor$ complete periods are present. A cut just after a point already realizes that whole vertex, even if the next letter is a close.
* Complete prefixes and every lowering of the last point are attainable by waiting. Discarding a point contributes at least its height in width gain. This proves the same horizontal factor $7/6$ and the same estimate $7M((7/6)^j-1)$ on clearing $j$ full periods of repeated highs and one low. If the first period is kept, it is excluded from $j$.
* The stack proof selects whole vertices at prescribed weighted edges. Its demanded prefixes including the spare root have length at most half the available width. All its translated copies, the adjacent double rises and the extra horizontal copy for a successor argument therefore fit. A terminal cut beyond them cannot change their parents. Its growth of the reserve uses only the preceding complete-period estimate.

For detail on the initial reserve, the common stage first gives $(0,a,a,a)$ at width at least $2a^2+6a+11$ by §5. When lowering the last $a$ successively to $z=a-1,a-2,\ldots$, one may retain the first of $v$ copies and clear the rest for a gain of at least
$$
1+(v-1)(2a+z)+3zv(v-1)/2,\qquad
v\le\left\lfloor\frac{S-1}{2a+6-z}\right\rfloor.
$$
At $a=3$ use $v=4,9$ for $z=2,1$. The successive lower bounds are $47,108,273$, so $A(5)>143$. At $a\ge4$ take $a+2,21,132$ at the first three decreases, then wait until $z=0$ and clear $a+600$ complete copies after retaining the first. Exactly the polynomial checks of §5 suffice (`compare_arithmetic`). This gives $(0,a)$ with width $>10^{40}(2a+6)(7/6)^a$. For $r=a-1$, $x=\max(n,r)$ this exceeds the stack requirement
$$\max\{400(2r+2)^2,\ 8(2r+2)(2x+3)^2(4x+6)\}.$$
Applying the cited stack proof now gives
$$P'(K)>F_{\Phi_{K-5}}(\max(n,K-5))+100\qquad(K\ge8).$$
B28 enters at $a=6$ with width $37>23$ so monotonicity gives the same lower bound as at $K=10$. This finishes the four fixed-width cases.

## 5. Actual iteration counts and elapsed time

**Z31i.** Section 4 gives the lower bound $F_{\Phi_{U-4}}(\max(n,U-4))+100$ for $P'(U+1)$. This is at least the claimed bound because $U\ge122$, using the small-target lemma on $\Phi_{118}$ and monotonicity in the argument. To include the first pass in the upper estimate, every positive round adds at least one cell, so there are at most $U$ such rounds. Between successive positive rounds at most $U$ zeros can be deleted. Thus the time before the final pass is at most
$$824+60(U+1)^2(2U+4)^2+3U+3.$$
At $a=U-3\ge119$ this, plus the first $a+4$ round budgets of §4 and $(2a+11)^6$, is below $a^8<F_3(a)$. Hence $t<G_0(U-3)$.

**Tickets.** Each ordinary ticket obeys
$$
G_0(k-3)+99<A(k)<G_0(k-2)\quad(k\ge6),\qquad
143<A(5)<G_0(3).
$$
For the **last** ticket with input $V$ the right bound $G_0(V-2)$ also includes the entire elapsed time. Indeed the full length including remaining tickets is nondecreasing between ticket boundaries. An ordinary ticket loses two control cells but adds at least three fuel cells. A generator on even $k$ replaces $z1[H]0\,1^k$ by $1(p1)^{k/2+1}[H]0$. The left endpoint stays fixed. The round and interface scans stay inside their final interval up to constant slack. From the respective ticket entries at $213,583,53,242$ of X32, X33W, X34D, H66 to the last ticket, at most $V+80$ fixed cells suffice. Determinism and termination prohibit a repeated configuration. The entire time to this point is at most $583+6(V+80)7^{V+80}$. For $V\ge143$ this plus $3V+10$, the first $V+2$ round budgets and $(2V+7)^6$ is below $2^{10(V-2)}<F_3(V-2)$ by direct exponential comparison. This covers the prepayment in §4.1. It proves both bounds for X32 and X33W with $V=A^2(5),y_5$ respectively, including the strict margin after adding the terminal ink.

**H66.** From $y_2=58$ and the preceding inequalities,
$$
y_4<G_0^2(58)<D=X/2-5,\qquad
X<G_0^3(3)<G_0^3(55)+99<y_5.
$$
Indeed $A(5)>143$ gives $X>G_0^2(140)+99$, and $G_0(j+1)>1000 G_0(j)^7$ for $j\ge3$ by §2 of the foundations. Starting from $y_5>X=2D+10$ there are $D+1$ lower-bound iterations left, enough for $y_{D+6}>G_1(D)+99$. At each step the margin pays for the next subtraction of three. Starting instead from $y_4<D+1$ there are $D+2$ upper-bound iterations including the last-ticket time, so $t<G_1(D+1)$.

**X34D.** The same estimates give $y_{29}>G_0^{27}(55)+99$ and $y_{30}>2y_{29}+60$. Hence $y_{29}<D$ and $y_{30}=2D+60$. Starting at $y_{30}$ leaves $D+1$ lower-bound iterations and starting at $y_{29}$ leaves $D+2$ upper-bound iterations. With the final score correction and time estimate this gives the last row.

## 6. What is compared with the previous machines

The [previous tables](previous.json) pair the complete physical machines and their SHA-256 digests with the **printed lower bounds**, including differing versions on [Main](https://wiki.bbchallenge.org/w/index.php?oldid=12801), [Champions](https://wiki.bbchallenge.org/w/index.php?oldid=12808) and [BBi](https://wiki.bbchallenge.org/w/index.php?oldid=12758), checked 2026-12-13 at 15:03:31 UTC. Here we bound the **actual runtimes** of those tables. No identification of the Wiki's Buchholz fundamental sequences with the shifted Veblen system is required or asserted.

**5×6, 6×5, 7×5, BBi 28–31.** The [previous-machine analysis](../../background/old-weighted-baselines.md) bounds all these times by $F_{\varepsilon_0+1}(n)$ at the common comparison input. All corresponding new lower bounds exceed $F_{\varepsilon_0+1}^{\,2}(n)$, since even $\Phi_4$ descends to $\varepsilon_0+2$ at input $n$ by the small-target lemma. For BBi 30 the same 29-instruction program is used.

**5×7 and 6×6.** The historical S57 and T66 are the exact tables in the foundations, §§3–5. At 330 and 1597 steps they have fences 6 and 0 at $-3,-4$, H at $8,17$, lists $(0,5,5)$ and $(0,18)$ with splits $(1,1)$ and $(0,1)$. Their full-closure widths are $P(8),P(20)$. The cited proof, including the final instructions, gives $t_{57}<G_0(4)$ and $t_{66}<G_0(16)$, hence respectively below $F_{\Phi_4}(n)$ and $F_{\Phi_{16}}(n)$.

**BBi 32, 34 and 36.** The following is a direct comparison with the published maxilism tables. Use the BBi 36 coordinates, symbols and names as reference, so the copying pass is W10 in the foundations, §3. In state order `ACDEFGHI` its 30 transition entries for this argument have columns
~~~
23   0123   0123   12356   01234   01235   23   023
~~~
Reflect both other tapes and reverse all moves. Read the reference states in their tables as `ABCHEDFG` for 32 and `AGHBDCEF` for 34. Read reference digits 0 through 6 as `0132456` and `0136452` respectively. Both write symbols and next states are translated. All 30 entries agree (`old_checks`). The blank starts, in reference coordinates with fence symbol 0 and $e=f=1$ throughout, give

|BBi|Steps|Fence|Head H|List|Width|Maximum rise|
|---|---:|---:|---:|---|---:|---:|
|32|606|−10|12|0,6,3,2,2,2|23|6|
|34|1818|−26|16|0,21,26,20,20|43|21|
|36|1299|3|21|0,4,0,0,0|19|4|

Only 36 has ink to the left, four consecutive ones against the fence. During a pass H0 is unused. In 32 and 34 the exit is the first missing H0 in reference names. For maximum rise $d$ in the table, rank $V$ satisfies $V+3<\Phi_d$ by closure. The three widths have sixth power below $n$, and the rank norm is at most the squared width. Thus the initial pass, including startup, costs less than $F_{\Phi_d}(n)$ by the foundations, §4. This also bounds its output. In particular $t_{32}<F_{\Phi_6}(n)$ and $t_{34}<F_{\Phi_{21}}(n)$.

For 36 let $K$ be the width at any return. From $1[H]0\,1^K$, H0 J1 B0 consumes one left 1, moves the fence one cell left and starts C on the first right 1 with an open immediately before it. By the reflection calculation of §6 of the foundations this reaches the pure $P(K)$ entry in $K^2+6K+8$ steps including these three. In detail C1 E2 E0 F2 F3 set up $OC$, the remaining $K-1$ ones cost $2i+7$ each for $0\le i<K-1$, and closing costs $2K+5$. All $K\ge19$. There are exactly four such returns. The next H0 leaves J on blank and J0 is missing.

Take $z\ge n$ bounding elapsed steps and $K$. For the returned list $(0,K-2)$ let $d=K-2$ and $u=F_{\Phi_d}(z)$. This covers the reflection and $(K+2)^6$, since $u\ge F_2(z)$. The new rank satisfies $V+3<\Phi_d$ and $\|V+3\|<u$. Two small-target descents, first at $u$ and then at $z$ using $\Phi_d+1<\Phi_z$, give
$$
F_{V+2}(u)+1 < F_{\Phi_d}(u)<F_{\Phi_d+1}(z)\le G_0(z).
$$
This pays for the whole next pass, even allowing one final H0. Starting at $F_{\Phi_4}(n)$ and applying this four times gives
$$t_{36}<G_0^4(F_{\Phi_4}(n))<G_0^5(n).$$

For the quantitative separation, put $B(x)=G_0^4(F_{\Phi_4}(x))$. We even have $B(B(n))<G_0^{10}(n)<G_1(n)<G_1(D)$ for X34D. This keeps the inner input $n$ and the four outer calls. For $i=4,16,6,21$ the simpler bounds above satisfy $F_{\Phi_i}^{\,2}(n)<F_{\Phi_{23}}(n)$ by descent to $\Phi_i+1$. P57B directly clears this threshold. So do H66, X32, X33W and X34D, since $G_0(55)>F_{\Phi_{23}}(n)$ by descent at 55 to $\Phi_{23}+1$, whose first iteration already exceeds $n$. These comparisons concern the previous physical runs, including all their startup costs. Higher budgets using unchanged code represent the same witness.
