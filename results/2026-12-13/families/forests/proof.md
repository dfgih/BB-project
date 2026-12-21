# Forest copying with 24, 25 and 26 instructions

The width left by one forest determines the height of the next. Duo24 does this once, Trio25 twice. Dyn26 also uses a width to decide **how many more forests to run**. It enters the last forest with exactly two markers. This also supplies a witness for a budget of 27 instructions.

Construction, mathematical proofs and finite checks by GPT-6.3 Astra. The method draws on [hzyhhzy's FOREST and ordinal stack](https://github.com/hzyhhzy/busy-beaver-results/blob/f3f23293802694de374fb91fcd3a6323e4512410/bb24-27-30/README.zh-CN.md), [maxilism's F28](https://github.com/maxilism/busy-beaver-research/tree/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-f28-30-34-milestones) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) and Loader3229's use of different codes on the two sides of the head. We change the queue exit, reuse the left sweep to close unmatched opens and install the transitions between forests. The four reference tables in §7 are by Loader3229.

## 1. Tables and claims

The two-way tape starts all zero, in A at position 0. States label rows alphabetically and symbols label columns from 0. An undefined entry stops immediately, without a write, move or extra step. Let $t$ count executed transitions and $\sigma$ count nonzero cells on the final tape. Each witness gives bounds for **both** measures. Table hashes are SHA-256 of the ASCII string on the preceding line, excluding its line ending.

~~~text
Duo24
4LD5RA4RA1LE3LA4LB_0LC1RA3RC---3LB1RC_0LD5RC4RC2LD4RA---_1RD1LB---4RB2LD1LD_---5RB------2LE1LE
d4e07457141aa6d0bd71a93decf1da44fb0cf3ff759f3943f96ec6396a192f06
Trio25
4RE5RB------2LA1LA_---1RE3RC---3LB1RC_0LD5RC4RC2LD4RE---_2RC1LB1RD4RB2LD1LD_4LD5RE4RE1LA3LE4LB
380aa3778f399b0f31bb244a7537f0ee13b91d36a5818748c45cad7745084a5a
Dyn26
5RF---------------_---1RF3RC---3LB1RC_2LD5RC4RC2LD4RF---_1RD1LB1RD4RB2LD1LD_4RF5RB------2LE1LE_4LD5RF4RF1LE3LF4LB
ceb5093685163157c6932c7210e075f9a7ffcccb9aa46d28ab3391a8fba79b05
~~~

Write $f^{[a]}$ for a-fold composition. Our shifted hierarchy is
$$
F_0(x)=x+1,\qquad F_{\alpha+1}(x)=F_\alpha^{[x+1]}(x),\qquad
F_\lambda(x)=F_{\lambda[x]}(x).
$$
Below $\varepsilon_0$, expand coefficients as repeated terms in Cantor normal form. Keep all except the last term and use
$(\omega^{\beta+1})[x]=\omega^\beta(x+1)$ or $(\omega^\lambda)[x]=\omega^{\lambda[x]}$ for limit exponent $\lambda$. Put
$$T_0=1,\quad T_{i+1}=\omega^{T_i},\quad n=10^{10},\quad
\varepsilon_0[x]=T_x,\quad F_{\varepsilon_0}(x)=F_{T_x}(x).$$
Thus each occurrence of $F_{\varepsilon_0}$ can be read directly as the tower-index function. In particular
$F_{\varepsilon_0+1}(x)=F_{\varepsilon_0}^{[x+1]}(x)$. The integer parameters below are fixed by the blank runs in §§2–3. Each machine has its own $Y$.

|Machine|Width bounds|Score and time|
|---|---|---|
|Duo24|$F_{T_4}(n)<H<F_{T_5}(n)$|$F_{\varepsilon_0}(H)<\sigma=Y+2\le t<F_{\varepsilon_0}(H+1)$|
|Trio25|$F_{T_3}(n)<H_1<F_{T_4}(n)$, $F_{\varepsilon_0}(H_1)<H_2<F_{\varepsilon_0}(H_1+1)$|$F_{\varepsilon_0}(H_2)<\sigma=2Y+5\le t<F_{\varepsilon_0}(H_2+1)$|
|Dyn26|$F_{T_{12}}(n)<M<F_{T_{13}}(n)$, $r=M/2+1$|$F_{\varepsilon_0+1}(r-1)<\sigma=2Y+5\le t<F_{\varepsilon_0+1}(r)$|

The proofs here are mathematical. Run `python -B verify.py` in this directory with Python 3.9 or newer. [The checker](verify.py) uses the standard library and [the machine data](machines.json). It verifies the finite checkpoints, all slot counts, short round and transfer identities, and reference-machine samples. The arguments for arbitrary widths, termination and the hierarchy inequalities are given below. No Lean verification is claimed here.

## 2. One forest

A round starts with the whole nonblank word
$$1^q\,w\,4\,3^s,\qquad q,s\ge1,\qquad h=|w|+s,\quad S=h+1.$$
B reads the last letter of $w$, or the last marker 1 if $w$ is empty. In $w$, 5 opens a parenthesis and 4 closes one. No prefix has negative balance (opens minus closes). Append one implicit open and close all remaining opens. This gives an ordered forest, with vertices in opening order and roots at depth 0. For instance the depths $012$ describe a chain of three vertices. An empty $w$ leaves a single root and ends the stage. A stage starts with $w=5^a$ unless otherwise specified. Write $G(a,s)$ for its final $h$ and $R(a,s)$ for its time, excluding transfers. These functions use the machine's own rule for C0.

We use $O,C$ for parentheses in words. In instruction strings C is a state. To state the common program, let $X$ translate rightwards and $Z$ return leftwards after copying an open. They denote physical states as follows.

| |$X$|$Z$|C0|
|---|---|---|---|
|Duo24|A|E|0LD|
|Trio25|E|A|0LD|
|Dyn26|F|E|2LD|

Here $Z$ is an ordinary state. The 22 instructions used inside rounds are precisely the following, where $p=0,0,2$ respectively. Dashes in this **restriction** mark unused entries.

~~~text
       0    1    2    3    4    5
B      -   1RX  3RC   -   3LB  1RC
C     pLD  5RC  4RC  2LD  4RX   -
D      -   1LB   -   4RB  2LD  1LD
X     4LD  5RX  4RX  1LZ  3LX  4LB
Z      -   5RB   -    -   2LZ  1LZ
~~~

### Matching and deleting a root

B sweeps left. B4 leaves a 3 waiting for its match. B5 leaves a marker 1 and sends C over the processed pairs, translating 1,2 to 5,4. C3 cancels the first waiting 3 by writing 2. D restores the intervening letters as 1,2 and D1 resumes B on the left. Pending 3s can be separated by paired words. The inner letters crossed on a match are all paired, since C stops at the first 3. Thus ordinary matches in a prefix $v$ cost
$$D(v)=\sum_{(i,j)\ {\rm matched}}2(j-i+1),$$
including the B4 at each closing endpoint. Unmatched opens are charged separately.

For nonempty balanced $w$, B1 at the boundary sends $X$ across all the paired letters. $X4$ turns the separator into fuel, then turns each of the $\rho$ trailing closes into fuel. $X5$ hides the last open by writing 4 and passes control to B. The output prefix ends just before that open, $s'=s+\rho+1$, $h'=h$, and the cost is $D(w)+|w|+\rho+3$. This deletes the implicit last root.

### Copying the parent

Otherwise split $w=UOv$ at the last unmatched open. The suffix $v$ is balanced. Define
$$P=OvC,\quad m=|P|,\quad V=P^\infty,\quad V_i=V[0:i].$$
Slices start at index zero and omit the upper endpoint. After matching $v$, B5 marks the parent. C translates $v$, C4 preserves the separator and $X3$ spends a fuel cell to write 1. $Z$ restores $vC$ and $Z1$ writes 5 at the parent marker. B now sees the queue $vCO$ coded by 1,2. There are $s-1$ fuel cells left.

An open uses B1, $X$ across the rest of the queue, $X3$ to append 1, then $Z$ back to the open marker. A close uses B2 to leave temporary 3, C across the queue, C3 to append 2, then D back to D3, which restores 4. Each operation, including the first parent copy, costs $2m+1$. After $s$ such operations the left part is $UV_s$ and the queue is $V[s:m+s]$.

Let $j$ be the number of consecutive closes starting at index $s$ of $V$. Then $j<m$. Each such close still uses B2 and C, now reaching C0. Duo24 and Trio25 leave a blank, shortening the queue by one. Dyn26 appends a close, keeping the length fixed. On the first open, B1 marks it, $X$ crosses the remaining letters, $X0$ writes separator 4 and D restores the queue. D1 leaves its leading 1 in place and returns B to the last letter on the left. Set $\delta=0$ for Duo24 and Trio25, $\delta=1$ for Dyn26. At this point the left prefix $L$, right queue $Q$ and combined word are
$$L=UV_{s+j},\quad Q=V[s+j:m+s+\delta j],\quad
LQ=WC^{\delta j},\qquad W=UPV_s.$$
The extra letters in Dyn26 repeat the $j$ closes. The queue begins with an open. It is already coded as processed letters and **need not be balanced**.

B now matches in $L$. This is a valid prefix since $V$ consists of balanced periods. Each of its $b$ unmatched opens sends C through the entire processed part and across $Q$ to the separator. C4, $X0$, D4 add one coded close and move the separator one position to the right. D returns to the marked open and D1 resumes the left sweep. There is no search for partners inside $Q$. In particular D reads only 1,3,4,5 and $Z$ cannot cross its marker. When B reaches the boundary 1, the word to its right is $WC^e$ in paired code followed by 4, where $e=b+\delta j$. The balance of $W$ is $b+j$, so this is a legal prefix even if some opens remain unmatched.

Let $\rho$ count trailing closes of $W$. The final B1 and $X$ sweep hide its last open, which lies in the queue part. The new visible prefix ends just before that open, and
$$
s'=1+\rho+e,\qquad h'=h+1+e,\qquad |W|=S,\qquad S+1\le S'\le 2S+1.
$$
In Dyn26, $h'=|W|+\operatorname{bal}(W)=2\#_O(W)$ is even. Deletion preserves width, so the final $h$ of any stage with a copying round is even in Dyn26.

For an exact clock, number unmatched opens of $L$ from right to left, at zero-based positions $i_a$ for $0\le a<b$. Put $\ell_a=|Q|+|L|-1-i_a+a$. The cost is
$$
\begin{aligned}
D(v)+s(2m+1)&+\sum_{i=0}^j\big(2(m-(1-\delta)i)+1\big)+D(L)\\
&+\sum_{a=0}^{b-1}(2\ell_a+5)+|W|+2e+\rho+3 .
\end{aligned}
$$
The first sum includes the unpaid open. Each unmatched open crosses $\ell_a$ letters in both directions and pays five further steps. The last sweep translates $|W|+e$ letters and crosses $\rho+e$ trailing closes. Either kind of round costs less than $1000(S+10)^2$ by these formulas.

### Why B3 is unnecessary

Ordinary raw words use only 5,4. The waiting 3 left by B4 is already on the processed side. The 3 written by B2 is replaced by 4 at D3 before B proceeds to the next queue letter. Each subsequent return scan stops at its own marker. The first revisit of a cell restored by D3 is therefore B reading the raw close during the sweep of $L$. Even an earlier implementation with D3 writing 3 and B3 executing the same action as B4 would resolve the difference on just that visit. The 3s made by $X4$ are to the right of the new separator. This proves the saving for the specified round entries. The blank prefixes are checked on the actual tables and §3 lists the out-of-round paths. No equivalence for arbitrary tapes containing 3 in the raw word is assumed.

### Termination and prefixes

Give each tree value $\omega^\beta$, where $\beta$ is the natural sum of the values of its children. Natural sum pools the Cantor terms and sorts them in nonincreasing order. Use the same sum over roots. On a copy, the last leaf's parent changes from $\omega^{\gamma+1}$ to finitely many copies of $\omega^\gamma$, the last possibly cut short. Indeed, restoring the hidden open and closing the word gives exactly the forest of $W$. The rank strictly decreases, also through the ancestors. Deletion drops a root. Well-ordering below $\varepsilon_0$ ends each stage.

Every round preserves the whole preorder prefix except possibly the last vertex. Therefore every nonempty vertex prefix of the current forest eventually occurs as the entire forest. We can wait for it, without decreasing width. The first new vertex in a copy is at the depth of the old parent. Waiting for just that vertex after the preserved prefix lowers the final depth by one. Each lost positive-depth vertex costs at least one increase of width. A final lone root may be dropped conceptually at no cost.

## 3. Markers, exits and full clocks

The finite blank starts, in physical states, are as follows. The left coordinate is that of the first 1. The last column is the first step by which **all** defined instructions have executed.

|Machine|Step|Head|Left|Entire word|Coverage|
|---|---:|---|---:|---|---:|
|Duo24|203|B at 1|−7|$1^3 5^6 4\,3^6$|106|
|Trio25|189|B at 3|−7|$1^6 5^5 4\,3^2$|367|
|Dyn26|42|B at 0|−4|$1^3 5^2 4\,3$|64|

At stage end the configuration is $1^{q-1}[B]14\,3^h$. A bracket precedes the scanned cell. In the following instruction lists, powers repeat the indicated instruction or block.

**At least two markers.** Do B1 X4 X1 X3 Z5 Z1, giving $1^{q-2}5[B]11\,3^h$. Next do $(B1\,X1\,X3\,Z5\,Z1)^h$, then B1 X1 X0 D5 D1. B now reads the last of $h+1$ opens preceding 114. For $i=0,\ldots,h$, the processed part is $1^{i+2}2^i4$. Use
$$ B5\,C1^{i+2}C2^i\,C4\,X0\,D4^{i+1}D5^{i+2}D1 $$
to enclose it in one more pair before the separator. The result to the right of B is $1^{h+3}2^{h+1}4$. The elapsed time is
$$J(h)=6+5h+5+\sum_{i=0}^h(4i+9)=2h^2+16h+20.$$
With exactly two markers in Trio25 or Dyn26, B now reads the undefined B0. With $q\ge3$, execute $B1\,X1^{h+3}X2^{h+1}X4^{h+2}X5$. This adds $3h+8$ steps and starts the next stage with
$$1^{q-2}5^{h+2}4\,3^{h+2},\qquad I(h)=J(h)+3h+8=2h^2+19h+28.$$
B reads the last 5. This transfer converts the previous width into both a new chain length and an initial fuel supply.

**One marker.** B1 X4 X1 X3 Z5 give $[Z]0\,11\,3^h$. Duo24 stops on its first E0. In Dyn26 take the old marker as relative position 0. For $0\le i<h$, use
$$Z0\,X2^iX1^{i+2}X3\,Z5^{i+2}Z4^{i+1}$$
to change $[Z]0\,2^i1^{i+2}3^{h-i}$ to the same form with $i+1$, shifting the head left by one in $4i+7$ steps. Finally use
$$ Z0\,X2^hX1^{h+2}X0\,D5^{h+2}D4^{h+1}\,D0\,D2^{h+1}D1\,B1\,X1^{h+2}X4\,X5.$$
Just before D0 the tape is $[D]0\,2^{h+1}1^{h+2}4$. D0 and the $h+1$ uses of D2 write $h+2$ ones. D1 steps back to the last new marker. The final tape is $1^{h+2}5^{h+1}4\,3$, left coordinate $-h-2$, B at $h$. This costs
$$K(h)=5+\sum_{i=0}^{h-1}(4i+7)+6h+15=2h^2+11h+20.$$

**Duo24.** Set $H=G(6,6)$ and $Y=G(H+2,H+2)$. The marker counts are 3 and 1. E0 stops at $-8$, followed by $11\,3^Y$. Thus
$$t=203+R(6,6)+I(H)+R(H+2,H+2)+5,\qquad \sigma=Y+2.$$

**Trio25.** Set $H_1=G(5,2)$, $H_2=G(H_1+2,H_1+2)$ and $Y=G(H_2+2,H_2+2)$. The counts are 6, 4, 2. B0 stops at $-8$, followed by $1^{Y+3}2^{Y+1}4$. Thus
$$t=189+R(5,2)+\sum_{i=1}^2\big(I(H_i)+R(H_i+2,H_i+2)\big)+J(Y),\qquad \sigma=2Y+5.$$

**Dyn26.** The first twelve round endpoints are at steps
$85,159,218,250,276,297,388,422,450,472,488,498$.
Now $h=12$, B at $-2$. The transfer $I(12)=544$ gives $1\,5^{14}4\,3^{14}$ at step 1042, left end $-4$, B at 10. The second stage has a copying round, hence its final width $M=G(14,14)$ is even. The one-marker routine runs once. It gives $M+2$ markers and starts the first of
$$r=M/2+1,\qquad (a_1,s_1)=(M+1,1),\qquad
h_i=G(a_i,s_i),\quad (a_{i+1},s_{i+1})=(h_i+2,h_i+2)$$
further stages. Stage $i$ of these has $M+4-2i$ markers. The final count is 2, so the one-marker routine cannot repeat. Set $Y=h_r$. The first missing entry is B0 at $-M-7$, followed by $1^{Y+3}2^{Y+1}4$. We have
$$t=1042+R(14,14)+K(M)+\sum_{i=1}^r R(a_i,s_i)+\sum_{i=1}^{r-1}I(h_i)+J(Y),
\qquad \sigma=2Y+5.$$

Each stage and each list of stages is finite. Since a step creates at most one new nonzero cell, $\sigma\le t$.

## 4. Lower bounds from the actual runs

We use only prefixes that occur on the run. The available width for a root after $p$ vertices in earlier complete roots is $u=S-2p$. Closing these earlier roots uses exactly $2p$ letters.

### Clearing a root beginning with depths 012

Suppose $u\ge8$. Wait for the prefix ending with just 012 in this root. Copying at depth 2 gives at least $\lfloor(u-1)/2\rfloor$ vertices of depth 1, since the period after the first open is $OC$. Wait successively for depths $0\,1^j$ with $j=\lfloor u/4\rfloor,\ldots,2$. At current available width $v\ge u$, copying the parent of the last 1 gives at least $q=\lfloor v/(2j)\rfloor\ge2$ complete periods. Each is a root with $j-1$ children. Before only the first remains we gain at least
$$1+(q-1)(j-1)\ge qj/2>v/6,$$
since $v<2j(q+1)\le3jq$. Thus when the root is cleared, the available width exceeds
$$u(7/6)^{\lfloor u/4\rfloor-1}.$$
For $u\ge512$ this exceeds $100u^2$. Check $512$ through $515$ using $(7/6)^{127}>100\cdot515$ and then advance four at a time.

### Realizing a function stack

A root represents an invocation $F_\alpha$. Its selected children encode the Cantor powers of $\alpha$ in order, one vertex per power $\omega^\beta$, with the selected children of that vertex recursively encoding $\beta$. All roots are selected, all selected edges are actual parent-child edges. Each root begins with 012, with those first vertices of depths 1 and 2 left unselected. The rightmost root executes first. For argument $x$ and **all** actual vertices counted by $N$, maintain
$$S\ge\max(1024,16(x+2)(N+1)).$$

* For $\alpha=0$, clear the last root and increase $x$ by one.
* For a successor, wait until the last selected child, a leaf in the selection, ends the entire forest. Copying its parent gives $x+1$ copies of the root without that leaf, ignoring later material. This implements the $x+1$ invocations of the predecessor function.
* For a limit, follow the last power into its exponent as long as necessary. At a power $\omega^{\beta+1}$ wait until the final selected leaf for the $+1$ ends the forest. Keep $x+1$ copies of its parent with that leaf removed, now at a nonroot vertex. This realizes precisely the basic sequence in §1.

Here is why the copies fit and the size allowance renews. The retained prefix has $N'\le(x+1)N$ actual vertices. The word $W$ has length $S$ in every copy. Even the next copy's initial vertex, or its initial 012 if a root, fits within $2((x+2)N+3)<S/2$ letters. For a nonroot next copy, wait for its first vertex alone after the retained prefix. Lower it to depth 1 and expand there. This copies the containing root, which still begins with 012. The same length bound allows the retained prefix and the next root's 012. Now clear that extra root. All these truncations use the waiting property in §2. When clearing either this root or a zero invocation, at least $S/2$ is available. The preceding estimate gives new width greater than $S^2$, enough for the displayed invariant with $N'$ and argument at most $x+1$. Even the final zero invocation earns $S'>S^2$ before the lone root is dropped, so $h=S'-1$ strictly exceeds the returned argument. Thus a single encoded $F_\alpha$ with this allowance gives final $h>F_\alpha(x)$.

Write $P_d=(0,1,\ldots,d-1)$ for a depth list. If we have $P_d$ followed by an extra depth at least 2, lower the extra vertex to 2. With sufficient width, expanding that 2 gives two copies of $(1,\ldots,d-1)$ under the root. Select the entire second copy and leave the first unselected. This encodes $T_{d-2}$ in $2d-1$ actual vertices, so the allowance above suffices both for the copies and for the stack.

### Starting the three estimates

The checker verifies the following endpoints from blank tape. The first three roots in each row all start with 012.

|Machine|Round|Total steps|$S$|Sizes of first three roots|Beginning of first root|
|---|---:|---:|---:|---|---|
|Duo24|160|439071|469|79, 76, 72|01234555|
|Trio25|180|207548|244|31, 25, 23|012343|

Wait until only the first three roots remain. Clearing the third begins with at least 159 or 132 available letters respectively. Even $132(7/6)^{32}>13200$. Clearing the second now gives more than $10^{20}$ available letters. Use $P_6,5$ or $P_5,3$ in the first root, respectively, at $x=n+1$. This proves $H>F_{T_4}(n)$ and $H_1>F_{T_3}(n)$.

In Dyn26 the first round of the second stage ends at step 1997 with $S=43$, depths $P_{14}$ followed by seven extra 13s. Lower the last 13 to 1, gaining at least 12. On copying at 1 the first tree takes 40 letters and another 14 opens fit. The width is now at least 56. Clear the right $P_{14}$ with available width at least 16. Each original depth $i$ requires at least $i$ increases, by waiting through its successive reductions before removing it. These intervals are disjoint, so the gain is at least $1+\cdots+13=91$. The first tree retains six extra 13s. Repeat the lowering and copying. Width is at least 160 and the left tree takes 38 letters, leaving at least 122. Since $122(7/6)^{29}>1220$, doing this a third time and clearing the right chain gives width greater than $10^{20}$. Use $P_{14},13$ with $x=n+1$ to get $M>F_{T_{12}}(n)$.

### Large stages

For $w=5^d,\ s=d$ with $d$ large, the first round uses period $OC$. It gives $P_d$ and $\lceil d/2\rceil$ extra copies of depth $d-1$, with $S=3d+1$ for Duo24 and Trio25. In Dyn26 the same formula holds here because $d$ is even. Wait for $P_d,d-1,d-1$, lower the last vertex to 1 and copy. Width before copying is at least $4d-1$. The first tree costs $2d+2$ letters, and another $d$ opens fit. Clear the right $P_d$ with at least $2d-2$ available letters. The resulting width exceeds $100(2d-2)^2$. Now $P_d,d-1$ with $x=d-1$ meets the allowance. The stage ends with width greater than $F_{T_{d-2}}(d-1)>F_{\varepsilon_0}(d-2)$.

The first stage after Dyn26 makes markers has $d=M+1$ and only one fuel cell. Its first round gives $P_d,d-1$, $S=2d+3$ and fuel $d+1$. The next period is $OOCC$ after $d-2$ initial opens. The balance of $W$ is at least $d-2$, hence $S'\ge3d+2$. Keep the first period and two more opens to obtain $P_d,d-2,d-1$. Lower the last vertex to 1, gaining $d-2$, and copy. Again the left tree takes $2d+2$ letters and the right $P_d$ has at least $2d-1$ available. Clear it and use $P_d,d-2$ with $x=d-1$. Therefore $h_1>F_{\varepsilon_0}(M-1)$.

## 5. Upper bounds including all elapsed time

Write $\alpha\to_x\beta$ for one predecessor step or the limit step $\alpha[x]$, at fixed positive $x$. Let $\|\alpha\|$ count powers recursively in its Cantor expression, with multiplicity. Three elementary facts will be useful.

1. A limit $\lambda>\beta$ with $\|\beta\|<x$ satisfies $\lambda[x]>\beta$. Strip their common leading powers. If the first difference is before the last power of $\lambda$, those larger powers persist. At the last power, a successor exponent gives $x+1$ copies, more than the target can have. A limit exponent uses induction on the exponent. Consequently any smaller target of norm $<x$ is reached by fixed-$x$ descent.
2. The functions increase their arguments, and $\alpha\to_x^*\beta$ gives $F_\alpha(x)\ge F_\beta(x)$ directly from the defining equations. They are strictly increasing in the argument. For the limit case of this last induction, $\lambda[x+1]\to_{x+1}^*\lambda[x]$. At a successor exponent remove the one extra copy, and at a limit exponent lift the corresponding descent. Lifting a predecessor step through $\omega^\cdot$ means taking the basic sequence and erasing all but one copy, while a limit step lifts directly. Descent in a final summand preserves the preceding Cantor terms. This also gives $T_{x+1}\to_{x+1}^*T_x$ by lifting $\omega\to_{x+1}^*1$, so $F_{\varepsilon_0}$ is strictly increasing.
3. Put $L_0(c)=c,\ L_{j+1}(c)=\omega^{L_j(c)}$. For integers $a>b\ge1$, $L_j(a)\to_x^*L_j(b)+1$. Start with natural numbers. At each lift, first reach $\omega^{B+1}$ with $B=L_{j-1}(b)$, then $\omega^B(x+1)$. Keep the first term and reduce the nonempty tail to 1. This avoids needing a small norm for a tower of variable height.

For a forest whose rank has terms $\omega^{\beta_i}$ in decreasing order, use a time bound indexed by
$$C=\sum_i\omega^{3+\beta_i}.$$
This is strictly order-preserving and $\|C\|\le4N$. For any index $C$ write $\mathcal J(C,x)$ for applying $F$ at the successive exponents from right to left, starting at $x$. The empty index returns $x$. A fixed-$x$ limit expansion of $C$ preserves $\mathcal J$ by the successor or limit clause of $F$. Removing a final 1 cannot increase it. Thus $\mathcal J(C,x)\ge\mathcal J(D,x)$ if $D\le C$ and $\|D\|<x$.

Keep $x\ge t_{\rm elapsed}+10^6(S+10)^2$. The next round has index $C'<C$ and $\|C'\|\le4(2S+1)<x$. Expand at fixed $x$ until the final exponent is 3. Descent is finite, and no exponent can jump below 3 on the way, by fact 1 for limit exponents. Each expansion stays strictly above $C'$. The result is $B+\omega^3$ with $B\ge C'$, since $C'$ has no exponents below 3. Hence
$$\mathcal J(C,x)=\mathcal J(B,F_3(x))\ge\mathcal J(C',F_3(x)).$$
Here $F_3(x)>100x$ covers the round cost and renews the allowance for $S'\le2S+1$. At the lone root there is still room for either final exit, including $J(Y)$.

We estimate the stages starting with $d\ge5$. Dyn26's preliminary stage with $d=2$ was counted exactly in §3. After the first copying round of a pure chain of length $d$, with initial fuel $s$, the depths are $P_d$ followed by $\lceil s/2\rceil$ further occurrences of $d-1$. The sole exponent in the time index is
$$A=L_{d-2}(1+\lceil s/2\rceil),\qquad 3+A=A.$$
The first relevant checkpoints $(d,s,t,S)$ are $(6,6,422,19)$, $(5,2,304,13)$ and $(14,14,1997,43)$. Use $x=n$ for these and $x=d-1$ for all later stages. In each case
$$T_{d-1}[x]=L_{d-2}(x+1)\to_x^* A+1,\qquad
F_{T_{d-1}}(x)\ge F_{A+1}(x)\ge F_A(F_A(x)).$$

The first call $z=F_A(x)\ge F_3(x)$ pays all elapsed time through that first round and the initial allowance. To check this even for the last stage, each earlier stage has final width at most $x$ by §4, and there are fewer than $x$ such stages. Each has at most $x$ copying rounds and at most $x+1$ consecutive deletions between copies. The round bound of §2, quadratic transfers including $K$, the new first round and its allowance together fit below $10^{10}(x+20)^5<F_3(x)$ for these $x\ge n$. This counts time independently of width. The second call $F_A(z)$ now bounds the remaining stack including the elapsed time. Thus each estimated stage's final width, and total time through its end, are strictly below $F_{T_{d-1}}(x)$, including the final exit if applicable.

## 6. Combining the estimates

This proves the first two rows of §1 using $d-2$ equal to the preceding width in each transferred stage. For Dyn26, §§4–5 give
$$
F_{\varepsilon_0}(M-1)<h_1<F_{\varepsilon_0}(M),\qquad
F_{\varepsilon_0}(h_i)<h_{i+1}<F_{\varepsilon_0}(h_i+1).
$$
In the last upper bound we can put the full time in place of $h_r$. Since $h_i+1\le F_{\varepsilon_0}^{[i]}(M)$, we obtain
$$
F_{\varepsilon_0+1}(r-1)<F_{\varepsilon_0}^{[r]}(M-1)<Y<\sigma\le t
<F_{\varepsilon_0}^{[r]}(M)<F_{\varepsilon_0+1}(r).
$$
The outer comparisons use $r-1<M-1$ and $F_{\varepsilon_0}(r)>M$. The three witnesses are ordered even by comparing a later score with an earlier time. Indeed $H_2>F_{T_5}(n)+1>H+1$ by fixed-argument tower descent, and Trio25 takes fewer than $F_{\varepsilon_0}^{[3]}(n)$ steps, whereas $r-1>n$.

## 7. Comparison with the previous machines

[Instruction-Limited Busy Beaver, revision 12758](https://wiki.bbchallenge.org/w/index.php?oldid=12758), checked 2026-12-13 15:03:31 UTC. The four original ASCII tables and hashes are under `references` in [machines.json](machines.json). Here lowercase $f$ uses **unshifted** successors, $f_0(x)=x+1$ and $f_{\alpha+1}(x)=f_\alpha^{[x]}(x)$. Set
$$g_{i,j}=f_{\omega i+j},\quad g_{i+1,0}(x)=g_{i,x}(x),\quad
H_0(x)=f_{\omega^2}(x)=g_{x,0}(x),\quad Q_3=g_{3,0},\quad B_1=f_{\omega+1}.$$
Write $b=2\uparrow\uparrow\uparrow4=2\uparrow\uparrow65536$. The middle column preserves the published inputs. The last column bounds the **runs of those tables**.

|Budget|Published lower bound|Proved here for the reference run|
|---|---|---|
|24|$Q_3^{[2]}(b)$|$Q_3^{[2]}(b)<\sigma\le t<Q_3^{[4]}(4)$|
|25|$g_{3,1}(9)$|$g_{3,1}(9)<\sigma\le t<g_{3,1}(10)$|
|26|$H_0(10^{19728})$|$H_0(2^{65537}-1)<\sigma\le t<H_0(2^{65537}+1)$|
|27|$H_0(B_1(6))$|$H_0(B_1(7))<\sigma\le t<H_0(B_1(8))$|

### Common reference calculation

The finite entries checked from blank are

|Budget|Steps|Head|Whole word|
|---|---:|---:|---|
|24|95|1|$3\,2^5[D]4^3 1^2$|
|25|104|−4|$3\,2^4[D]4^3 1^9$|
|26|57|1|$3\,2^4[D]42$|
|27|128|−4|$4\,3^3 2[D]1^8 2$|

Let $D(i,j,x;R)=4^i3^a2^{j+1}[D]R$ with $a=2x+1$. D0 is missing. The common single visits to D below leave $R$ intact. For $d=1,4$ put $e=3,4$ respectively.

|Prefix before $R$ and condition|Next D configuration|
|---|---|
|3|$D(i,j+1,x;R)$|
|$d,\ j>0$|$D(0,0,0;4^i3^{j-1}1^{a+1}eR)$|
|$1,\ j=i=0$|$D(0,0,x+1;R)$|
|$4,\ j=i=0$|$D(1,0,x+1;R)$|
|$4,\ j=0,\ i>0$|$D(i+1,0,x;R)$|
|$1,\ j=0,\ i>0$|$D(0,0,0;4^{i-1}3^{a+1}4R)$|

Indeed, D3 advances directly. D1 or D4 writes $e$. Each of $a$ passes $B2\,C2^j C3\,F3^j F1$ converts one 3 on the left to a 1 on the right. Next $B2\,C2^j$ brings C to the left of $3^j1^{a+1}eR$. The remaining instructions are as follows.

* For $j>0$, use $(C4\,A3\,C2)^i C0\,B3$. Each triple moves the turning 3 left by one.
* For $j=i=0$, use $C0\,B1^{a+1}$, then B3 for $e=3$, or $B4\,E3^{a+2}E0\,B1^{a+2}B3$ for $e=4$.
* For $j=0,\ i>0$, start with $C4\,A1^{a+1}$. For $e=4$ use $A4\,E3^{a+1}E2\,C1\,B1^a B3$. For $e=3$ use A3, then $C3\,F3^{v-1}F4\,C2^v$ for $v=1,\ldots,a+1$. Each pass restores $3^v4$ and reaches one letter farther left. Finish with $C2(C4\,A3\,C2)^{i-1}C0\,B3$.

Put $b_i=[i>0]$. Define
$$
\begin{aligned}
U_{0,0}(x)&=x+1,& V_{i,0}(x)&=x+1-b_i,\\
U_{i+1,0}(x)&=V_{i,2x+2}(b_i),&
U_{i,j+1}(x)&=U_{i,j}^{[2x+2]}(b_i),\\
V_{i,j+1}(x)&=V_{i,j}(U_{i,j+1}(x)).
\end{aligned}
$$
A complete command 1 preserves $i,j$ and applies $U_{i,j}$. A complete 4 goes to row $i+1$, column 0, applying $V_{i,j}$. To verify, starting at $D(0,0,0)$ the commands $4^p3^q$ rebuild $D(p,q,b_p)$. Thus a positive column reduces to $a+1$ ones at the preceding column and then either a 3 or an exit 4. In a positive row, column 0, a 1 reduces to exiting column $a+1$ in the preceding row. Lexicographic induction on $(i,j)$ proves the formulas and termination.

For 24 and 25 take $(k,c)=(4,2),(3,9)$ respectively. The three 4s give $y_0=V_{0,k}(0)$ in row 3, column 0. Set $y_{p+1}=U_{3,0}(y_p)$. The final tape is $4^3 3^{2y_c+1}2[D]0$, with $\sigma=2y_c+5$.

For 26 and 27 the entry leads to $D(1,0,m;2)$, where $m=V_{0,3}(0)$ and $m=U_{1,0}^{[8]}(1)$ respectively. Now $a=2m+1$. The following consecutive instruction strings give $32[D]2\,4^a1$ in $3a+7$ steps, then $43332[D]1\,4^a1$ in 22 more.

~~~text
D2 A2 (C3 F2 A2)^a C4 A2 C2 C0 B3
D2 A2 C3 F2 A2 C0 B2 C3 F1 B2 C0 B1 B1 B4 E3 E3 E3 E0 B1 B1 B1 B3
~~~

Set $v=U_{1,0}(1)$ and $l=a+1$. The remaining commands yield $z=U_{l,0}(v)$ and final tape $4^l3^{2z+1}2[D]0$, with $\sigma=l+2z+2$.

In the displayed D visits the number of nonzeros never decreases. The only visits without an increase are D3 and a 4 at column zero in a positive row. These increase the length left of D. Thus at most $(\sigma+1)^2$ visits occur. Each costs at most $10(\sigma+1)^2$ by the instruction lists, including the special D2 paths. All four times obey $t\le1000+10(\sigma+1)^4$.

### Bounding the reference functions

The $g$ functions increase with their input and are nondecreasing in the row and column at positive inputs, by induction. For $x\ge1$,
$$U_{i,j}(x)\ge g_{i,j}(x),\qquad
4U_{i,j}(x)+4\le g_{i,j+1}(4x+4).$$
For $i>0,j=0$ the upper index can be reduced to $g_{i,0}$. Here are the induction details.

All $U$ are strictly increasing and add at least one, since each additional column in $V$ adds at least one and an additional iteration increases the result. Also $U_{i,j}(0)\ge j+1$ by the two iterations at zero. For the lower bound at a positive column, spend the first $x+2$ iterations reaching at least $x$. At a new row with $p=2x+2$,
$V_{i,p}(b_i)\ge U_{i,p}(b_i)\ge U_{i,p-1}(p)\ge g_{i,x}(x)$.
For the upper bound set $w=4x+4$. The base case uses $4(x+1)+4\le2w$. Start the positive-column iterations at $x$ instead of $b_i$ and apply the preceding upper bound $p$ times, with $p\le w$. For a new row, the calls $U_{i,p},\ldots,U_{i,1}$ and at most one final increment in $V$ are covered after scaling by $p+1$ calls of $g_{i,p+1}$, giving at most $g_{i,p+2}(w)\le g_{i+1,0}(w)$. In particular the stronger zero-column bound holds.

We have $U_{0,1}(x)=2x+2$, $U_{0,2}(x)=2^{2x+3}-2$, $U_{0,3}(0)=32766$ and $V_{0,3}(0)=2^{65536}-1$. Also $V_{0,4}(0)>b$, since $U_{0,4}(0)=U_{0,3}(32766)$ and the following call of $U_{0,3}$ iterates $U_{0,2}(z)>2^z$ more than 65536 times. These facts give the first two lower bounds.

For 24 and 25 let $w_p=4y_p+4$, so $w_{p+1}\le Q_3(w_p)$. At 24, $w_0\le g_{0,5}^{[5]}(8)\le g_{1,0}(8)<Q_3(4)$ by the four column calls, final increment and $g_{1,0}(4)>8$. Thus $t<w_2\,2^{w_2}\le Q_3(w_2)<Q_3^{[4]}(4)$. At 25, $w_0=2^{65538}<g_{0,3}(10)<Q_3(10)$. For $p=2y_8+2$, the preceding new-row proof gives $w_9\le g_{2,p+2}(w_8)$ with $p+3\le w_8$. Hence
$$t<w_9\,2^{w_9}\le g_{2,p+2}(w_9)\le g_{2,p+3}(w_8)\le Q_3(w_8)<g_{3,1}(10).$$

For 26 and 27, $U_{i,0}(1)\ge i+2$ by induction. Indeed $U_{1,0}(1)=V_{0,4}(0)$, and for $i\ge1$, $V_{i,4}(1)\ge U_{i,0}^{[2]}(1)$ by column monotonicity of $U$, immediate from its iteration count. This also shows
$z\ge U_{l,0}(1)\ge g_{l-1,0}(l)\ge H_0(l-1)$.
For the upper bound, $4v+4\le g_{1,0}(8)<H_0(l)$ and
$$4z+4\le g_{l,0}(4v+4)<g_{l,0}(H_0(l))\le g_{l,1}(l+1)=W.$$
Thus $\sigma+1\le2W$ and $t<W2^W\le H_0(l+1)$. At 26, $l=2^{65537}$ and $l-1>10^{19728}$. At 27, $m\ge g_{1,0}^{[7]}(v)>B_1(7)$ and $l+1<4m+4\le g_{1,0}^{[8]}(8)=B_1(8)$. This proves all four intervals.

Finally, the unshifted functions through $\omega^2$ are bounded by their shifted counterparts at the same positive inputs, by induction over columns, rows and the diagonal. Each reference upper bound is below $F_{\omega^2+1}(n)$, since $2^{65537}+1$ and $B_1(8)$ are already below $F_{\omega^2}(n)$. Fixed-argument descent in §5 first reaches $\omega^2+2$ from $T_3$, giving $F_{\omega^2+1}(n)<F_{T_3}(n)$. Even the smallest new score exceeds all four reference times.


