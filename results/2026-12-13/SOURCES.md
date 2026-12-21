# Earlier machines and published bounds

Checked at **2026-12-13T15:27:36Z**. The [comparison data](baseline-machines.json) give the exact ASCII transition tables, full SHA-256 digests, source revisions and credits. A digest covers the table alone, without a line ending. A dash below means that no separate value was listed in that source.

|Source|Revision|Edited (UTC)|
|---|---|---|
|[Main Page](https://wiki.bbchallenge.org/w/index.php?oldid=12801)|12801|2026-12-13T04:27:41Z|
|[Champions](https://wiki.bbchallenge.org/w/index.php?oldid=12808)|12808|2026-12-13T11:56:41Z|
|[Instruction-Limited Busy Beaver](https://wiki.bbchallenge.org/w/index.php?oldid=12758)|12758|2026-12-12T11:13:07Z|
|[BB(3,6)](https://wiki.bbchallenge.org/w/index.php?oldid=9883)|9883|2026-10-30T17:17:31Z|

The website columns reproduce lower bounds in the source notation. The final numeric column is a strict upper bound on the **running time of the listed machine**, obtained by following that machine on the blank tape. It also bounds that machine's final number of nonzero cells. It gives no upper bound on the Busy Beaver function. The formulas preserve the source inputs even where the two pages use different expressions for the same machine.

For our upper bounds, superscripts in brackets count iterations. We use $b=2\uparrow^{23}4$, $Q(x)=3\uparrow^x3$ and $n=10^{10}$. Lowercase $f$ uses $f_0(x)=x+1$ and $x$ calls at a successor. Uppercase $F$ uses $x+1$ calls. Set $T_0=1$, $T_{k+1}=\omega^{T_k}$, $\Phi_i=\varphi_i(0)$, $G_0(x)=F_{\Phi_x}(x)$ and $G_1(x)=G_0^{[x+1]}(x)$. For $P$, use the full pass in [the closed-counter definitions](background/closed-counter-foundations.md), which also specify the fundamental sequences. For the high entries we compare physical runs. We do not assume that the website's $\eta$, $\zeta$ or $\psi$ notation has the same fundamental sequences as the hierarchy in the proofs.

## State and symbol budgets

|Budget|Old SHA prefix|Main Page|Champions|Old time below|
|---|---|---|---|---|
|3×5|`6519fbf1`|$> f_{\omega+1}(f_\omega(5))$|$> f_{\omega+1}(f_\omega(5)) > g_{64}$|$f_{\omega+1}(f_\omega(41))$|
|3×6|`4060eb0a`|—|—|$f_\omega^{[4]}(64)$|
|3×7|`3dffe966`|$>  f_{\omega+1}^2(124)$|$> f_{\omega+1}^2(124)$|$f_{\omega+1}^{[2]}(2^{65537}+1)$|
|4×5|`9b7b3ace`|$> f_{\omega+1}^2(7)$|$> f_{\omega+1}(f_{\omega}^6(2\uparrow^{11} 5))$|$f_{\omega+1}^{[2]}(f_\omega^{[6]}(2\uparrow^{11}5))$|
|5×3|`d14ecf8a`|$> f_\omega(2 \uparrow^7 7)$|$> f_\omega(2 \uparrow^7 7)$|$Q^{[2]}(10)$|
|5×4|`7a28669d`|$> f_{\omega+1}^2(4)$|$> f_{\omega+1}(f_{\omega}^4(28))$|$f_{\omega+1}(f_\omega^{[5]}(28))$|
|5×5|`36880112`|$> f_{\omega \cdot 3}(4)$|$> f_{\omega \times 3}(4)$|$f_{\omega\cdot3}^{[2]}(4)$|
|5×6|`d22109fd`|$> f_{\omega^2}^2(3)$|$> f_{\omega^2}^2(3)$|$f_{\omega^2}^{[2]}(4)$|
|5×7|`ac3eef2e`|$> f_{\eta_0}(10^{10})$|$> f_{\eta_0}(10^{10}) + 100$|$G_0(4)$|
|6×4|`dc1a3c09`|$> f_{\omega+2}(12)$|$> f_{\omega+2}(12)$|$f_{\omega+2}(13)$|
|6×5|`be2afd1c`|$> f_{\omega^2}^2(3)$|$> f_{\omega^2}^2(3)$|$f_{\omega^2}^{[2]}(4)$|
|6×6|`7594d3ab`|$> f_{\psi_0(\Omega^\omega)}(15)$|$> f_{\psi_0(\Omega^{15})}(10^{10}) + 100$|$G_0(16)$|
|6×7|`577e3cf6`|$> f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(3))$|$> f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(3))$|$G_1((P(8)-1)/2-2)$|
|7×4|`fe7ef080`|$> f_{\omega+3}(21)$|$> f_{\omega+3}(21)$|$f_{\omega+3}(28)$|
|7×5|`14239046`|$> f_{\omega^2+1}(12)$|$> f_{\omega^2+1}(12)$|$f_{\omega^2+1}(13)$|
|7×6|—|—|—|—|
|7×7|`7dd63902`|$> f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(4))$|$> f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(4))$|$G_1(P(9)-4)$|

The 3×6 table and its reported bound $>f_\omega^3(15)$ come from the dedicated BB(3,6) page. The 3×5 entry supplies an inherited comparison. For 7×6, the 6×6 entry fits after padding. The [higher comparison](families/higher/proof.md) also treats [the earlier 7×6 machine](background/closed-counter-baselines.md). For 6×4 the old machine is the same for both metrics. The new score and time witnesses are different.

## Instruction budgets

|Budget|Old SHA prefix|Instruction table|Old time below|
|---|---|---|---|
|BBi 18|`fbedbb46`|$> f_{\omega+3}(2 \uparrow^{23} 4)$|$f_{\omega+3}(4b-17)$|
|BBi 19|`c28f2982`|$> f_{\omega+3}(f_\omega(2 \uparrow^{23} 4))$|$f_{\omega\cdot2}(30)$|
|BBi 20|`10f9f691`|$> f_{\omega+4}(2 \uparrow^{23} 4)$|$f_{\omega+4}(2b-8)$|
|BBi 21|`4131f4b9`|$> f_{\omega+4}(2 \uparrow^{23} 4)$|$f_{\omega+4}(2b-8)$|
|BBi 22|`02043c67`|$> f_{\omega \times 2}(f_\omega(2 \uparrow^{31} 4))$|$f_{\omega\cdot2}^{[2]}(4)$|
|BBi 24|`1b31e55e`|$> f_{\omega \times 3}^2(2 \uparrow\uparrow\uparrow 4)$|$f_{\omega\cdot3}^{[4]}(4)$|
|BBi 25|`bdd88eac`|$> f_{\omega \times 3+1}(9)$|$f_{\omega\cdot3+1}(10)$|
|BBi 26|`4bd8b8a3`|$> f_{\omega^2}(10^{19728})$|$f_{\omega^2}(2^{65537}+1)$|
|BBi 27|`31ada3fb`|$> f_{\omega^2}(f_{\omega+1}(6))$|$f_{\omega^2}(f_{\omega+1}(8))$|
|BBi 28|`4493b6db`|$> f_{\omega^2}(f_{\omega+1}(9))$|$f_{\omega^2}(f_{\omega+1}(11))$|
|BBi 29|`ce0e26e7`|$> f_{\omega^2}^2(8)$|$f_{\omega^2}^{[2]}(10)$|
|BBi 30|`ef895a12`|$> f_{\omega^{\omega^{\omega+2}+1}}(10 \uparrow\uparrow 9)$|$F_{T_4}(n)$|
|BBi 31|`b655cf63`|$> f_{\varepsilon_0}(f_{\omega^{\omega^{\omega+2}+1}}(10 \uparrow\uparrow 9))$|$F_{\varepsilon_0}(F_{T_4}(n))$|
|BBi 32|`f9986cf2`|$> f_{\psi_0(\Omega^5)}(10^{10}) + 100$|$F_{\Phi_6}(n)$|
|BBi 34|`34d6f9da`|$> f_{\psi_0(\Omega^{20})}(10^{10}) + 100$|$F_{\Phi_{21}}(n)$|
|BBi 36|`d3179887`|$> f_{\psi_0(\Omega^\omega)}^4(f_{\zeta_0}(10^{10})) + 100$|$G_0^{[4]}(F_{\Phi_4}(n))$|
|BBi 41|`577e3cf6`|$> f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(3))$|$G_1((P(8)-1)/2-2)$|
|BBi 43|`7dd63902`|$> f_{\psi_0(\Omega^\omega)+1}(f_{\psi_0(\Omega^\omega)}(3))$|$G_1(P(9)-4)$|

Budgets count working instructions. The comparison data use the nearest earlier listed budget for omitted rows. In particular, 23 uses 22, 33 uses 32, 35 uses 34, 37–40 use 36, 42 uses 41 and 44–48 use 43. The 41 and 43 rows reuse the 6×7 and 7×7 tables. The input on the 43 row is 3, whereas the 7×7 pages use 4.

## Proofs by family

* [Arithmetic](families/arithmetic/proof.md) · 3×5–3×7, 4×5, 5×3, 5×4
* [Rows and columns](families/columns/proof.md) · 5×5, BBi 18–23 · [earlier runs](background/instruction-baselines.md)
* [Four symbols](families/four-symbol/proof.md) · 6×4, 7×4 · [earlier runs](sources/old-four-symbol.md)
* [Forests](families/forests/proof.md) · BBi 24–27
* [Weighted passes](families/weighted/proof.md) · 5×6, 5×7, 6×5, 6×6, 7×5, BBi 28–40 · [earlier runs](background/old-weighted-baselines.md)
* [Nested feedback](families/higher/proof.md) · 6×7, 7×6, 7×7, BBi 41–48
