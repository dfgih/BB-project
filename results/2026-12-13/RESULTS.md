# Lower bounds

Each bound comes from a halting run on the all-zero tape. The score $\sigma$ counts nonzero cells and $t$ counts steps. In the two 6×4 rows, one machine supplies the score bound and the other supplies the time bound. The latter erases most of its output and halts with five nonzero cells.

The table links use the first eight digits of the SHA-256 hash in [Machines](MACHINES.md). The proofs give the exact recurrences and tighter bounds. [Sources](SOURCES.md) distinguishes the bounds printed on the wiki from estimates for the runs of those machines.

In $h^{[k]}(x)$, $k$ counts iterations. Successors of $f$ iterate $x$ times and successors of $F$ iterate $x+1$ times. In BBi 26–27, $T_{12}$ is a tower of twelve copies of $\omega$, with $T_0=1$ and $T_{j+1}=\omega^{T_j}$. See [Notation](NOTATION.md) for fundamental sequences, including $\varphi_\omega(0)[x]=\varphi_x(0)$.

## States × symbols

The 7×5 table adds an unused state to the 6×5 machine. The run is identical.

| Budget | Table | Bound | Proof |
|---|---|---|---|
| 3×6 | [7bb782d0](MACHINES.md#machine-7bb782d0) | $t\ge\sigma>f_{\omega+1}^{[4]}(f_\omega(30))$ | [Arithmetic](families/arithmetic/proof.md) |
| 3×7 | [9a0e635e](MACHINES.md#machine-9a0e635e) | $t\ge\sigma>f_{\omega+2}^{[2]}(f_\omega^{[3]}(124))$ | [Arithmetic](families/arithmetic/proof.md) |
| 4×5 | [0936ba80](MACHINES.md#machine-0936ba80) | $t\ge\sigma>f_{\omega+2}(f_\omega^{[6]}(2\uparrow^{11} 5))$ | [Arithmetic](families/arithmetic/proof.md) |
| 5×3 | [4102250f](MACHINES.md#machine-4102250f) | $t\ge\sigma>f_\omega^{[5]}(2\uparrow^{7} 7)$ | [Arithmetic](families/arithmetic/proof.md) |
| 5×4 | [e67736ae](MACHINES.md#machine-e67736ae) | $t\ge\sigma>f_{\omega+2}^{[2]}(f_\omega^{[4]}(28))$ | [Arithmetic](families/arithmetic/proof.md) |
| 5×5 | [01212f33](MACHINES.md#machine-01212f33) | $t\ge\sigma>2\,f_{\omega\cdot 4+6}(6)$ | [Columns](families/columns/proof.md) |
| 5×6 | [e8a642a3](MACHINES.md#machine-e8a642a3) | $t\ge\sigma>F_{\varphi_{14}(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| 5×7 | [24c1a15d](MACHINES.md#machine-24c1a15d) | $t\ge\sigma>F_{\varphi_{23}(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| 6×4 | [5388924d](MACHINES.md#machine-5388924d) | $\sigma>f_{\omega\cdot 2}^{[4]}(12)$ | [Four symbols](families/four-symbol/proof.md) |
| 6×4 | [dca60b73](MACHINES.md#machine-dca60b73) | $t>f_{\omega\cdot 3}(12),\quad \sigma=5$ | [Four symbols](families/four-symbol/proof.md) |
| 6×5 | [c7d81803](MACHINES.md#machine-c7d81803) | $t\ge\sigma>F_{\varphi_4(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| 6×6 | [47fe046b](MACHINES.md#machine-47fe046b) | $t\ge\sigma>F_{\varphi_\omega(0)+1}(F_{\varphi_\omega(0)}^{[2]}(58))+100$ | [Weighted forests](families/weighted/proof.md) |
| 6×7 | [da31a967](MACHINES.md#machine-da31a967) | $t\ge\sigma>F_{\varphi_\omega(0)+2}(F_{\varphi_5(0)}(10^{10}))$ | [Higher iterations](families/higher/proof.md) |
| 7×4 | [6d5622d1](MACHINES.md#machine-6d5622d1) | $t\ge\sigma>f_{\omega\cdot 3}(21)$ | [Four symbols](families/four-symbol/proof.md) |
| 7×5 | [f125f1bf](MACHINES.md#machine-f125f1bf) | $t\ge\sigma>F_{\varphi_4(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| 7×6 | [5726df2f](MACHINES.md#machine-5726df2f) | $t\ge\sigma>F_{\varphi_\omega(0)+2}(F_{\varphi_{11}(0)}(10^{10}))$ | [Higher iterations](families/higher/proof.md) |
| 7×7 | [a3291494](MACHINES.md#machine-a3291494) | $t\ge\sigma>F_{\varphi_\omega(0)+\omega+1}^{[F_{\varphi_3(0)}(10^{10})]}(10^{10})$ | [Higher iterations](families/higher/proof.md) |

## Instruction budgets

A range uses one table at the smallest budget in the range. BBi counts working instructions. A missing transition costs no step. The machines at 29, 41 and 48 instructions use the 5×6, 7×6 and 7×7 tables respectively with the final transition removed.

| Budget | Table | Bound | Proof |
|---|---|---|---|
| BBi 18 | [30b97161](MACHINES.md#machine-30b97161) | $t\ge\sigma>2\,f_{\omega+21}(4)$ | [Columns](families/columns/proof.md) |
| BBi 19 | [3fb5b146](MACHINES.md#machine-3fb5b146) | $t\ge\sigma>f_{\omega\cdot 2}(2\uparrow^{23} 4)$ | [Columns](families/columns/proof.md) |
| BBi 20 | [d6f11a4c](MACHINES.md#machine-d6f11a4c) | $t\ge\sigma>2\,f_{\omega\cdot 2+1}^{[2]}(4)$ | [Columns](families/columns/proof.md) |
| BBi 21 | [a644466a](MACHINES.md#machine-a644466a) | $t\ge\sigma>2\,f_{\omega\cdot 3}(f_{\omega+2}(4))$ | [Columns](families/columns/proof.md) |
| BBi 22 | [657a23b8](MACHINES.md#machine-657a23b8) | $t\ge\sigma>2\,f_{\omega\cdot 3}(f_{\omega+21}(4))$ | [Columns](families/columns/proof.md) |
| BBi 23 | [7016f25f](MACHINES.md#machine-7016f25f) | $t\ge\sigma>f_{\omega\cdot 3}(f_{\omega+34}(f_\omega(2\uparrow^{31} 4)))$ | [Columns](families/columns/proof.md) |
| BBi 24 | [d4e07457](MACHINES.md#machine-d4e07457) | $t\ge\sigma>F_{\varepsilon_0}(F_{\omega^{\omega^{\omega^{\omega}}}}(10^{10}))$ | [Forests](families/forests/proof.md) |
| BBi 25 | [380aa377](MACHINES.md#machine-380aa377) | $t\ge\sigma>F_{\varepsilon_0}^{[2]}(F_{\omega^{\omega^{\omega}}}(10^{10}))$ | [Forests](families/forests/proof.md) |
| BBi 26–27 | [ceb50936](MACHINES.md#machine-ceb50936) | $t\ge\sigma>F_{\varepsilon_0+1}(\lfloor F_{T_{12}}(10^{10})/2\rfloor)$ | [Forests](families/forests/proof.md) |
| BBi 28 | [62642605](MACHINES.md#machine-62642605) | $t\ge\sigma>F_{\varphi_5(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| BBi 29–30 | [9c9c94d7](MACHINES.md#machine-9c9c94d7) | $t\ge\sigma>F_{\varphi_{14}(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| BBi 31 | [da18dff6](MACHINES.md#machine-da18dff6) | $t\ge\sigma>F_{\varphi_{118}(0)}(10^{10})+100$ | [Weighted forests](families/weighted/proof.md) |
| BBi 32 | [1b5399ed](MACHINES.md#machine-1b5399ed) | $t\ge\sigma>F_{\varphi_\omega(0)}^{[2]}(140)+100$ | [Weighted forests](families/weighted/proof.md) |
| BBi 33 | [5e626ecc](MACHINES.md#machine-5e626ecc) | $t\ge\sigma>F_{\varphi_\omega(0)}^{[4]}(55)+100$ | [Weighted forests](families/weighted/proof.md) |
| BBi 34–40 | [47263166](MACHINES.md#machine-47263166) | $t\ge\sigma>F_{\varphi_\omega(0)+1}(F_{\varphi_\omega(0)}^{[27]}(55))+100$ | [Weighted forests](families/weighted/proof.md) |
| BBi 41–47 | [dc6049cb](MACHINES.md#machine-dc6049cb) | $t\ge\sigma>F_{\varphi_\omega(0)+2}(F_{\varphi_{11}(0)}(10^{10}))$ | [Higher iterations](families/higher/proof.md) |
| BBi 48 | [6aa1f3e5](MACHINES.md#machine-6aa1f3e5) | $t\ge\sigma>F_{\varphi_\omega(0)+\omega+1}^{[F_{\varphi_3(0)}(10^{10})]}(10^{10})$ | [Higher iterations](families/higher/proof.md) |
