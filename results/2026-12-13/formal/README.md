# Lean verification

Nine physical tables have unconditional blank-tape halting and final-score proofs. Four more have proofs conditional on a finite word reduction. All thirteen use Lean 4.11.0 and the Lean distribution alone.

From the package root, with Python 3.9+ and Lean on PATH, run

~~~sh
python formal/check.py
~~~

Use `--lean PATH` to select the Lean executable. The optional `--only BBi23` builds one entry and all its imports. Repeat `--only` for additional IDs. Use `--temp-base DIR` to place the fresh build under an existing writable directory. The runner uses one Lean worker at a time, removes the temporary build and leaves the sources untouched.

The runner checks [source SHA-256 values](sources.sha256), reconstructs each table directly from the numerical equations and compares its ASCII string and SHA-256 with [machines.json](machines.json). Each row there gives the module defining the physical machine, the module to compile and the full theorem names. `--tables-only` stops before compilation. The [sanitized build log](build.log) records the complete rebuild and the output of `#print axioms`. The only allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The hash and table checks are Python checks outside Lean.

## What the theorems prove

[Pairs](src/Pairs.lean) defines a two-sided zero tape, state A numbered 0, symbol 0 blank and the count of all nonzero cells. An explicit transition to Z writes and moves in one counted step. For a missing instruction, [Instr](src/Instr.lean) uses `Stops` with `paidSteps` to end at the first undefined pair without charging a further step. This distinction matters because the underlying `step` convention represents a missing instruction with a synthetic halt. Each score below satisfies $\sigma\le t$ under the corresponding convention.

The exact expressions use the names in each linked module. SHA prefixes distinguish tables even when a state count or instruction budget is shared. The namespace `TwentyTwo` refers to a starting column count and also occurs in the 18-instruction proof.

| ID | SHA-256 prefix | Lean entry under `BB` | Score | Additional growth proof |
|---|---|---|---|---|
| 4x5 | 0936ba80 | [Cross.stops, Cross.interval](src/CrossWindows.lean) | $V+2$ | Window below |
| 5x5 | 01212f33 | [Pairs.accepted](src/Pairs.lean) | $M+9$ | $2 f_{\omega\cdot4+6}(6)<M$ |
| 6x4 | 5388924d | [Re64Q.accepted](src/Re64QEnd.lean) | $M_4+5$ | — |
| BBi18 | 30b97161 | [TwentyTwo.accepted](src/Q22End.lean) | $M+3$ | — |
| BBi19 | 3fb5b146 | [Seventeen.accepted19](src/Static17.lean), [above19](src/Rank17.lean) | $2V_{19}+6$ | $f_{\omega\cdot2}(2\uparrow^{23}4)<V_{19}$ |
| BBi20 | d6f11a4c | [Triple.accepted](src/TripleEnd.lean) | $V_{\rm out}+4$ | — |
| BBi21 | a644466a | [Double.accepted](src/DoubleEnd.lean) | $V_{\rm out}+4$ | — |
| BBi22 | 657a23b8 | [TwentyTwo.Third.accepted](src/FiveEnd.lean) | $V_{\rm out}+4$ | — |
| BBi23 | 7016f25f | [Seventeen.Three.W23.win23](src/Wide23Growth.lean) | $2V+6$ | Window below |

The growth convention starts at $f_0(x)=x+1$, takes $f_{\alpha+1}(x)=f_\alpha^{[x]}(x)$ and uses $f_{\omega\cdot(a+1)}(x)=f_{\omega\cdot a+x}(x)$. Brackets denote repeated composition. The Lean name `fOmegaMul a b` stands for $f_{\omega\cdot a+b}$. Write $H=f_\omega$.

* **4x5.** Let $n=H^{[6]}(2\uparrow^{11}5)$, $m$ be [Cross.m](src/CrossMachine.lean), $j=m-2$ and $W=f_{\omega+1}$. Then $2f_{\omega+2}(n)\le2W^{[j]}(n)<\sigma<W^{[j+1]}(n)$.
* **BBi23.** Let $J=f_{\omega\cdot3}$ and $k=2\,\texttt{fall}\ Y\ 35\ 1+6$ in [Wide23](src/Wide23.lean). With $V=\texttt{fall}\ Z\ k\ 1$, the [window](src/ThirdWindows.lean) gives $J(f_{\omega+34}(H(2\uparrow^{31}4)))\le J(k-1)<V$ and $2V+6<J(k)\le J(f_{\omega+35}(16))$.

The 6x4 score belongs to the four-reload table only. The IDs do not confer coverage on a different runtime table, a changed halt slot or a padded machine. The general runtime upper bounds and comparisons with earlier machines use the accompanying mathematical proofs.

## Conditional results

In [CutPath](src/CutPath.lean), `Path v k z` witnesses a finite sequence from word $v$ and counter $k$ to the empty word with counter $z$. The counter is one less than the physical fuel. In [Widths](src/Widths.lean), `Width j y` means $j\ge2$ and, for some $z$, `Path (init (j-2)) 0 z` and $y=z+1$. Here `init n` is one opening, one closing, then $n+1$ openings.

| ID | SHA-256 prefix | Lean entry under `BB.Cut` | Required hypothesis | Score |
|---|---|---|---|---|
| BBi28 | 62642605 | [ShiftB.result](src/ShiftBEnd.lean) | `Path ShiftB.word 1 z` | $z+1$ |
| 5x6 | e8a642a3 | [Route.score56b](src/Widths.lean) | `Width 19 y` | $y+8$ |
| 5x7 | 24c1a15d | [Route.score57b](src/Widths.lean) | `Width 28 y` | $y+2$ |
| 6x5 | c7d81803 | [Split.N65B.conditional](src/N65End.lean) | `Width 9 y` | $y+2$ |

Under the indicated hypothesis each theorem proves a physical blank-tape run to a halt with the stated score. Existence of the required paths and the growth estimates for these machines remain in the mathematical proofs.

## Provenance

Lean formalization and release checks by GPT-6.3 Astra. The operational semantics and hierarchy in [Pairs](src/Pairs.lean) reuse the earlier five-state Lean library, including shared semantics by GPT-6.2 Astra. The column and row constructions build on Kropitz and rorogamin. The weighted proofs adapt [maxilism, NO-S1](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-ulprss-32-39-milestones/PROOF.md) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), [hzyhhzy, FOREST](https://github.com/hzyhhzy/busy-beaver-results/blob/f3f23293802694de374fb91fcd3a6323e4512410/bb24-27-30/README.zh-CN.md) and S57 with changed colours, truncation rules and exits. The Lean sources implement those variants directly.
