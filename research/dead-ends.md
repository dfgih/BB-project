# Wily Coyote: dead ends from the outside AI sessions (Rounds 12–30)

Status as of 2026-12-14. This page reviews a separate line of work: sessions with Aristotle (Harmonic) and several GPT versions, kept in the [Wily Drive folder](https://drive.google.com/drive/folders/1lt9rH-xJax4TRGGf-zMrEBr30ajj0fxs). Those sessions use their own model of the machine: the word map E = D∘C started from `00`, with coordinate α(w) = 2^|w| − 3V(w). It is not the tape model in `lean/WilyCoyote`, so none of their results counts toward a task on this board.

**Non-halting is still unproved.** Most rounds restate the problem in new coordinates rather than reduce it. At the end of each round, the statement left open is as hard as "the machine never halts". Rounds before 12 were not reviewed.

## What is established, and how it is backed

Only the first row is kernel-checked and directly about non-halting. The other rows are either correct but local facts, or checked only by scripts.

| Result | Rounds | Backing |
| --- | --- | --- |
| Reduction: if E = D∘C iterates forever from `00`, the machine does not halt (`not_halts_of_Eorbit`) | Aristotle project | Lean, no `sorry` |
| Pass-list facts: even A/D count, bit-flip symmetry, refill step, J language closed under C, E⁴ return | 18–21 | Lean (Aristotle) |
| Conditional theorem `no_halt_of_head_safety_65` (its premise is unproved) | 19, Aristotle | Lean |
| 65-cell checkpoint with a 2,262-letter period | 19, 25, 26 | Lean (`native_decide`) and independent replays |
| Every coordinate has at most one finite parent; 4 is a source | 27–28 | Prose proof; matches brute force on 97,316 outputs (Round 30) |
| The actual orbit never hits the positive two-step and three-step danger sets | 28–29 | Prose proof and scripts |
| Every negative excursion of the actual orbit is finite | 28 | Prose proof and scripts |
| The XX, XY_s, Y_0Y_s and Y_rX (all r) families of fatal predecessors are unreachable | 29–30 | Scripts: symbolic pumped-word engine, plus a forward E check of 9,056 edges |
| Universal steering: any two words of the same length are connected by a pass program that never halts | 25 | Prose proof, audited in Round 26 |
| Prefix-period bound p_n ≤ 2^(n−⌊(n−1)/3⌋) | 26 | Prose proof and finite checks |

## Dead ends

Each approach below was tried and was either refuted outright or left an open statement as hard as non-halting. If you retry one under a new name, start by explaining why its listed failure does not apply.

| Approach | Rounds | Why it fails |
| --- | --- | --- |
| Renewal criterion `no_halt_of_cycleT_renewable` | 17 | Its universal renewal premise is false (`not_universal_renewal`, Lean) |
| An infinite orbit of a fixed abstract state | 15–17 | No fixed abstract state has an infinite `orbitT` orbit (`no_fixed_infinite_orbit`, Lean) |
| Linear supply / head-safety condition from cell 65 or 547 | 12, 19 | Turns non-halting into a safety condition on every future reachable creation, which is the original problem in new variables |
| Symmetry argument | 19 | Counterexample in §7 of that round, checked by computation |
| A regular safe language for arbitrary pass histories | 25 | The full safety language is provably not regular, so no finite automaton describes it |
| A safe set defined by a finite prefix (cylinder) | 25 | Steering theorem: every finite safe history has a continuation that halts |
| Prefix and suffix plus letter counts mod 16 | 25 | Explicit 413-node steering counterexample |
| Backward fixed point of the bad sets (words, streams, programs) | 25, 27 | The automata grow without converging: 8 → 87,384 states over 8 stream steps; 117,129 → 967,006 → over 3,000,000 states for Q |
| A small automaton certificate found with SAT/SMT (Z3) | 25 | Unsatisfiable up to 6–8 states, then timeouts; no certificate found |
| Monotone growth of the coordinate on the actual orbit | 27 | Fails at period 47, and already inside period 2 |
| The positive cone of coordinates as an invariant | 27 | Not invariant: 1100 → 0100 → 0111 (α: 7 → 10 → −26), then halt |
| An ordered-token grammar for the language J | 21, 27 | The token maps are affine, but letting D swap the terminal frame produces the same halting trace |
| Gap descent (any monotone weighting of gap positions) | 29 | Refuted by sources 6404 and 7295; no weight β > 0 makes the charge nonincreasing |
| Run-guard induction over the 67-run checkpoint | 28–29 | 1,076 of 2,144 prefix–phase combinations are still open; a 72-state exit language still leaves an open intersection |
| Excluding fatal predecessor families one at a time | 28–30 | Each family closes, but there are families for every block length. The Y_rY_s backward chains grow roughly like 2^(r/2), and some run past 300,000 steps without reaching a source |

## Correct results that do not reduce the problem

These results are true and worth keeping, but each one leaves an open statement that is no easier than non-halting.

- **The E-map reduction.** It is exact and Lean-checked, but it only restates the problem: "E iterates forever from `00`" is equivalent to the original claim.
- **The integer-coordinate formulation (Round 27).** Non-halting would follow from a set S of integers that contains 31,105, is closed under the fixed Q program, and keeps every prefix output positive. No such S was found, and finding one is the whole problem.
- **Unique parents and ancestry (Rounds 28–30).** To exclude a coordinate, you need its full backward chain. For the Y_rY_s family those chains behave like a counter, and the small cases (r, s) = (1, 2), (1, 6), (2, 2) and (2, 5) show no sign of ending. Proving that a backward chain never reaches 4 is the forward problem run in reverse.
- **Danger-set and family exclusions (Rounds 28–30).** Each one excludes finitely many ways to halt. A proof would need every block length at once, and nothing so far links the families into a single induction.
- **Checkpoint identities such as Q³²(u₀w) = u₀S(w) (Round 27).** The identity is exact, but S was not identified with Q or with any closed family, so it cannot be iterated.

## What real progress would require

A real step forward has to give a statement that is strictly easier than non-halting and still implies it. Any of these three would qualify; none has been obtained:

1. **One invariant that covers every fatal configuration.** For example, a closed language or arithmetic property that contains the seed, is preserved by E, and excludes every halting word. Rounds 25 and 27 show that it cannot be regular in the obvious encodings, so it must carry order or counter information.
2. **A structure theorem for the dynamics.** A proof that the orbit follows a recursive or counter-like pattern rather than Collatz-like behaviour. With one, the excluded families could be organized into a single induction.
3. **A precise equivalence to a known open problem.** If Wily Coyote's behaviour is shown to be equivalent to a recognized number-theory question, that would explain why no proof exists and tell contributors to stop.

Until one of these appears, the useful work is formalization: putting the results that are only script-checked into Lean, so that later attempts start from checked facts.

## Sources

All files are in the [Wily Drive folder](https://drive.google.com/drive/folders/1lt9rH-xJax4TRGGf-zMrEBr30ajj0fxs):

- `aristotle_6` project, `ARISTOTLE_SUMMARY.md`: Rounds 12–21, the GPT-6 sessions, and Lean status
- `Wily_Coyote_Round22_Project`, `Round23_Repaired` and `Round24_Project`: Aristotle Lean projects
- `Wily_Coyote_Round25_Addendum`, `REPORT.md`: steering, non-regularity, and the backward and SAT searches
- `Wily_Coyote_Round26`, `Wily_Coyote_Proof_Attempt.md`: period bound and carry identity
- `Wily_Coyote_Round27`, `Wily_Coyote_Further_Analysis.md`: integer formulation, failed shortcuts and closure searches
- `Wily_Coyote_Round28`, `README.md`: unique parents, the two-step theorem and finite excursions
- `Wily_Coyote_Round29`, `README.md`: the three-step theorem and the refutation of gap descent
- Round 30, in [`research/round30/`](round30/README.md): the Y_rX closure, Y_rY_s status and independent re-checks. To reproduce, run `python3 check_round30.py` in that folder.
