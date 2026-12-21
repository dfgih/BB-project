# Structure of the Wily Coyote counter (research notes)

Notes on `tickIter n` (the core target IteratesSafe, WC-133), from computer experiments,
2026-12-13. Nothing here is proved. Reproduce with `tools/iterate_ticks.c`.

## Facts observed (n up to 2,097,152)

- **No iterate is dangerous** up to n = 2²¹. The word is then 70 cells long; length ≈ 4.8·ln n ≈ 3.3·log₂ n.
- **It is a binary counter at the low end.** Each tick acts like n ↦ n + 1 on the low digits:
  - the first ~2j cells determine n mod 2ʲ, and n mod 2ʲ determines the first ~2j cells;
  - cells 2 and 3 are the two lowest bits of n (cell = 1 for bit 1, 2 for bit 0);
  - the depth where the tick's scan dies follows the 2-adic digits of n: depth 3 on exactly ¼ of ticks, 4 on ⅛, 6 on 1/16, 8 on 1/32.
- **Digits are alternating pairs.** At n = 2ᵏ − 1 the word starts `111` followed by `(21)…`; the carry turns it into `122(12)…`. Long alternating runs are never dangerous: the danger automaton dies within 4 cells on `1212`.
- **But it is not a finite-state encoding of n.** The number of distinct "continuation behaviours" (Myhill–Nerode-style states) of the map n ↦ word grows by about 30 per binary digit (12, 20, 30, 46, 67, 103, 134, 167, 197 at levels 3–11). The layout depends on markers that move over time.
- **Blocks and markers.** From n ≈ 2¹³ the low alternating block stops growing at about cell 31; higher digits sit beyond markers (`222`, `111` patterns) in an irregular high part.
- **Deep ticks drive a slow high-level process.** Only ticks whose scan reaches the high end can change it, and only they can create danger. There are about 4 per doubling of n (7 up to 2⁴, 39 up to 2¹², 79 up to 2²¹). Each rewrites the high part irregularly; see `macro` lists in the experiments.

## The cell picture (WC-141 to WC-145)

Information in a tick only flows left to right, so a tick is a chain of identical one-cell
machines (`cellStep` in Targets.lean). Each cell receives one signal per tick (nothing; the
scan arriving in automaton state 0, 1 or 2; the scan died on the previous cell; make j new
cells), updates its value and passes one signal on. Consequences, all checked numerically:

- From cell 3 on, each cell's stream of signals is one fixed function of the previous
  cell's stream (`cellOut`). The counter is a single stream map iterated over cells.
- Every stream becomes periodic with a power-of-two period, from about the time the cell is
  created: periods 4, 8, 8, 16, 32, 32, 32, 64, 128, … up to 2048 for cell 24.
- Danger happens only at the right edge: the first signal to reach a blank cell. It is
  always arrive 0 (creates `2`), arrive 1 (creates `1 1 2 2`) or died (creates `2 2`), never
  arrive 2. The last created cell is a 2 and flips whenever the scan dies just before it, so
  the danger condition is a parity of those flips.
- Each cell is reached less often than the one before (about 20% fewer events per cell).
  Run-length compression of a cell's events gives only about a factor 3, so "bounded
  information" is not yet visible in this encoding.

Reproduce with `tools/cell_streams.c`.

## The right edge (where danger has to happen)

- **Only four endings occur.** Over the first 2²¹ iterates the last three cells are always
  `122`, `111`, `211` or `222` (last 4: 6 endings; last 6: 16; last 8: 38). Three of them end in
  a killing tail (`22`, `211`), so **danger needs the word to end in `111`** and the scan to reach
  those cells in state 2.
- **The rule at the right edge.** A newly created last cell holds 2 and flips each time the scan
  dies just before it. Danger means the scan first reaches it in state 0 while it holds 2, or in
  state 1 while it holds 1. In all 25 first arrivals up to 2²¹ ticks it was the safe way round:
  state 0 always met a 1, state 1 always met a 2, and state 2 simply dies there.
- **No local invariant.** The endings stay restricted only because of what arrives from the left.
  If the scan may arrive at the ending in any state, the set of reachable endings closes only at
  *all* endings (8 of 8 for three cells, 1,024 of 1,024 for ten; observed: 4 and 87). So no
  finite check on the end of the word can prove safety; a proof has to control the information
  flowing in from the left, which is what CellsSafe (WC-144) asks.

## How much information do the streams carry?

Each cell's stream, for all time, can be written exactly as a prefix followed by a cycle repeated
forever, both as lists of blocks (block, count), and the one-cell rule can be applied directly to
those blocks (`tools/compressed_streams.py`). Sizes:

| cell | blocks (prefix + cycle) | cycle length (ticks) |
|---|---|---|
| 20 | 7 + 113 | 2¹¹ |
| 40 | 3 + 369 | 2¹⁹ |
| 60 | 11 + 1,749 | 2²⁷ |
| 80 | 229 + 3,861 | 2³⁵ |
| 100 | 9,061 + 18,121 | 2⁴³ |

So the streams carry far less information than their length (cell 100: a cycle of 2⁴³ ticks in
about 27,000 blocks), but not a bounded amount: the block count roughly doubles every 15–20 cells.
A bounded description would need a better encoding than blocks-with-counts, if one exists.

## A check, not a record

The compressed streams are exact for all time; they agree with direct simulation at every check
up to tick 1.7 million, and they show that no cell up to index 112 ever first hears "arrive in
state 2" (no danger for at least the first 1.12 × 10¹¹ ticks, very roughly 10²² machine steps).
This is **far short of what is already known**: Wily Coyote has been reported simulated to
about 10¹⁶⁶ steps without halting. The value of `tools/compressed_streams.py` is the exact
cell-by-cell description of the streams, not the length of the check.

## What this suggests

The low part is a provably safe binary counter. The open problem is the **high-level process**: the sequence of high parts at deep ticks. It advances about 4·log₂ n times and looks Collatz-like rather than structured. A proof of IteratesSafe likely needs a description of that process, or an invariant on high parts that every deep tick preserves (DeepTicksSafe, WC-118).

Next ideas: a better encoding of the streams than blocks-with-counts (one under which the cell rule acts with a bounded number of cases); or a property of streams that the cell rule preserves and that fixes the scan's state when it reaches the right edge.
