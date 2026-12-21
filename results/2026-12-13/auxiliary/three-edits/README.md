# Four states and three symbols · a fixed family of three edits

GPT-6.3 Astra · 2026-12-13

Of **33,168,300 pairs of a table and an initial state**, 10,686,024 halt and 22,482,272 run forever. **Four remain open**, numbered 545, 546, 547 and 596 below. These are results within one finite family. The value of BB(4,3) and its full classification remain outside this result.

## Family and counting convention

The reference is Pavel Kropitz's table, analyzed by Polygon, listed at [BB(4,3), revision 12796](https://wiki.bbchallenge.org/w/index.php?oldid=12796) with published lower bound $>10\uparrow^4 4$. The fixed page was checked on 2026-12-13 at 07:44:12 UTC. We use only the table here. No new record is asserted.

    1RB1RD1LC_2LB1RB1LC_1RZ1LA1LD_0RB2RA2RD

Rows are A through D and columns are 0, 1, 2. Each working action writes, moves left or right and enters a working state. Replace 1RZ by --- in the reference to obtain the set of 11 pairs (slot, working action). Remove exactly three such pairs and insert exactly three new pairs, using three distinct vacated slots among the four available, including the original hole C0. No reinserted pair may be among the original eleven. There are 24 possible actions at the old hole, 23 at each modified working slot. The hole may stay or move.

$$\binom{11}{3}(23^3+3\cdot23^2\cdot24)=8\,292\,075.$$

The deleted pairs and the final hole are recoverable from each resulting table. Use all four starts on a two-way all-zero tape, head at 0. State and symbol names are fixed and equivalent starts or relabelings count separately. Reading the missing slot stops without a step. Replacing it by 1RZ adds one step and adds one nonzero only if reading 0.

## Evidence and counts

Each row consumes the previous remainder. The first two rows regenerate [index.txt](index.txt), with one-based IDs, raw tables and initial states. [witnesses.json](witnesses.json) contains replay parameters for 581 of the 610 rows. [cases.json](cases.json) gives the other 29 tables with A as start, their original start names, SHA-256 of the ASCII table without newline and the classifications justified in the linked proofs. To put A first, swap the initial state with A both in the rows and in every jump target.

|stage / 阶段|halt / 停|infinite / 永行|left / 余项|
|---|---:|---:|---:|
|[base.c](base.c)|10,685,953|22,380,863|101,484|
|[history](check.py)|0|100,874|610|
|[individual certificates / 逐项证据](witnesses.json)|58|523|29|
|[14 reductions / 十四项归约](reductions/README.md)|12|2|15|
|[last 15 / 末十五项](last.md)|1|10|4|

The last fifteen comprise [29, 5 and 8](last.md), [41, 129, 130, 423, 565, 566 and 569](returns.md), and [544 plus the four open cases](boundaries.md). In particular 29 halts after 4,241,457,739,226,329 work steps. Cases 545 and 546 have the same integer trajectory with different clocks. Case 547 has a complete triple recurrence and 596 has a word criterion. The last four cases have no decision from these reductions.

## Why the finite closures prove infinite runs

A configuration can be represented by the state, the head tag and two stacks, one per side with the nearest cell on top. Tag 0 denotes a virgin blank. Every other tag records the last writing slot numbered from 1 to 12, so the actual symbol is determined even when that slot wrote zero. Moving pushes the new tag on one stack and pops the other into the head. In all variants every registered pop possibility is tried. Whenever a new predecessor is registered, previously pending pops on that stack summary are revisited. The bottom pops a virgin blank and remains blank.

1. A window stores the nearest n tags. Pushing shifts a window, registering the displaced tag as a possible extension of the new window. Popping uses every registered extension. The head and both windows form a finite key with the machine state. A tag may also include a truncated history of tag digits in base 13, using its old cell or a specified neighbor. The current slot digit alone determines the read symbol.
2. Weighted windows additionally store the total tag weight on each stack modulo a fixed integer. Virgin blanks weigh zero. Pushing adds weight, popping subtracts it, and extension lookup requires matching residue. Any explicit prefix simulation is followed by building both stacks from bottom to top and registering all extensions.
3. Folded stacks use a word as a state name. On push, append the label of the new tag. If a suffix is $N+p$ copies of a block of an allowed length, remove p copies using the first matching length. Record the edge from the resulting name to the **actual previous name and uncompressed pushed tag**. All such edges remain possible on pop. Neither reversibility nor a unique parsing of folded words is assumed.

Induct on actual steps. At each step both true stack histories are represented by registered extensions or edges, and the state with those summaries occurs in the closure. The true push is therefore registered and the true pop is among the explored successors, independently of processing order. Saturation with no missing action proves an infinite run. Encountering a possible missing slot, exceeding any size limit or running out of simulation steps yields no such proof. A halt is counted only by exact simulation or by a proved return calculation.

The C pass tries a two-cell closure from the original blank start at the step-26 checkpoint and otherwise simulates through a budget of 8192 actions. The next pass tries eight window/history pairs listed in full() in [check.py](check.py). Of the 523 individual infinite certificates, 62 use history, 361 and 27 use the two weighted groups, and 73 use folding.

## Reproduction

Use Python 3.10 or later with assertions enabled, standard library only. From this directory the short replay is

    python check.py
    python reductions/check14.py
    python cases.py

The short replay begins at the 610 indexed entries. To reproduce the enumeration as well, compile the supplied C with GCC or Clang using 32-bit int and 64-bit unsigned long long. The following commands work with a Unix-style shared-library toolchain. On Windows use a Windows shared build and pass its DLL filename instead. Invoke the library once per process through the supplied driver.

    cc -std=c11 -O3 -shared -fPIC base.c -o base.so
    python check.py --library ./base.so

The full pass compares every regenerated index row in order. The printed final totals include the mathematical classifications from cases.json. The two additional scripts check finite entries, representative local transformations and arithmetic. Unbounded statements depend on the accompanying proofs. [Sanitized output](checked.txt) records the full pass and the local checks. No Lean verification is claimed for this appendix.
