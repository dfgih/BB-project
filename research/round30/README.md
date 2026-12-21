# Wily Coyote, Round 30: the Y_rX row is closed

Target: `1RB2LA1LA_2LA0RA2RC_---0LC2RA`, with the conventions of Rounds 28–29. E = D∘C on little-endian words, alpha(w) = 2^|w| − 3V(w), and the seed is `00` (coordinate 4).

## Outcome

**The whole Y_rX row of the Round 29 two-block table is excluded from the actual orbit, for every r ≥ 0.** Round 29 had excluded only r = 0, 1, and it called the r ≥ 2 family "a precise family still blocking the next step":

    84·4^r − 16 → 13 − 44·4^r → −2 − 44·4^r → −1 − 36·4^r → halt.

This round proves that no member of that family, for any r ≥ 2, is reached from the blank tape.

**Non-halting is still open.** The Y_rY_s row (r ≥ 1) is not closed (see §3), and longer block words are untouched.

## 1. The argument

Round 28's unique-parent theorem says every coordinate has at most one finite parent coordinate, and 4 is a source. So if a coordinate X is on the actual orbit, following parents from X must end at 4. To exclude X, it is enough to exhibit X's full parent chain and show that it ends at a source other than 4.

### r ≥ 15: one symbolic chain for all r at once

For n = r − 3, the canonical word of −2 − 44·4^r is

    01101010 (10)^n 011.

`pumped.py` computes the parent map exactly on pumped words u·v^(n−k)·w, valid for every n ≥ k. It does this in four steps:

1. **Apply d.** This flips the first bit of the ray. Flipping 1→0 lowers V by 1, so alpha rises by 3; flipping 0→1 lowers alpha by 3. This matches d(a) = a ± 3 according to the parity of a.
2. **Invert C.** H⁻¹ is computed by running the inverse of C one letter at a time. C maps each input bit to one output bit and changes state, and its letter table can be inverted in every state. Over the pumped block, the run requires the block to return to the state it started in. If it doesn't, copies of v are moved into u (which raises k) until it does. After that, the computation is literally the same for every n.
3. **Make the result canonical.** The periodic tail of the ray is rewritten as (10)^∞ and any trailing `10` pairs are stripped. Every case where this would depend on n raises an error instead of guessing.
4. **Apply the parent table.** Run the forward C pass over the pumped word (with the same return-to-state check), read off the end state, then apply the Round 28 parent table: no halt, halt ending in `111`, or source.

Result: an exact chain of **1,810 parent steps**, valid for all **r ≥ 15**. It passes through 13 − 44·4^r and 84·4^r − 16, and ends at the source **124·4^r + 4036101904**, which is never 4.

For r = 15, 16, 40 and 77, the script also runs the concrete chain for that r and confirms it agrees with the symbolic chain at every step.

### r = 2…14: finite certificates

Each of these r has an explicit parent chain to a source other than 4. The chains are 6 to 1,810 steps long; the roots are listed in `yx_full.log`.

### Independent forward check

`fwd_check.py` re-derives every edge forward. For each step, it applies E directly to the parent's canonical word and confirms the output has the child's coordinate. It checks all 9,056 edges for r = 2…16 and r = 22, and every edge holds with zero padding. This uses only E itself, not the inverse code.

## 2. What the result rests on

- **Round 28's unique-parent theorem.** It is proved in prose there. `check_parent.py` adds a check: my separately written parent map agrees with brute-force preimages on all 97,316 outputs from inputs of length ≤ 16.
- **Correctness of the symbolic engine** (`pumped.py`, about 100 lines). Its alpha formula is also tested against random pumped words.
- **No Lean kernel check yet.**

## 3. The Y_rY_s row (r ≥ 1): status

The predecessors are −2 + 12·4^r − 224·4^(r+s).

- **Small finite grid.** For r = 1…10 and s = 0…10, 106 of the 110 cases end at a source other than 4 (`yy_grid.json`). The other four, (1,2), (1,6), (2,2) and (2,5), run more than 300,000 parent steps without reaching any source:
  - their canonical word lengths creep slowly upward (from 13 to about 44 bits);
  - none of them meets the first 300,000 actual-orbit coordinates;
  - none of them merges with another.

  They may have infinite ancestry, which would also exclude them, but nothing here proves that.
- **Large r.** For r ≥ 22 the chain length doesn't depend on s, but it grows roughly like 2^(r/2): about 30k, 73k, 136k and 259k steps for r = 22, 24, 26, 28, and more than 400k for r ≥ 30. So no single affine chain like the Y_rX one exists. A uniform proof would need a recursive, counter-like description of these backward chains, not a pumped word.

## 4. Reproduce

    python3 check_round30.py

This needs only the Python standard library and takes about 1 minute. It writes a `.log` file for each check and `verification_summary.json`.

| File | What it does |
|---|---|
| `emap.py` | The passes A, B, C, D and E, alpha, and canonical words; checked against `Macro.lean` |
| `parent.py` | The exact parent map via the inverse transducer, and parent chains |
| `pumped.py` | The symbolic engine for pumped words |
| `yx_full.py` | The Y_rX proof: the symbolic chain for r ≥ 15 and finite chains for 2 ≤ r ≤ 14 |
| `fwd_check.py` | The forward E check of every edge |
| `yy_grid.py` | The concrete Y_rY_s grid |
