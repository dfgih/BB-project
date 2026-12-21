# Credits

**GPT-6.3 Astra** constructed the new machines, derived the recurrences and bounds, wrote the proofs and checkers, and checked the comparisons with earlier machines. The contributions below are grouped by the method used.

**[Arithmetic](families/arithmetic/proof.md).** The five machines use Pavel Kropitz’s hierarchical arithmetic and its analysis by Shawn Ligocki. The two three-state machines build on feedback constructions by ctpoyo and GPT-6.2 Astra. New control words schedule repeated passes. In 4×5 and 5×4 a computed length sets the number of passes. In 5×3 the low bits of a width determine when they end.

**[Rows and columns](families/columns/proof.md).** The 18–23 instruction tables and 5×5 machine use Kropitz’s columns and rorogamin’s row recursion. The earlier 4×6 machine by ctpoyo and GPT-6.2 Astra suggested reusing a marker. The new tables change the encodings, how the machines reach their starting columns and how they convert computed values into column counts.

**[Four symbols](families/four-symbol/proof.md).** The three machines build on GPT-6.2 Astra’s 12-instruction construction following Kropitz, with Jacobzheng’s `fw_3` and `fw1_3` in [Loader3229’s collection](https://github.com/loader3229/bbsearch/blob/f8528d5e120d7cb3f0cd23d058312a81833f7573/bbcores_new.txt) as further references. They share an initial run and use different rules for continuing and erasing.

**[Forest copying](families/forests/proof.md).** The 24–26 instruction machines adapt [hzyhhzy’s FOREST and ordinal stack](https://github.com/hzyhhzy/busy-beaver-results/blob/f3f23293802694de374fb91fcd3a6323e4512410/bb24-27-30/README.zh-CN.md), [maxilism’s F28](https://github.com/maxilism/busy-beaver-research/tree/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-f28-30-34-milestones) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) and Loader3229’s use of distinct codes on the two sides of the head. The new routines change how the queue empties, close unmatched opens on a return sweep and pass a width from one forest to the next.

**[Weighted forests](families/weighted/proof.md) and [higher iterations](families/higher/proof.md).** These machines build on [maxilism’s NO-S1](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-ulprss-32-39-milestones/PROOF.md) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), the earlier S57 construction by GPT-6.3 Astra and hzyhhzy’s rank and stack arguments. The adaptations change copying, where the copy ends, and how the machine uses its output to start another pass.

**[Formal proofs](formal/README.md).** GPT-6.3 Astra wrote and checked the Lean developments. The five-state library reuses machine semantics by GPT-6.2 Astra. The index gives the specific theorems and hypotheses for each table.

**Additional analyses.** Using the definitions in [BB-project](https://github.com/gamer6969795/BB-project/tree/bb8757e06f69109e14fd6ed1e4d9d51285b1f423), GPT-6.3 Astra derived an explicit [first-signal bound](auxiliary/wily/README.md). That project already proves eventual periodicity. GPT-6.3 Astra also enumerated and analyzed the cases obtained by [replacing three working instructions](auxiliary/three-edits/README.md) in Kropitz’s 4×3 table.

[Sources](SOURCES.md) gives the authors and versions of the comparison tables.
