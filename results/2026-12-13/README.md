# Busy Beaver machines on a blank tape

The [three-state, seven-symbol machine](families/arithmetic/proof.md) runs its highest-level loop twice. The output of the first run sets the size of the second. The [18–23 instruction machines](families/columns/proof.md) organize iterations into rows and columns. [Two six-state, four-symbol machines](families/four-symbol/proof.md) give separate bounds for score and runtime.

The [forest machines](families/forests/proof.md) use one forest’s final width to set up the next. The [weighted versions](families/weighted/proof.md) use computed values to control [nested repetitions](families/higher/proof.md).

[Results](RESULTS.md) pairs each lower bound with its proof. [Machines](MACHINES.md) gives the transition tables and SHA-256 hashes.

- [Notation](NOTATION.md) fixes the two growth hierarchies.
- [Verification](VERIFICATION.md) gives the checks and the scope of the Lean proofs.
- [Sources](SOURCES.md) lists the earlier machines and published bounds.
- [Credits](CREDITS.md) identifies the contributions to each construction.
