# Aperiodic censorship

[![Lean](https://github.com/smartbart1/aperiodic-censorship/actions/workflows/lean.yml/badge.svg)](https://github.com/smartbart1/aperiodic-censorship/actions/workflows/lean.yml)

Lean 4 formalisation accompanying

> B. F. 't Hart, *The Fate of an Observer in a Traversable Wormhole: Aperiodic Censorship and Conformal Cyclic Conversation*, Cryptologica Preprints CP-2612.04472 (2026). [research.bartthart.dev](https://research.bartthart.dev)

- **Part I, numerics.** Every number in the paper, from the Weyl vector of II₂₅,₁ to the seating length of Delft, as a kernel-checked statement.
- **Part II, structure.** Theorem 5.1 (aperiodic censorship), Novikov consistency of the review process, Zeno repair, and the no-hair theorem for vans.

CI rejects unproved goals. To check locally:

```
lake build
lake env lean AperiodicCensorship.lean
```
