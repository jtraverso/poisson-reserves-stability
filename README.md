# The factorial reserve for marked networks with fewer than 48 blocks

**Juan Pablo Traverso Gianini**

This formalization proves the finite range of Theorem 3.1 of *Poisson reserves for marked matchings in networks of K₃,₂ blocks*. For every complete marked network with 1 ≤ s < 48, the rescue and redirection laws each admit a factorial reserve of **(1147/12500)/s** through rank 2s. The result covers every allowed bank, including the exceptional pair (s,d) = (2,7), and holds in every universe.

[PoissonReserveBridgeChallenge.lean](PoissonReserveBridgeChallenge.lean) states the complete hypotheses and the two compared declarations. The [solution](PoissonReserveBridgeSolution.lean) uses the finite bridge and the direct proof of its exceptional case. The source proof modules come from [commit 2737751](https://github.com/jtraverso/poisson-reserves-stability/commit/2737751c838b7594ce4d7160be6bad6a8737c72c).

Build with `lake build`. On Linux with bubblewrap, run `lake comparator --config small-range.comparator.json` for the local comparison. The Palomar GitHub Actions preflight can also be started manually.

The certificates for sizes 35 through 47 are checked in groups of up to five rows. Lean composes the row checks and checks the same boundary and bank conditions.
