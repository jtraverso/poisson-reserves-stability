# The factorial reserve for marked networks with at least 48 blocks

**Juan Pablo Traverso Gianini**

This formalization proves the atlas range of Theorem 3.1 of *Poisson reserves for marked matchings in networks of K₃,₂ blocks*. For every complete marked network with 48 ≤ s, the rescue and redirection laws each admit a factorial reserve of **(18351/200000)/s** through rank 2s. The result holds for every allowed bank and in every universe.

[PoissonReserveAtlasChallenge.lean](PoissonReserveAtlasChallenge.lean) states the complete hypotheses and the two compared declarations. The [solution](PoissonReserveAtlasSolution.lean) combines the warm atlas and cold bounds. The source proof modules come from [commit 2737751](https://github.com/jtraverso/poisson-reserves-stability/commit/2737751c838b7594ce4d7160be6bad6a8737c72c).

Build with `lake build`. On Linux with bubblewrap, run `lake comparator --config large-range.comparator.json` for the local comparison. The Palomar GitHub Actions preflight can also be started manually.

The certificate checker computes each chunk's starting position directly and uses integer homogeneous Bernstein coefficients with a positive common denominator. Lean proves the sign test for the original rational polynomial. The stored certificate data are unchanged.

The atlas checks the original covering tree in thirty subtrees and reassembles their coverage in Lean. Its readers look up pre-normalized prices, with an equality proof against the original price list.
