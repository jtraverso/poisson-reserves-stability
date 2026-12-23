# The exact factorial reserve for two marked blocks and an eight-vertex bank

**Juan Pablo Traverso Gianini**

Theorem 4.2 of *Poisson reserves for marked matchings in networks of K₃,₂ blocks* is the source for this formalization. It studies the two marked laws on two complete blocks with an embedding into an eight-vertex bank. The exact common factorial reserve through rank four is **22425197419 / 365142833064**. The rescue and redirection bounds hold in every universe. The greatest-common-reserve theorem is stated in Type 0.

| Lean declaration | Claim |
|---|---|
| [`rescue27_exact_reserve`](PoissonReserve/Paper1/TwoBlockOptimalReserve.lean) | The lower bound for rescue at every time in [0,1] |
| [`redirection27_exact_reserve`](PoissonReserve/Paper1/TwoBlockOptimalReserve.lean) | The lower bound for redirection at every intensity in [0,1] |
| [`twoBlockOptimalReserve_isGreatest`](PoissonReserve/Paper1/TwoBlockOptimalWitness.lean) | No larger common reserve works. The witness is for rescue at time zero. |
| [`canonicalEdge_row_injective`](PoissonReserve/ConcreteBlockSampler.lean) | The canonical edges at the two columns of a block have distinct rows. |

The complete hypotheses, including the finite types and the bank embedding, are in [the Challenge](PoissonReserveSharp27Challenge.lean) and [the metadata](formalization.yaml). The Challenge imports Mathlib and provides the statement. The Solution imports the author's proofs. The earlier inclusion-mass result is used as a pinned [registered dependency](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000022&version=2).

This branch selects the solution's transitive source imports from commit [2737751](https://github.com/jtraverso/poisson-reserves-stability/commit/2737751c838b7594ce4d7160be6bad6a8737c72c) of the full formalization. It leaves those proof files byte-for-byte unchanged. Its Lake configuration, Challenge, Solution and metadata describe the narrower scope. The main branch includes the universal result, the bridge and the warm atlas.

Build with `lake build`. The registry configuration is [`gamma27.comparator.json`](gamma27.comparator.json). On a Linux machine with bubblewrap, `lake comparator --config gamma27.comparator.json` runs the local comparison. The standard Palomar GitHub Actions workflow can be started manually.
