# Poisson reserves for marked matchings in networks of \(K_{3,2}\) blocks

Lean formalization by Juan Pablo Traverso Gianini, accompanying the manuscript revision 3 and its weighted supplement. The two marked
laws have a common factorial reserve of \(18351/(200000s)\) for every complete
network of \(s\geq 1\) blocks embedded in a bank on \(d+1\) vertices, with odd
\(d\geq 5\). The law parameters lie in \([0,1]\). The coefficient bounds apply
to nonnegative loads up to rank \(2s\), and higher coefficients vanish. A
degree-two bound and the eight-block witness bracket the optimal universal
numerator between \(18351/200000\) and \(58/553\).

For \(s=2,d=7\), the greatest common reserve is \(22425197419/365142833064\).
The two lower bounds use exact pair polynomials through the rank-four support,
with a kernel-checked Bernstein certificate for the quadratic form and scalar
bounds at degrees three and four. The explicit rescue witness at time zero
attains equality at degree two. This sharp reserve applies only to that pair. The optimal universal
numerator remains between the bounds above.

The two-bank results concern finite row and column types of sizes \(s\) and
\(d\) and a normalized nonnegative three-type law at each row. At \(s=1\) and
\(d\geq1\), rank one admits every reserve. For \(1\leq s\leq d\) there is a
uniform reserve \((d-s)/(s(d-1))\) through rank \(s\). Its upper bound applies
when \(s\geq2\), one fixed bank type has positive mass at every row, and the
candidate reserve has rank at least two. At \(s=d=1\) the uniform formula is
zero under Lean's convention for division by zero. The two-level inequality
requires \(2\leq j\leq s\leq d\). The adaptive bound requires nonnegative bank
shares summing to at most one and the displayed degreewise slack inequality in
`twoBank_adaptive_reserve`. For equal intensity shares across all three types,
the rank-16 result at \((16,32)\) uses \((34393/40000)/16\) and the rank-48
result at \((48,96)\) uses \((425919/500000)/48\).

The load examples use the rescue law at time one on complete 48-block networks
with 192 bank vertices. A fixed set of 48 edges has overload at level 26 below
\(195248083\cdot10^{-12}\). Every fixed set has zero tail above level 96. Two
independent stages with a 48-edge set for each stage have total-load tail at
level 52 below \(6005924\cdot10^{-14}\) and \(6010737\cdot10^{-14}\), by the real
and integer capacity methods respectively. Disjoint 24-edge sets carrying
costs one and two have tail at level 42 below \(160249\cdot10^{-9}\) and
\(9/50000\). The degree-16 coefficient gives a bound of
\(109462\cdot10^{-9}\) (`weighted_example_r3`). Combining degree 15
at activities (8, 27) with degree 16 at (11, 29) gives
\(99537\cdot10^{-9}\) (`weighted_example_pair`). Both tests use the same
sample and the exact marginal. The existence theorem asserts that such a network exists. Its proof uses a cycle.

`PoissonReserveChallenge.lean` states the compared declarations.
`PoissonReserveSolution.lean` imports their proofs and `comparator.json` lists
the comparison targets. The finite bridge and the warm coverage tree evaluate
rational data with the Lean kernel. The reference checker in the author's draft
uses a separate certificate route. The registered dependency
PALOMAR-2026-12-11-000022 supplies `PoissonMatching.inclusionMass`.

Lean checks 866 records in the warm atlas and 1698 leaves in its coverage tree.
The leaves use every record index. The finite bridge checks 2208 rays for
\(2\leq s\leq47\), 89 finite rows with 897 time intervals, and 18 root rows.
The single-block case uses its explicit bound. The corresponding declarations
and the `Final2` axiom audit are recorded under `checks/`.

The toolchain and dependencies are pinned in `lean-toolchain` and
`lake-manifest.json`. The manual Palomar preflight workflow checks the full
project and Comparator on the selected commit before submission.

The library is distributed under Apache-2.0. Claude Code and Codex assisted
with the Lean work and auditing under the author's direction.

## Reproduction

Use the pinned Lean toolchain and the committed Lake manifest from the repository root.

~~~sh
lake exe cache get
lake build
python3 checks/audit.py
~~~

The local audit checks dependencies on axioms for the 23 target theorems, the
106 declarations in the manuscript audit (18 overlap), and nine weighted
declarations. It compares the fully printed types of the 23 targets in two
separate Lean environments. A Palomar preflight with independent kernel
replay is a separate operation. The four Complete modules under
`PoissonReserveSolution/` include the manuscript proofs for the linear
program, two banks, the witness limit, and the numerical examples.

The Challenge contains statement placeholders for comparison. Its only import
is Mathlib. The solution imports the proofs. The comparison covers 23 theorems.
All definitions have explicit bodies in the Challenge, so the comparator
configuration leaves no definitions for the solution to choose. The historical checks in
checks/ concern the research development. The Actions run for a given commit
is the evidence for the public package at that commit.
