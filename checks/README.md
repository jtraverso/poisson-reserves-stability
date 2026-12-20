# Verification records

The historical axiom reports concern the research sources built with Lean
v4.35.0-rc3 and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
AuditOptimalReserve.lean.txt covers the sharp two-block reserve.
AuditWarmFinal.lean.txt covers Final2, the warm atlas and the bridge counts.

The public library uses Lean modules, exposes the comparison interface and
uses a separate rewrite for the product congruence in TwoBlockExactPairs.
The historical transcripts predate these packaging changes. The current
proofs are imported by PoissonReserveSolution.lean. ComparedAxioms.lean.txt
prints the dependencies of all 23 targets after the build.

The manual workflow runs the Palomar mechanical checks on the selected
commit. A successful run concerns that commit and does not establish
registry acceptance.
