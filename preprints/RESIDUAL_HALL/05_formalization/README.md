# Frozen Lean companion

[English PDF](companion_en.pdf) · [Source](companion_en.md) · [Baseline source archive](frozen_sources.zip) · [Combined root](lean/PaperTwoPreprint.lean) · [Source hashes](freeze.json)

All paths beginning with `poisson-residual-hall` below refer to files inside the archive. No private checkout is required. The archive contains 181 verified files plus their three SHA-256 manifests. Extract the three sibling folders together. External packages and compiled objects are not bundled. The separate [extension directory](lean) is required for Preprint 1.0. The combined freeze consists of the archive and all fourteen files listed in the source manifest. The [public tag](https://github.com/jtraverso/poisson-reserves-stability/tree/residual-hall-v1.0) fixes the edition.

PaperTwoFrozen.lean (`poisson-residual-hall-review/PaperTwoFrozen.lean`) is the original entry point. The base revision is `a24c72f1f161a51ba95e952f3bb87627650c28ae`.

Use the clean reproduction procedure (`poisson-residual-hall/FREEZE.md`) in the archive. It describes the prerequisite checkouts and toolchain. Building only the Hall root omits the private profile and final integration.

| Source | Recorded scope |
|---|---|
| Hall (`poisson-residual-hall/lean/README.md`) | 56 modules |
| Cycle profile (`poisson-residual-hall-research/FORMAL.md`) | 43 modules |
| Integration (`poisson-residual-hall-review/README.md`) | 6 proof modules and the import root |
| Build and declaration audit (`poisson-residual-hall/freeze`) | 205 compiled modules including dependencies and a specification, 857 audited declarations |

The WECR adapter (`poisson-residual-hall/lean/check_wecr.py`) checks extracted definitions. The full external libraries and optional atlas path are outside the recorded audit. See the frozen log for the retained warnings and the three allowed axioms.

## Reproduce the combined freeze

Use Python with assertions enabled, Lean 4.35.0-rc3 and Certo Math 0.41.0. Extract the archive keeping LF endings. Set `WECR` to a folder containing `BlockExample.lean` and `BlockGraph.lean` from `WeightedPaper/Blocks`, and `Multigraph.lean` and `BipartiteFactorization.lean` from `OverfullWork` at [the WECR revision](https://github.com/jtraverso/weighted-edge-recoloring/tree/7dba2ef4bf66ea7028c0172dd8b8e13675637443/preprints/WECR/05_formalization/lean435). Use the pinned Mathlib and external packages, including Gale–Hoffman, with their compiled library directories on `LEAN_PATH`. Set `LEAN_EXE` to the matching executable. Do not put compiled Paper 1, matching or Paper 2 modules on that path. Use two output paths that do not yet exist.

Set `PAPER1` to a clean checkout of [Paper 1](https://github.com/jtraverso/poisson-reserves-stability/tree/10d06090f97a1b0be074efcdfdd79296c249807c), `MATCHING` to its separate [matching specification directory](https://github.com/jtraverso/poisson-matchings/tree/22d24d9d7cb1bf958e27960e29a49b83fd3ca444/formalization), and `FORMAL` to the absolute path of this directory. From the extracted `poisson-residual-hall` folder, run the following commands with absolute paths for the variables.

```text
python -B -X utf8 audit_numbers.py
python -B -X utf8 audit_incidence.py
python -B -X utf8 clean_build.py "$PAPER1" "$MATCHING" "$BASE" --jobs 2
python -B -X utf8 audit_clean.py "$BASE" --wecr "$WECR"
python -B -X utf8 "$FORMAL/rebuild.py" "$BASE" "$EXT"
```

Compare `$EXT/axioms.json` to the [new inventory](../02_validation/axioms.json). The extension builder checks the baseline plan, all 205 output hashes, the archive and each extension hash before it starts a new build. It queries the combined root for every named declaration and rejects any axiom outside the three-name allowlist.

## General center and reserve ceiling

[General center](lean/PaperTwoPreprint.lean) assembles the full graph criterion in `ResidualHall.Layout.all_centers`. [Reserve ceiling](lean/PaperTwoPreprint.lean) proves `ResidualHall.Tariff.ceiling_obstruction` at the endpoint 58/553. The comparisons are with 47/100000 and 14/100000000. Each exceeds the corresponding budget. The source of the ceiling is Paper 1, Theorem 3.2.

## Incremental audit input

The archived verification used the first 13 compiled modules in `rebuild.ORDER` from the preceding check. Their sources and the base archive are unchanged. After verifying the 205 base and 13 extension output digests, the check used the following input from this directory. To regenerate the same input, use Python with UTF-8, the pinned Lean toolchain, and the two verified output directories before the external dependencies on `LEAN_PATH`.

```python
from pathlib import Path
import rebuild

source = Path("lean/PaperTwoPreprint.lean").read_text(encoding="utf8").rstrip() + "\n\n"
for name in sorted(rebuild.inspect_sources()):
    source += f"#check @{name}\n#print axioms {name}\n"
Path("Probe.lean").write_bytes(source.encode())
```

Run `lean -j2 -M 5800 Probe.lean` in a scratch copy. The [input digest](../02_validation/extensions.txt) and [Lean output](../02_validation/declarations.txt) identify the exact check. The two warnings concern a deprecated spelling and a tactic separator. For a clean-room reproduction, use the complete build above.

## Current audit

- [Clean build](../02_validation/build.txt) and [baseline verification](../02_validation/lean-replay.txt)
- [Extension verification](../02_validation/extensions.txt), [signatures and axiom queries](../02_validation/declarations.txt)
- [Mathematical correspondence](../06_proof_ledger/README.md) and [review scope](../02_validation/REVIEW.md)

The complete cycle argument is in [GeneralCycle](lean/GeneralCycle.lean), [GeneralSampler](lean/GeneralSampler.lean) and [FairDirections](lean/FairDirections.lean). They start from the marked path weight and the physical output, with a disjoint summand for any unused bank vertices. The [signature report](../02_validation/declarations.txt) includes the precise hypotheses of `joint_formula` and `sampler_averaging`. The project counts exclude compiler-generated declarations and dependencies. The external WECR adapter is checked separately.

The baseline build log is retained from the preceding clean freeze. For this copy the 205 baseline outputs and 13 unchanged modules were checked by hash. The new root was checked together with queries for all 195 declarations outside the archive. The 857 base declarations and nine external WECR checks retain the preceding verification records. The procedure above performs a fresh build. The optional full atlas, the entire WECR repository and a rebuild of Mathlib are outside this audit.
