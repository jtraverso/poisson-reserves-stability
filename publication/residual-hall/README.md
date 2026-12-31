# Residual factors and repair costs under Poisson moment bounds

[Preprint 1.0](https://github.com/jtraverso/poisson-reserves-stability/tree/residual-hall-v1.0/preprints/RESIDUAL_HALL) · [Zenodo](https://doi.org/10.5281/zenodo.25771804) · [Download checksums](zenodo.json) · [alphaXiv](https://www.alphaxiv.org/abs/2612.residual-factors-poisson-moment-bounds) · [Poster](poster.png) ([PDF](poster.pdf))

**Clean build passed on December 31, 2026.** [GitHub Actions run 52978744595](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52978744595/job/164032397044) completed on Ubuntu 24.04 with Lean 4.35.0-rc3. The [build log extract](clean-build.txt) preserves the module timings and verification results. The incremental audit described in the companion is the record at publication.

| Check | Result |
|---|---|
| Inputs | The edition manifest, three archived manifests, and independent rational calculations matched. |
| Clean build | 205 base modules with zero previous outputs, followed by 14 extension modules. Of 219 modules, 120 are from Paper 2, 98 from Paper 1, and one is the matching specification. Mathlib used the pinned dependency cache. |
| Lean declarations | 857 base declarations and 195 extension declarations passed. The extension axiom inventory matched byte for byte. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. |
| WECR | Nine checks against the four pinned source files passed. |
| Warnings | The final module retained the two style warnings recorded with the edition. |

The [first run](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52977251409) compiled the base but stopped at the source digest check. The original Paper 1 checkout used CRLF line endings. The [verified workflow](https://github.com/jtraverso/poisson-reserves-stability/blob/ed9305e38371a97092ba728adb76d08bb50cf2a1/.github/workflows/residual-hall.yml) checks out that revision with `core.autocrlf=true` for Paper 1 only and verifies all 98 frozen digests before compilation. Use this setting for a local replay on Linux as well. The [edition directory](https://github.com/jtraverso/poisson-reserves-stability/tree/residual-hall-v1.0/preprints/RESIDUAL_HALL) has the same Git tree `e9b2e24e8b1fcdaf00faf9ca5d842542e33fbf96` in the release and in the successful run.

The four files in the [public deposit](https://zenodo.org/records/25771804) were downloaded without authentication and compared by SHA-256 with the released files.
