# Reproduction

From the package root use Python 3.10 or later with assertions enabled and Tectonic with its TeX bundle.

```text
python -B 03_reproducibility/check.py
cd 01_manuscript
python -B ../03_reproducibility/md2tex.py residual_hall_en.md residual_hall_en.tex
tectonic -X compile --reruns 2 --keep-logs residual_hall_en.tex
cd ../05_formalization
python -B ../03_reproducibility/md2tex.py companion_en.md companion_en.tex
tectonic -X compile --reruns 2 --keep-logs companion_en.tex
```

Compare the checker output with [arithmetic.txt](../02_validation/arithmetic.txt). The checker requires only the standard library. It reconstructs the numerical comparisons from the displayed formulas. It does not establish the sampler or graph identities.

The manuscript PDF uses the two TikZ sources. The PNG previews in Markdown are crops of the corresponding rendered diagrams. The English series template comes from [Paper 1](https://github.com/jtraverso/poisson-reserves-stability/tree/eb711861d88a16c12159980468b956554234f9f0/preprints/POISSON_RESERVES). Input hashes refer to checked-out files in the named revisions. PDF metadata can vary on recompilation. Verify the supplied files before rebuilding with `sha256sum -c 04_integrity/SHA256SUMS` from the package root.

For the combined Lean build and declaration audit, see the [formal reproduction guide](../05_formalization/README.md). The proof sources include both the unchanged archive and the adjacent Lean directory.
