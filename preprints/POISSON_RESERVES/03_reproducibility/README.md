# Reproduction / Reproducción

From a clean copy of the [edition root](../../../README.md), use Python 3.12 with the versions in [requirements.txt](requirements.txt). Run `python -B scripts/verify_publication.py`. The script checks SHA-256 hashes, logged Lean results and the two language editions. It regenerates the manuscript TeX, Figure 3 data and two-block certificate, and replays all ten rows of Table 4. No network service is used by the verifier.

## Typesetting

Keep the directory layout intact. The two manuscript Markdown files in 01_manuscript are the source of the corresponding TeX files. Run `python md2tex.py INPUT.md OUTPUT.tex` from this directory with the manuscript paths. Use `python guides.py` in a working copy to regenerate the formal companion and proof ledger. Compile each TeX file from its own directory with `tectonic -X compile --reruns 2 --keep-logs FILE.tex`. Use the same font and package bundle. PDF serialization may depend on the build environment. The [page report](../02_validation/render.json) identifies the supplied PDF files.

## Scope

El [complemento de Lean](../05_formalization/companion_es.md) indica cómo recompilar el proyecto congelado. El verificador local coteja las fuentes, los tipos registrados y las dependencias de axiomas a partir de la evidencia guardada. No compila Lean.

The historical archives in [reference](reference) use Certo Math 0.40.0 in a separate environment. Extract each into its own directory. The finite bridge additionally needs NumPy. From each extraction, the original commands were

~~~sh
python atlas_091755.py --manifest atlas-091755-manifest.json
~~~

~~~sh
python finite_bridge_091751.py --g 0.09176
python finite_bridge_certo.py finite-bridge-1147-12500.json
~~~

~~~sh
python two_bank_reserve.py
~~~

These independent historical calculations document Section 8. The private verifier checks their recorded counts and integrity. The main proof uses the Lean partition.
