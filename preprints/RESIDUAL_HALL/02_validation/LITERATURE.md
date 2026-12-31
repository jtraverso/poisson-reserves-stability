# Literature review and citation checks

**Status** Targeted review complete for the mathematical results, December 29, 2026. The search compared models and statements, including later uses of classical inequalities. It does not establish absolute priority.

## Final citation checks

- [5] The [journal article in the Umeå repository](https://umu.diva-portal.org/smash/get/diva2%3A1203756/FULLTEXT02.pdf) gives 95 (2020), 410–444 and DOI 10.1002/jgt.22561.
- [7] The [journal record](https://annals.math.princeton.edu/2020/192-3/p04) gives the bibliographic details. In the [authors’ text](https://web.math.princeton.edu/~huh/Lorentzian.pdf), the characterization by support and quadratic derivatives follows Theorem 2.25. Theorem 2.30 gives equivalence with complete log-concavity. The manuscript now identifies the two steps separately.
- [12] The [May 1989 issue](https://www.jstor.org/stable/i288464) confirms the authors, title, and pages 317–342.
- [13] The [publisher’s contents](https://mia.ele-math.com/volume/5/issue/2) list 05-35, Gao and Prékopa, pp. 315–333.
- [14] The [SIAM record](https://epubs.siam.org/doi/10.1137/21M1408294) and [volume index](https://dblp.uni-trier.de/db/journals/siamdm/siamdm37.html) identify the paper, volume 37 and pp. 516–555.

## What the paper uses

| Topic | Closest sources examined | Consequence for the paper |
|---|---|---|
| Factors and extension | [Vandenbussche and West](https://doi.org/10.37236/3594), [Karapetyan and Mkrtchyan](https://doi.org/10.1016/j.dam.2018.10.013) | Attribute the cut and edge-colorable subgraph framework. The exact two-support evaluation and the forced realization are the points to compare. |
| Prescribed colors | [Casselgren, Markström, and Pham](https://doi.org/10.1002/jgt.22561), [later hypercube results](https://doi.org/10.1007/s00373-022-02485-z), [Latin square completion](https://www.lars-daniel.se/papers/note_on_completing.pdf) | Sparse prescribed edges and rectangular completion are different settings. The paper fixes an internal seed and crossing copies in a multigraph. No claim about arbitrary precolorings follows. |
| Cost of recovery | [Fischer, Hartmann, Lendl, and Woeginger](https://doi.org/10.4230/LIPIcs.IPEC.2021.19) | Overlap of two assignments is a different cost from the number of allowed quartet reversals. |
| Binomial moment LP | [Prékopa 1988](https://doi.org/10.1287/opre.36.1.145), [Boros and Prékopa 1989](https://doi.org/10.1287/moor.14.2.317), [Prékopa 1990](https://doi.org/10.1287/opre.38.2.227), [Gao and Prékopa 2002](https://doi.org/10.7153/mia-05-35) | Upper and lower tail bounds from specified intersection sums, LP duality and few-point extremizers predate this paper. Treat Proposition 4.1 as a convenient specialization. With one exact mean and the remaining constraints one-sided, lowering conditional factorial moments is allowed. |
| Limited independence | [Schmidt, Siegel, and Srinivasan](https://doi.org/10.1137/S089548019223872X), [Ramachandra and Natarajan](https://doi.org/10.1137/21M1408294) | Credit the single factorial Markov inequality. Exact pairwise independence imposes equalities on pairs. The preprint imposes upper bounds in all degrees. The extra statement concerns simultaneous attainment for the tail and the mean excess, with a sufficient explicit threshold. |
| Weighted averaging | [Brändén and Huh, Theorems 2.25 and 2.30](https://doi.org/10.4007/annals.2020.192.3.4) | Use the known signature and support characterization. The sampling calculation supplies the conditional identity and interval. The extension concerns one private cycle at rescue parameter one. |
| Related publications by the author | [Paper 1](https://doi.org/10.5281/zenodo.25700866) and [WECR](https://doi.org/10.5281/zenodo.24521352) | Section 7 and Table 4 of Paper 1 supply the examples and budgets. The seed and host are inherited from WECR. Added commitments are essential. The earlier universal reserve remains unchanged. |

## Assessment

Search terms included one-sided and interval binomial moment constraints, sharp discrete moment bounds, factorial moment extremizers, Bernoulli tail and mean excess, limited independence, support completion, partial Latin squares, bipartite factor deficiency, and Lorentzian Hessian criteria. The older results motivate the method. In the material checked I did not find a statement giving both objectives under the specific full sequence of one-sided caps with the threshold in Theorem 4.2. This is a sufficient condition, without an assertion that the cutoff is necessary or the proof is the first possible one. The same caution applies to the abstract averaging criterion.

The earlier literature notes in the [source archive](../05_formalization/frozen_sources.zip) (`poisson-residual-hall/NOVEDAD.md`) are historical. The journal metadata for references 3–5 and printed links are recorded in the preprint. References 11–14 add the factorial bound and the closest moment comparisons. This is a source and scope review, not an independent referee report.
