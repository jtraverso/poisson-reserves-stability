# A weighted overload bound below one in ten thousand

Exact boundary values for Proposition 7.4 in Section 7.3 of Preprint 1.0.

**Proposition.** Take the rescue law at $\lambda=1$ on any admissible network with 48 blocks and 192 bank vertices. Fix two disjoint sets $F_1,F_2$ of 24 edges each before sampling. Write $X=|M\cap F_1|$ and $Y=|M\cap F_2|$. Then

$$
\Pr(X+2Y\ge42)<99537/10^9<10^{-4}.
$$

**Proof.** For each pair of nonnegative activities $a,b$ define

$$
H_j(a,b;x,y)=[z^j](1+az)^x(1+bz)^y
=\sum_{i=0}^j\binom xi\binom y{j-i}a^ib^{j-i}.
$$

A binomial coefficient vanishes above its rank. Each marked edge has marginal $p=384425/1732752$. Giving the edges in $F_1,F_2$ activities $a,b$, respectively, and all other edges activity zero gives intensity $24p(a+b)$. Disjointness gives the product in the definition of $H_j$ on every outcome. Consequently Theorem 3.1 gives, for $j\le96$,

$$
\mathbb E H_j(a,b;X,Y)\le U_j(a,b)
=\frac{[384425(a+b)/72198]^j}{j!}
\prod_{\ell=0}^{j-1}\left(1-\frac{18351\ell}{9600000}\right).
$$

Use the statistic $T(x,y)=23 H_{15}(8,27;x,y)+H_{16}(11,29;x,y)$. It is nonnegative and nondecreasing in each count. An outcome with $x+2y\ge42$ and $x,y\le24$ dominates a point $(42-2k,k)$ for $9\le k\le21$. Indeed, take $k=\min(y,21)$. Direct integer evaluation on this boundary gives the following values.

| $x$ | $y$ | $T(x,y)$ |
|---:|---:|---:|
| 24 | 9 | 8476725152050311675827170070 |
| 22 | 10 | 8499218817737283477943275318 |
| 20 | 11 | 8510216170540131122076969315 |
| 18 | 12 | 8511075122489415902693796819 |
| 16 | 13 | 8503829588272836907404015787 |
| 14 | 14 | 8491346417013953010487997643 |
| 12 | 15 | 8477513123971079606750253756 |
| 10 | 16 | 8467462375634925211258866055 |
| 8 | 17 | 8467840486901077392644416679 |
| 6 | 18 | 8487128879823138117778166463 |
| 4 | 19 | 8536029682278450461748201177 |
| 2 | 20 | 8627929628072099680486696773 |
| 0 | 21 | 8779460461211700316410031125 |

Thus $D=8467462375634925211258866055$ at $(10,16)$ is the minimum. Pointwise $D\,\mathbf 1_{\{X+2Y\ge42\}}\le T(X,Y)$. Taking expectations and dividing by $D$ gives

$$
\Pr(X+2Y\ge42)\le
\frac{23U_{15}(8,27)+U_{16}(11,29)}{D}
<\frac{99537}{10^9}.
$$

The last comparison is rational. Both tests use the same sample. Only linearity of expectation is needed. $\square$

**Choice of tests.** The search normalized activities by their sum, scanned pairs of degrees and balanced their values on the 13 boundary points. The factor 23 permits a short integer certificate. The real-valued search has no role in the proof. The resulting bound is approximately $0.00009953603924$, a 9.07% reduction from the degree-16 bound in revision 3. No optimality claim is made. The universal reserve and the costs remain unchanged.

**Independent arithmetic.** [The Certo script](../03_reproducibility/mix.py) multiplies the factors one at a time, checks all 244 event states on the 25 by 25 grid, checks a deliberately false control, and verifies both final comparisons. The polynomial certificates check constant rational inequalities. The probabilistic argument appears above. See [the replay output](mix.log).
