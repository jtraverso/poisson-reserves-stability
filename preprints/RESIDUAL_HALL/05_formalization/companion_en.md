# Formal companion to Residual factors and repair costs under Poisson moment bounds

**Preprint 1.0 · December 31, 2026**

[DOI 10.5281/zenodo.25771804](https://doi.org/10.5281/zenodo.25771804)

## 1. Reading the formal statements

The three demand columns of Table 1 in the paper refer to the same crossing prescriptions, marginal, and budgets. The quantifiers change. The universal column ranges over laws satisfying the stated upper bounds. The private column narrows those inequalities. The final column fixes one law.

### 1.1. The graph and the two budgets

In `poisson-residual-hall/lean/ResidualHall` begin with `Flow.lean` for the rectangle criterion and `Network.lean` for the fixed layout. `PaperTwoPreprint.lean` proves the extension criterion of Theorem 3.1. In `all_centers`, one layout works for every simple center $H$. The proof eliminates the unknown exterior, computes the surviving capacities, and applies `block_iff`. It requires no assumption that $qk\le n$.

For the matching center, `Unrestricted.lean` and `PaperTwo.lean` connect repair to both budget tests under $qk\le n$. Only spent matching quartets may be reversed. In the combined root, `ceiling_obstruction` certifies the two strict comparisons following Corollary 4.3. The attaining laws lift to weighted witnesses by `weighted_max`.

`Moments.lean`, `Minimum.lean`, and `Weighted.lean` separate factorial Markov bounds, interpolation, and the subset lift. `Uniform.lean` proves simultaneous worst cases at the two original thresholds over the entire parameter interval. `Sampler.lean` and `Auxiliary.lean` specify the sampling law. `RelayTable.lean` in the profile directory gives the four boundary tests under rescue.

### 1.2. The private profile

`PinnedLaw.lean` and `PinnedBand.lean` use the event of all proposals. Dividing the unnormalized masses by $z^{48}$ gives the conditional probabilities in (14). `Rotation.lean` uses 48 blocks and bank order 192. `Composition.lean` proves the sharp profile and common reserve for independent copies. `LocalHistory.lean` gives the conditional upper bound for just the requested weights and degrees.

**Table 1.** Lean entry points for the moment bounds, cycle profile, and joint law.

| Result | Lean declaration | Scope |
|---|---|---|
| Theorem 4.2 | `theorem42` | Both maxima and a common weighted witness |
| Lemma 6.1 | `lemma61` | Conditional law, Hessians and all degrees |
| Lemma 6.1 | `rescue_cycle` | Private coefficients from (10) for arbitrary cycle length |
| Section 5.2 | `sampler48` | Identification with the original 48-block law |
| Corollary 6.3 | `corollary63` | Both budgets and both private upper bounds |
| Equation (10) | `joint_formula` | Proposal and rejection probabilities |
| Lemma 6.1 | `sampler_averaging` | Averaging for the original sampler |

### 1.3. Reading the extensions

The first five names in Table 1 belong to `ResidualHall.Extension`. The final two belong to `ResidualHall.General`. In `Attainment.lean` the argument named $\mu$ denotes the total mean $\lambda$ of Section 4. The two inequalities $a\le\lambda<a+1$ specify the floor. The predicate `Both` contains the two universal upper bounds and their simultaneous attainment on a three-point space. In `Maxima.lean`, `count_bound` specializes arbitrary nonnegative weights to ones. Conversely, `weighted_attainment` lifts the witness by choosing a uniform subset of the given size. The lemma `all_caps` recovers degrees zero and one from normalization and the marginal.

`LowTable.lean` checks the 8,083 pairs with $10\le a<128$ and $0\le i<a$ by integer cross multiplication in the kernel. In `LowBounds.lean`, `combine` joins this finite part to the analytic estimate for the remaining integers. The proof of the infinite range uses no numerical approximation to the exponential function.

In `CycleBand.lean`, `Live` expresses strict positivity on every squarefree monomial of the given degree. The predicate `Good` excludes a positive two-dimensional subspace for each final quadratic derivative. These are the support and signature conditions used in the paper. Lean proves averaging directly by polarization, as explained in Section 3 below. It does not import a general library of Lorentzian polynomials.

For the arbitrary cycle, `CycleProjection.lean` takes the right side of (10) and sums by inclusion and exclusion. It writes $\eta(U)$ as the mean of the product over $i\in U$ of the numbers of shared rows requesting $i$. Expanding the product counts choices of distinct rows, each with probability $2^{-|U|}$. Thus it gives the same $\eta$ as in Section 5.2. In particular, $\eta(U\cup\{i\})\le2\eta(U)$ for $i\notin U$.

Here is a useful check on the calculation from (10). Divide each rejection intersection by the corresponding proposal probability and call the result $g(R)$. With $m=s-|R|>0$, adding a rejected position costs at least $4m-1$ in the next denominator factor and at least one in the following factor. Since $(u+2b_0)/z\le1$, the two terms obtained by splitting on the new position give
$$
2m\,g(R\cup\{i\})\le g(R).
$$
For disjoint $R,A$, write $H(R,A)=\sum_{U\subseteq A}(-1)^{|U|}g(R\cup U)$. Induction on $|A|$ gives $0\le H(R,A)\le g(R)$. Indeed, inserting $i$ subtracts $H(R\cup\{i\},A)$, which lies between zero and $g(R)/m$ by induction. Starting at $g(R)$, at most $m$ such subtractions occur. The case $m=0$ needs no subtraction. Taking $R=\varnothing$ gives a per-position loss at most $1/(2s)$, enough for the Hessian test. This route avoids an assumption that the projected coefficients already form a probability law.

`TariffData.lean` checks the eight entries of Table 4 before rounding. `Tariff.lean` transfers them from rational arithmetic to the real moment bounds and constructs the witnesses. For each admissible demand $k$, `Safe` requires both strict budget inequalities for every law satisfying the weighted caps. The adjacent witnesses and monotonicity in $k$ yield four equivalences, two with $k\le25$ and two with $k\le50$. No extremal count law is asserted to be the output of a bank.

### 1.4. From the bank sampler to equation (10)

`GeneralCycle.lean` builds the physical incidence structure on $\mathbb Z/s\mathbb Z$ for $s\ge3$. Two distinct source blocks meeting in a row have opposite labels and request each other. The columns and row vertices occupy $4s$ vertices. A disjoint summand of size $d+1-4s$ supplies the additional vertices. The assumptions $d$ odd and $4s\le d+1$ ensure that the bank has a perfect matching.

`GeneralSampler.lean` uses the marked rescue law at parameter one. The theorem `normalized` proves that its weights sum to one and are nonnegative. In `exact_bank`, column swaps cancel factors outside $R$. A block in $R$ has its private pair in the bank, so only the second column can supply an extra marked pair. Selecting those columns in $B\subseteq R$ forces $|R|+|B|$ disjoint pairs. The conditional bank mass follows from uniform matching inclusions. Averaging the local injection, gate, row choice, and clock produces the factors $z$, $u$, and $b_0$ in (10).

`FairDirections.lean` evaluates the same finite sum in two orders. Given the shared row choices, summing over directions counts the available rows. Given the directions, a collision forces opposite choices at one row. With distinct targets, independence cancels the factor of two per target. This proves `eta_coins`. The theorem `joint_formula` states (10) with the collision-free probability, before inclusion and exclusion. The theorem `projected` then identifies the actual inclusion coefficients. Finally, `sampler_averaging` transfers the coefficient inequality to the sampler itself.

At $s=48,d=191$, `sampler48` also gives the identification in the earlier fixed-size encoding. The intercycle comparisons remain specific to these parameters. Theorem 5.1 uses the exact law in Lean. The shorter binomial argument in the text gives a second proof of its cutoffs.

## 2. Reproducing the checks

Extract the three sibling folders in `frozen_sources.zip` together. The base revision is `a24c72f1f161a51ba95e952f3bb87627650c28ae`. Follow `FREEZE.md` there, then run `rebuild.py` as described in the formalization directory. The combined entry point is `PaperTwoPreprint.lean`. The file `freeze.json` pins the base archive and every extension source.

The build uses Lean 4.35.0-rc3 and Mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e`. In addition to Table 2, the build includes 98 modules from the first paper and one matching specification.

**Table 2.** Disjoint counts in the combined development. The integration row includes three compatibility names.

| Group | Modules | Theorems | Auxiliary declarations | Total declarations |
|---|---|---|---|---|
| Residual graph and law | 56 | 287 | 159 | 446 |
| Private profile | 43 | 226 | 153 | 379 |
| Integration | 7 | 24 | 8 | 32 |
| Extensions | 10 | 68 | 38 | 106 |
| General sampler | 3 | 41 | 35 | 76 |
| General center and reserve ceiling | 1 | 8 | 5 | 13 |
| Total | 120 | 654 | 398 | 1,052 |

The combined build has 219 modules. The audit checks the hashes of the 205 baseline modules and 13 unchanged modules. Lean checks the new root and reports the signatures and axioms of all 195 declarations outside the base archive. It uses the pinned external dependencies listed in the reproduction guide. The allowed dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The WECR adapter separately checked nine statements against definitions extracted from four pinned files. The complete external library and the optional full atlas are outside this build.

The arithmetic audit reproduced seven rational reports and six checks with Certo Math 0.41.0. An additional count uses the incidence cycle of length 96. A collision-free selection of $a$ directed choices is a matching of that cycle. Splitting on a specified edge gives $\binom{96-a}a+\binom{95-a}{a-1}$ choices, with second term zero at $a=0$. Division by $2^a\binom{48}a$ yields the average in (11). All 49 moments agree with Section 5. Certo receipts are external checks and are not premises of Lean theorems.

## 3. An elementary averaging argument

Here is a direct proof of the concavity step in Lemma 6.1. The interval test there bounds the number of positive eigenvalues for final quadratic derivatives. At dimension 48 the interval test is tight for general interval matrices. Split 48 indices into two equal groups. Put $U$ within groups and $U-2e$ between groups off the diagonal, and zero on the diagonal. The vector with values $1,-1$ on the two groups gives Rayleigh quotient $-U+48e$.

We give the propagation step. At a positive point $x$, consider a remaining derivative polynomial $P$ of degree $p\ge3$ on its free variables. Write $g=\nabla P$, $H=\nabla^2P$, and $H_i=\nabla^2\partial_iP$. Assume each $H_i$ has at most one positive eigenvalue, as just proved at the bottom of the induction. For any such matrix $K$ with $x^\top Kx>0$, the form is nonpositive on the $K$-orthogonal complement of $x$. Projection gives $K\preceq(Kx)(Kx)^\top/(x^\top Kx)$. Applying this to $H_i$ with Euler's identity yields
$$
H_i\preceq\frac{p-2}{(p-1)g_i}(He_i)(He_i)^\top,\qquad
H\preceq\frac{HDH}{p-1},\qquad D=\operatorname{diag}(x_i/g_i),
$$
where we summed with weights $x_i$ and used $\sum_i x_iH_i=(p-2)H$.

The symmetric matrix $B=D^{1/2}HD^{1/2}/(p-1)$ satisfies $B\preceq B^2$ and fixes the positive vector $D^{-1/2}x$. Conjugating $B$ by $\operatorname{diag}(D^{-1/2}x)$ gives a stochastic matrix with positive off-diagonal entries. The maximum norm bounds the eigenvalues in modulus by one, and the maximum principle forces a fixed vector to be constant. Thus 1 is simple, and $\lambda\le\lambda^2$ forces all remaining eigenvalues to be nonpositive. Congruence gives the same bound on the number of positive eigenvalues of $H$.

For $f=J_j$, applying the projection once more gives $\nabla^2f\preceq(j-1)\nabla f\nabla f^\top/(jf)$. Thus $f^{1/j}$ is concave, also at the boundary by continuity. The $s$ rotations of $w$ have equal values under $f$ and average to the constant vector $W/s$. Concavity proves the claim.

## Appendix A. Corrections to the coefficient ratios

The bound $Q_j\le N-Cj$ is tight at the first two steps. Near the other end, the number of unoccupied positions is small and gives further constraints. We record the resulting corrections separately because they leave the maximum demands in Table 1 of the paper unchanged.

Use $Q_j,q_i,N,C$ from Section 6 of the paper. The argument pair $(N,j)$ distinguishes a transition bound from a moment cap. Set $B_1(N,j)=N-Cj$. For $l=2,3,4,5$ define recursively
$$
T_l(N,j)=\frac{(j)_2(N-j)_{l-2}}{(N-1)_{l-1}},\quad
\delta_l=\frac{B_{l-1}(48,50-l)-q_{50-l}}{T_l(48,50-l)},\quad
B_l=B_{l-1}-\delta_l T_l. \tag{18}
$$
Thus $\delta_2=1-C$, $\delta_3=2-C-q_{47}$, and the next two coefficients are determined by $q_{46},q_{45}$.

**Theorem A.1** (successive corrections). For every $m\ge1$, $N=48m$ and $0\le j\le N$, one has $Q_j\le B_l(N,j)$ for $2\le l\le5$. Each coefficient is the largest uniform value with the preceding terms fixed and the multiplier in (18). In particular,
$$
Q_j\le B_4(N,j)-\delta_5\frac{(j)_2(N-j)_3}{(N-1)_4},
\qquad \delta_5\approx 5.1571739918\cdot10^{-14}.
$$
The last improvement is strict for $2\le j\le N-3$.

*Proof.* Put $u=\delta_2/47$, $v=\delta_3/(47)_2$, $w=\delta_4/(47)_3$ and $s=\delta_5/(47)_4$. The finite inputs, obtained from (12) of the paper and (18), are
$$
\begin{aligned}
q_a&\le48-Ca-(a)_2\{u+v(48-a)+w(48-a)_2+s(48-a)_3\}
\quad(0\le a\le48),\\
u&\ge240v,\qquad v\ge1000w,\qquad w\ge1000s,\qquad s>0.
\end{aligned} \tag{19}
$$
To check the first line start with the 49 differences $48-Ca-q_a$. For $h=0,1,2,3$, divide the current difference at $a=48-h$ by $(48-h)_2h!$ and subtract this quotient times $(a)_2(48-a)_h$ at every index. Each new minimum is zero. The four quotients are precisely $u,v,w,s$. All four coefficients are positive, so the fifth-order bound implies each earlier bound.

Use the distribution of compositions in (17) of the paper. For any function $G$ on the integers from 0 to 48 with nondecreasing increments $g(a)=G(a+1)-G(a)$ we have
$$
\mathbb E\sum_l \mathcal LG(a_l)\le0,\quad
\mathcal LG(a)=(48-a)(j-a)g(a)-a(N-48-j+a)g(a-1). \tag{20}
$$
Terms with zero rate are omitted. Indeed, propose moving one unit from a coordinate of size $b$ to a different coordinate of size $a$ at rate $b(48-a)$. Summing changes of $\sum_lG(a_l)$ over ordered pairs gives the displayed operator. Pair each move with its reverse, orienting the pair so $a\ge b-1$. The forward change is nonnegative. The reverse mass times rate divided by the forward mass times rate is
$$
\frac{M_{a+1}M_{b-1}(a+1)(49-b)}{M_aM_b b(48-a)}
=\frac{q_a/(48-a)}{q_{b-1}/(49-b)}\ge1
$$
by the additional comparison
$$
\frac{q_i}{48-i}<\frac{q_{i+1}}{47-i}\qquad(0\le i<47).
$$
For this finite check, substitute $q_i=(i+1)M_{i+1}/(\mu M_i)$ from Section 6.2 of the paper. Cross multiplication reduces the comparison to $(47-i)(i+1)M_{i+1}^2<(48-i)(i+2)M_i M_{i+2}$. The exact coefficient calculation in (11) and (12) verifies all 47 cases. The paired contribution is therefore nonpositive. For a single cycle no move is possible.

The operator acts on a function $G$, whereas $g$ is its forward increment. In particular, for $G_l(a)=(a)_{l+1}/(l+1)$ the increment is $(a)_l$. Substitution in (20) gives
$$
\mathcal LG_l(a)=(48-l)(j-l)(a)_l-(N-l)(a)_{l+1}.
$$
This shift of the index explains the triangular system.

For $2\le j\le N$ choose $g(i)=xi-y(i)_2+z'(i)_3-t(i)_4$ using the following triangular system, solved from the last line upward.
$$
\begin{aligned}
(N-1)x&=u+46v+2070w+91080s-46(j-2)y,\\
(N-2)y&=v+90w+5940s-45(j-3)z',\\
(N-3)z'&=w+132s-44(j-4)t,\\
(N-4)t&=s.
\end{aligned} \tag{21}
$$
For clarity, $(N-3)z'$ lies between $w$ and $w+134s$, since $-2\le j-4\le N-4$ and $N\ge48$. Hence $z'\ge62t$. Similarly $0<(N-2)y\le1.1v$ by bounding $-1\le j-3\le N-3$ and using (19). Now $(N-1)x\ge u+46v-46(1.1v)\ge235v$, so $x\ge92y$. For $0\le i\le46$,
$$
g(i+1)-g(i)=x-2iy+(i)_2(3z'-4(i-2)t)\ge0.
$$
Substitution in (20) gives
$$
\mathcal LG(a)=47x(j-1)a-
\{u+v(48-a)+w(48-a)_2+s(48-a)_3\}(a)_2.
$$
Summing and using (19) in (17) yields $Q_j\le N-Cj-47x(j)_2$. Eliminating $y,z',t$ in (21) gives
$$
47x=\sum_{l=2}^5\delta_l\frac{(N-j)_{l-2}}{(N-1)_{l-1}}.
$$
This proves the bound for $j\ge2$. For $j=0,1$ all corrections vanish and (17) is exact. Equality in the single-cycle comparison at $j=50-l$ precludes increasing $\delta_l$ uniformly. ∎

If only the steps $j<N$ are included, the best coefficient of $(j)_2$ alone in the loss from $N-Cj$ is
$$
\frac{1-C}{N-1}+\frac{\delta_3}{(N-1)(N-2)}.
$$
Indeed $N-j\ge1$, and at $j=N-1$ the composition has one part 47 and all other parts 48. Thus $Q_{N-1}=q_{47}$ forces equality. Including $j=N$ lowers the best coefficient to $(1-C)/(N-1)$ since $Q_N=0$.
