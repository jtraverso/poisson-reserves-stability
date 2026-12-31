# Residual factors and repair costs under Poisson moment bounds

**Juan Pablo Traverso Gianini** · Independent researcher, Santiago, Chile · jtraverso@gmail.com · ORCID 0009-0003-6068-4096

**Preprint 1.0 · December 31, 2026**

[DOI 10.5281/zenodo.25771804](https://doi.org/10.5281/zenodo.25771804)

### Abstract

We construct edge precolorings of regular block multigraphs for which the number of unavailable edges in a designated matching determines both extendibility and the minimum number of prescribed switches needed for repair. We ask how much demand can be guaranteed from upper bounds on weighted factorial moments alone. For a family of Poisson moment bounds with mean $\lambda\ge10$, we prove that the best single-order bound is sharp simultaneously for the tail probability and the expected excess whenever the integer threshold is at least $2\lfloor\lambda\rfloor+3$. A distribution on at most three counts attains both maxima. We then consider a sampling rule that retains initial marks and rejects certain additional proposals using a random perfect matching. For 48 and 96 designated edges, universal moment bounds guarantee 23 and 45 target colors at the specified budgets. Sharp moment bounds for the designated edges raise these maxima to 25 and 50. The sampling rule itself permits 26 and 51. We prove that constant weights maximize every coefficient on a single cycle of any admissible size and obtain the sharp common reserve for independent copies of the 48-block cycle.

**2020 Mathematics Subject Classification.** Primary 05C70, 05C15. Secondary 60C05, 60E15, 68V20.

**Keywords.** Edge precoloring extension, bipartite factor, factorial moment, Poisson reserve, repair cost.

## 1. Introduction

Suppose three colors remain unfinished on the same 177 vertices on each side of a cut. Each color must use at least 15 edges of a specified matching. If 44 of its 96 edges remain available, completion is impossible. Whether 45 suffice depends on where the other edges lie and on whether a color can leave the block. We give a precoloring for which 45 suffice and the prescribed internal edges force every completion to stay inside the block. Restoring one matching edge then repairs the instance with 44 survivors.

This example raises a probability question. Suppose we know how often each matching edge is spent and have upper bounds for every weighted factorial moment of the spent set. How much would we gain by keeping the sampling law itself? The answer depends on the event being tested. In our construction the same statistic measures failure and repair, so we can compare the two kinds of information at fixed budgets for both quantities.

### 1.1. Main results

Write $n$ for the original matching size, $k$ for the number of target colors, and $q$ for the minimum number of matching edges per color. The parameters satisfy $n\ge3$, $k,q\ge1$, $k+q\le n$, and $n+k\le 2n-2$. The other colors and part of each target color have already been prescribed. The random set of spent edges specifies which four-edge prescriptions are in force. A switch restores one spent matching edge by reversing its quartet. Prescriptions outside the matching stay fixed.

> **Main Theorem** (completion and risk). In the matching-center family of Section 3, assume $kq\le n$. If $X$ matching edges are spent, the precoloring extends exactly when $X\le n-kq$. The minimum number of switches needed for extension is
$$
D_X=(X-n+kq)_+.
$$
Require both $\Pr(D_X>0)$ and $\mathbb E D_X$ to be strictly smaller than the budget in Table 1. The last three columns give the largest demand $kq$ guaranteed under the respective hypotheses. Each maximum is also the largest number of target colors, attained with $q=1$.

**Table 1.** Largest guaranteed demand under the same marginal $\mu=384425/1732752$ and the same two strict tests in each row. The middle model uses either the best common private reserve or the sharp upper bound in each degree. Both give the same integer maximum.

| $n$ | Budget | Universal moments | Private moments | Rescue law |
|---|---|---|---|---|
| $48$ | $1/5000$ | $23$ | $25$ | $26$ |
| $96$ | $7/10^8$ | $45$ | $50$ | $51$ |

The budgets are the one-cycle and two-cycle benchmarks in Table 4 of [1]. We keep them fixed and apply each to both the failure probability and the expected number of switches. Section 5 computes the marginal from the sampling rule. Section 3 proves the deterministic assertion. Theorem 4.2 gives a sufficient condition for sharpness, and Corollary 4.3, Theorem 5.1, and Corollary 6.3 establish the three demand columns.

The first gain, two or five colors, comes from replacing a bound valid for all networks by one tailored to the designated edges. The remaining gain is one color in each instance. This last comparison uses upper bounds in every degree. Knowing all moments as equalities would determine the count distribution itself.

The private positions are one specified edge per block, each incident to a row belonging to that block alone. Theorem 6.2 identifies the largest possible weighted coefficient in every degree for a fixed sum of weights on independent copies of the 48-block cycle. Constant weights attain all the maxima. The second moment fixes the largest common reserve. Lemma 6.1 gives the single-cycle averaging step for every cycle of length at least three and every admissible bank order.

### 1.2. Relation to earlier work

The marked matching laws of [1] give upper bounds on the load of fixed edge sets. We use the reserve proved there without changing the sampler. The host comes from the block construction for weighted edge recoloring across a cut [2], abbreviated WECR below. The crossing prescriptions in Section 3 are additional data. The result concerns their extension with all prescribed colors fixed. It places no obstruction on the original internal seed alone.

The cut criterion we use is a form of bipartite factor theory [3, 4]. On the $d$-dimensional hypercube, [5] guarantees extension of every proper partial $d$-edge coloring with at most $d-1$ prescribed edges. Here we design the prescribed entries so that the remaining obstruction can be counted exactly. The linear programming approach to binomial moments goes back to Prékopa [6] and Boros and Prékopa [12]. Gao and Prékopa [13] give bounds from specified sums of intersection probabilities. Ramachandra and Natarajan [14] analyze tight bounds under pairwise independence. We fix the mean and impose upper bounds on higher moments. The sign of the constraints permits the same two adjacent lower atoms for all orders. Theorem 4.2 determines a range where a single factorial moment already gives equality for two objectives.

The estimate in (2) is the binomial moment inequality used by Schmidt, Siegel, and Srinivasan [11]. For the within-cycle averaging step we use the Lorentzian criterion of Brändén and Huh [7]. The model-specific step is to establish the needed coefficient interval under a single conditioning event.

## 2. Residual factors across a cut

All graphs are finite. Parallel copies carry distinct labels. For a bipartite multigraph $G$ with parts $U,V$ of size $m$, let $c_G(S,T)$ count copies between $S\subseteq U$ and $T\subseteq V$. Let $\nu_k(G)$ be the maximum number of copies in a subgraph of maximum degree at most $k$. Throughout, $k$ is a positive integer.

### 2.1. From cuts to fixed events

**Lemma 2.1** (residual rectangles). There are $k$ copy-disjoint perfect matchings if and only if
$$
c_G(S,T)\ge k(|S|+|T|-m) \qquad(S\subseteq U,\ T\subseteq V). \tag{1}
$$
Suppose (1) holds before spending. For each rectangle with $|S|+|T|>m$, let $b_{S,T}$ be the initial left side minus the right side and $X_{S,T}$ the number of copies spent there. Failure after spending is the union of the events $X_{S,T}\ge b_{S,T}+1$.

*Proof.* Give each source-to-row and column-to-sink arc capacity $k$ and each crossing copy capacity one. The cut with $S$ and $V\setminus T$ on the source side has capacity $k(m-|S|)+c_G(S,T)+k(m-|T|)$. Integral flow of value $km$ therefore gives exactly the criterion for a spanning $k$-regular subgraph. Every regular bipartite multigraph of positive degree has a perfect matching by Hall's theorem. Repeated removal gives the colors. In fact any subgraph of maximum degree at most $k$ splits into $k$ matchings by pairing missing degree units across the cut, decomposing the resulting regular graph, and deleting the added copies. Finally, spending subtracts exactly $X_{S,T}$ from the left side of (1). ∎

For $k=1$ an empty rectangle of size sum greater than $m$ contains one of size sum $m+1$. A protected copy rules out emptiness. More generally, one may bound $X_{S,T}$ by the load of any fixed set of trials to which spent copies in that rectangle map injectively. For a nonnegative integer load $X$ write $(X)_j=X(X-1)\cdots(X-j+1)$ and $(X)_0=1$. Then
$$
\Pr(X\ge L)\le\min_{1\le j\le L}\frac{\mathbb E(X)_j}{(L)_j}. \tag{2}
$$
Only known moments need be used. A threshold above the support gives probability zero. Summing over the fixed rectangles requires no independence. The examples below avoid this sum entirely.

### 2.2. Two complete support rectangles

Take $n$ central vertices and $b$ auxiliary vertices on each side, with $0\le b<n$, and put $q=n-b$. Between central vertices put an arbitrary multigraph $H$. In each central-to-auxiliary rectangle put $c\ge1$ protected copies per pair. Initially leave the auxiliary-to-auxiliary rectangle empty.

> **Figure 1.** Rows are left vertices and columns are right vertices. The two support rectangles can each carry at most $bk$ copies. In a full factor the center must carry $kq$ copies when the corner is empty. The right panel shows the cyclic assignment for $b=4$, $c=1$, $k=2$, and row totals $3,2,3$.

![Support rectangles and cyclic assignment](figures/fig1.png)

**Theorem 2.2** (size and saturation). For a vector of central degrees $d$ put
$$
A(d)=\min\left\{bk,\ \sum_{i=1}^n\min\{bc,k-d_i\}\right\}.
$$
For a central selection $Y\subseteq H$ write $d_L(Y),d_R(Y)$ for its degree vectors. Then
$$
\nu_k(G)=\max_{\Delta(Y)\le k}\{|Y|+A(d_L(Y))+A(d_R(Y))\}. \tag{3}
$$
A full factor exists exactly when some selection of $kq$ central copies has all central degrees between $(k-bc)_+$ and $k$. If $k\le bc$, even with arbitrary additional copies in the corner,
$$
\nu_k(G)=2bk+\min\{\nu_k(H),kq\}. \tag{4}
$$

*Proof.* Fix $Y$. A central row has at most $\min\{bc,k-d_i\}$ places available in its support rectangle. Truncate these quotas to total $A(d)$ and assign consecutive places to auxiliary vertices in cyclic order, continuing where the preceding row ended. No pair receives more than $c$ copies, and no auxiliary vertex receives more than $k$. Apply the construction independently on both sides. If $b=0$ there is nothing to assign. This proves (3).

For saturation the auxiliary vertices need $bk$ places on each side. The remaining $kq$ edges must be central, and each central deficit must be at most $bc$. These conditions suffice by the same assignment. If $k\le bc$, choose $\min\{\nu_k(H),kq\}$ central edges from a maximum selection. Each support rectangle can then carry $bk$ edges. At most $2bk$ edges outside the center can be used even if the corner is available, and the total cannot exceed $k(n+b)$. These two upper bounds give (4). ∎

For $n=4$, $b=k=2$, and $c=1$, four independent edges in the center suffice. Four edges of a simple star give $\nu_2(H)=2$ and leave a deficit of two. Counting surviving edges alone would miss this distinction.

**Corollary 2.3** (repair). Assume $k\le bc$. Let the original center $H_0$ have maximum degree at most $k$ and $M\ge kq$ copies. If $S$ is spent, restoring $T\subseteq S$ suffices exactly when $|T|\ge (|S|-M+kq)_+$. With nonnegative prices the cheapest repair restores that many least expensive copies.

*Proof.* Every subset of $H_0$ already satisfies the upper degree constraint. Substitute $M-|S|+|T|$ for $\nu_k(H)$ in (4) and minimize over $T$. ∎

## 3. A precoloring in the WECR block graph

We now realize the center as the set of all remaining pairs of a particular type. The distinction between an assigned inventory and all available copies matters here. A shortage in an assigned inventory need not prevent a completion elsewhere.

### 3.1. The host and the forced block

Use the parameter $a=2n-3$ of [2]. The block width, number of initial colors, degree, and diagonal increment are
$$
w=2a+6=4n,\qquad t=a+1,\qquad D=2(a+2)w+t+1,\qquad h=D-w-4-t.
$$
Each side has two exceptional vertices and $a+2$ ordinary blocks of width $w$, indexed from zero. Each ordinary block has two distinguished coordinates, one for each exceptional index. In every initial color put one internal edge between the two distinguished vertices of left block 0 and one between those of right block 1. These $2t$ edges form the internal seed.

Across the cut, corresponding exceptional vertices have one copy between them. Each exceptional vertex has two copies to every opposite ordinary vertex, with $t$ additional copies to its corresponding distinguished vertex in right block 0 for a left exceptional vertex, or left block 1 for a right exceptional vertex. Ordinary vertices face only the block of the same index. Within each such pair of blocks every pair has one copy. Add $h$ copies to every diagonal and another $t$ to each diagonal except the two distinguished ones in each of blocks 0 and 1. Summing incidences gives degree $D$ at every vertex.

Consider a factorization into $D$ perfect matchings preserving the seed, allowing a single global renaming of colors. In every initial color, all $w$ vertices of right block 0 need partners, but only $w-2$ ordinary partners are free on the left. Both left exceptional vertices must therefore go to this block. Both right exceptional vertices must likewise go to left block 1. Thus block 2 is isolated in every initial color, whatever the exterior completion.

Conversely, the exterior can be filled in all initial colors. Use the exceptional pairs with the indicated distinguished vertices and the identity at every remaining ordinary coordinate outside block 2. The required exceptional pairs have $2+t$ copies and the diagonals have at least $1+h\ge t$. Reserve a different diagonal label for each initial color.

### 3.2. Prescribing the crossings

Write the coordinates of block 2 on either side as $A_i,B_i,C_i,E_i$, $0\le i<n$. An arrow always goes from a left coordinate to a right coordinate. The same letter at the head of one arrow and the tail of another denotes two different vertices. Let $H$ be any simple bipartite graph on the pairs $(i,j)$.

In early color $d$, $0\le d<n$, put $j=i+d\bmod n$ for each $i$. If $(i,j)$ is absent from $H$, prescribe the quartet
$$
A_i\to B_j,\qquad B_j\to C_i,\qquad C_i\to E_j,\qquad E_j\to A_i.
$$
Otherwise prescribe the four corresponding diagonals. In a fixed early color the quartets partition the coordinates. Over all early colors each pair $(i,j)$ occurs once.

In target color $n+\ell$, $0\le\ell<k$, take $0\le i<q$ and put
$$
e=i+\ell,\qquad f=i+k-1-\ell,\qquad
B_i\to E_e,\quad E_e\to C_f,\quad C_f\to A_i.
$$
There is no modular reduction here. Both indices are at most $q+k-2<n$. In this color use diagonals at all unused $E$ and $C$ coordinates. Each of the remaining $t-n-k$ initial colors uses the identity throughout block 2.

> **Figure 2.** A missing central pair uses the four crossings at left. Replacing them with diagonals returns $A_i\to B_j$ to the center. The three crossings at right belong to one target color. The two columns in each panel represent opposite sides of the cut.

![Early quartet and target relay](figures/fig2.png)

**Theorem 3.1** (extension in the full graph). Under the parameter restrictions of Section 1, the prescriptions are proper and extend to a factorization if and only if $\nu_k(H)\ge kq$. The deficit in the number of edges needed to fill the isolated target matchings is $(kq-\nu_k(H))_+$. For the repair assertion assume $kq\le n$. Start from the matching of pairs $(i,i)$ and spend $X$ of them by prescribing their quartets. Reversing a spent quartet means replacing it by the four diagonals of its early color. The minimum number of reversals of spent quartets is $(X-n+kq)_+$.

*Proof.* The indices $e,f$ are injective in $i$ for each target. In the first and last crossing the pair determines $i,\ell$. The middle pair determines them too, since $e+f=2i+k-1$. None of the three types appears among the early crossings. Diagonals have their reserved labels. This proves properness, including the case $k>q$.

In every target color the remaining left vertices are all $A_i$ and the $B_i$ with $i\ge q$. On the right they are all $B_i$ and the $A_i$ with $i\ge q$. Between the two central families $A_L,B_R$ the unused pairs are exactly $H$. Each of the two support rectangles has at least one copy per pair. On its diagonals the target labels are available. The auxiliary corner may have further copies. Since $b=n-q\ge k$, (4) applies with $c=1$. Its size bound is attained by a selection that splits into $k$ matchings, one for each common set of holes. Diagonal copies can be relabeled to match their assigned colors. This proves the deficit formula. Isolation proves necessity even with no exterior prescriptions.

When the deficit is zero, complete the exterior as above. The $t$ initial colors consume all $2t$ internal seed edges. Deleting those colors therefore leaves a $(D-t)$-regular bipartite multigraph, which splits into perfect matchings. For a matching center each reversal restores one pair, and the four replacement labels are available. Corollary 2.3 gives the cost. ∎

If $kq>n$, even restoring the entire matching leaves too few central copies. For example, $n=10$ and $k=q=5$ require 25 central edges. No number of reversals of spent quartets suffices. Allowing other reversals changes the problem. Starting with the full matching, release the 15 pairs $(i,i+r\bmod 10)$ for $0\le i<5$ and $1\le r\le3$. The resulting 25 edges have maximum degree four, so Theorem 3.1 gives an extension.

For $n=96$, $k=3$, and $q=15$, the number of free vertices on either side per target color is $2n-q=177$. The 45 survivors in the opening example can be split by the support construction. Although there are 190 initial colors, only three are left for this joint completion.

## 4. What the moment bounds guarantee

For the matching center we can now forget the rest of the graph. We need the tail of one count and its mean excess above the last feasible count.

### 4.1. The information retained

Let $I_i$ indicate that designated edge $i$ is spent, and let $X=\sum_i I_i$. For deterministic nonnegative weights $w$ put $W=\sum_i w_i$ and $J_j(w)=\mathbb E e_j((w_i I_i)_i)$, where $e_j$ is the elementary symmetric polynomial of degree $j$. Fix
$$
\mu=\frac{384425}{1732752},\qquad g=\frac{18351}{200000}.
$$
For $n=48$ or $96$ and $0\le c\le g$, our first information model consists of $\mathbb E I_i=\mu$ for all $i$ and
$$
j!J_j(w)\le(\mu W)^j\prod_{i=0}^{j-1}(1-ic/n)
\quad(1\le j\le n,\ w\ge0). \tag{5}
$$
Only these $n$ positions are tested. Theorem 3.1 of [1] gives (5) at $g$ for the private positions in a cycle of 48 blocks. For two independent cycles the unit-weight assertion follows from the common-rate case of Proposition 7.2 of [1], since $j-1\le95<48/g$. Arbitrary weights may have unequal totals on the two cycles. For these weights we use Theorem 6.2 below, which proves (5) with a larger parameter for the private positions.

Set $\lambda=n\mu$. Unit weights give upper bounds $B_j(c)=\lambda^j\prod_{i<j}(1-ic/n)$ on $\mathbb E(X)_j$. Conversely, for any count law on $\{0,\ldots,n\}$ with these bounds and mean $\lambda$, choose a uniform subset conditional on its size. Each marginal is $\mu$, and Maclaurin's inequality gives
$$
j!J_j(w)=\mathbb E(X)_j\,\frac{e_j(w)}{\binom nj}
\le B_j(c)(W/n)^j.
$$
Thus only unit weights are needed for the upper bounds, and every extremal count law lifts to the weighted model. It need not lift to the full bank sampler.

### 4.2. A discrete moment bound with equality

**Proposition 4.1** (adjacent integers). Let $2\le L\le n$ and $0\le\lambda\le L-1$. Suppose there is a law on $\{0,\ldots,n\}$ with mean $\lambda$ satisfying $\mathbb E f_j(X)\le B_j$ for a specified collection of orders $2\le j\le n$, where $f_j(x)=(x)_j$. For $0\le a\le L-2$, let $\ell_{ja}$ be the affine interpolant at $a,a+1$ and put $d_{ja}=f_j(L)-\ell_{ja}(L)$. The maximum of $\Pr(X\ge L)$ equals
$$
v=\min\left(\{\lambda/L\}\ \cup\
\left\{\frac{B_j-\ell_{ja}(\lambda)}{d_{ja}}:d_{ja}>0\right\}\right). \tag{6}
$$
It is attained on at most three integers.

*Proof.* The successive differences of $f_j$ on the nonnegative integers are $j(x)_{j-1}$ and are nondecreasing. Hence $f_j-\ell_{ja}$ is nonnegative at every integer and nondecreasing beyond $a+1$. In particular $d_{ja}\ge0$. Taking expectations gives all the bounds in (6), including the first by Markov's inequality.

Put mass $v$ at $L$. Since $0\le v\le\lambda/L<1$, the remaining conditional mean $y=(\lambda-Lv)/(1-v)$ lies in $[0,L-1]$. Choose $a=\min\{\lfloor y\rfloor,L-2\}$ and interpolate on $a,a+1$ to realize that mean. The resulting moment is $\ell_{ja}(\lambda)+v d_{ja}$. For a positive gap use (6). For a zero gap the existence of a feasible law and the supporting line give $\ell_{ja}(\lambda)\le B_j$. The same two lower atoms work for every order. ∎

For repairs write $L=n-kq+1$, so $D_X=(X-L+1)_+$. For $1\le j\le L$,
$$
(x-L+1)_+\le (x)_j/(L)_j\quad(x=0,1,\ldots)
\quad\Longleftrightarrow\quad 2j\ge L+1. \tag{7}
$$
Indeed, the right side of the inequality at $x=L$ equals one. Its next increment is $j/(L+1-j)$, and all subsequent increments are at least as large. The necessity test uses $x=L+1$.

### 4.3. When one order is enough

For this subsection let $n$ be arbitrary, $\mu=\lambda/n$, and $0\le c\le1$. Put $\theta=c\mu$. The upper moments in (5) take the form
$$
B_j=\prod_{i=0}^{j-1}(\lambda-i\theta),\qquad
R_j=B_j/(L)_j,\qquad U=\min_{1\le j\le L}R_j. \tag{8}
$$
When $c>0$ and $n/c$ is an integer these are the factorial moments of $\mathrm{Bin}(n/c,c\mu)$. For nonintegral $n/c$ we use the finite product only. At $c=0$ it is the Poisson moment $\lambda^j$.

**Theorem 4.2** (simultaneous sharpness above the mean). Let $a=\lfloor\lambda\rfloor\ge10$ and $2a+3\le L\le n$. Among laws on $\{0,\ldots,n\}$ of mean $\lambda$ satisfying $\mathbb E(X)_j\le B_j$ for $2\le j\le n$, the maxima of $\Pr(X\ge L)$ and $\mathbb E(X-L+1)_+$ both equal $U$. One law attains both, also after lifting to the weighted model (5).

*Proof.* We have $\theta\le\mu<1/2$ and $R_{j+1}/R_j=(\lambda-j\theta)/(L-j)$. If $2j<L+1$ then $L-j\ge\lceil L/2\rceil>\lambda$, so $R_{j+1}<R_j$. Thus any minimizing order works in (7), giving both upper bounds.

Place mass $U$ at $L$ and spread the rest between the adjacent integers bracketing $y=(\lambda-LU)/(1-U)$. Here $0\le y\le\lambda$ by $U\le R_1$. Above order $a+1$ only the upper atom contributes. At orders through $L$ its contribution is bounded by (8), and higher moments vanish.

For the remaining orders, let $m_j$ be the piecewise linear interpolation of $(x)_j$ at $\lambda$ on the integer grid. The lower atoms together contribute at most $m_j$ by monotonicity. We bound the two contributions separately. For $2\le j\le a+1$ put
$$
P_j=\left(1-\frac{2a-1}{4(a+1)^2}\right)
\prod_{i=2}^{j-1}\frac{a+1-i}{a-i/2},\qquad
T_j=\prod_{i=j}^{a+1}\frac{a+1}{2a+3-i}. \tag{9}
$$
Writing $\lambda=a+\xi$ gives $B_2-m_2=\lambda(1-\theta)-\xi(1-\xi)\ge a/2-1/4$. Also $B_2\le(a+1)^2$ and $m_{i+1}\le(a+1-i)m_i$. Consequently $m_j/B_j\le P_j$. The upper atom contributes the fraction $U/R_j\le R_{a+2}/R_j\le T_j$ of the allowed moment.

It remains to show $P_j+T_j\le1$. For $10\le a<128$ this is a finite rational check. Start with $P_2$ from (9) and $T_2=(a+1)^a/(2a+1)_a$. For each $j=2,\ldots,a+1$ compare the sum to one, then multiply $P_j$ by $(a+1-j)/(a-j/2)$ and $T_j$ by $(2a+3-j)/(a+1)$. The accompanying script checks all 8,083 pairs.

For $a\ge128$ and $j\le a/2$, use $1-x\le e^{-x}$ in $T_j$. With $h=a+2-j$ this gives
$$
T_j\le\exp\left(-\frac{h(h+1)}{4a+6}\right)\le e^{-a/16}
\le\frac1{4a}\le1-P_2\le1-P_j.
$$
For $j>a/2$ the same inequality applied to $P_j$ gives
$$
P_j\le\exp\left(-\frac{(j-3)(j-2)}{4a}\right)\le e^{-a/20}
\le\frac1{4a}\le\frac1{a+2}\le1-T_j.
$$
Indeed $4a e^{-a/20}$ decreases from a value below one at 128. This proves feasibility in every degree. The lower atoms are below $L$, so both objectives equal $U$. Apply the uniform subset construction of Section 4.1. ∎

The condition is sufficient. The simpler rule $L\ge2\lambda$ without a size restriction fails. Take $n=L=6$, $\lambda=3$, and $c=0$. At order three the minimum in (8) is $9/40$. Equality would force all lower mass onto $\{0,1,2\}$, giving mean at most $2+4(9/40)<3$.

### 4.4. The universal budgets

**Corollary 4.3** (critical reserves). For $(n,L)=(48,26),(96,52)$ and $0\le c\le g$, both worst cases equal $U=U_{n,L}(c)$. Each strict budget in Table 1 holds for both objectives exactly when $c$ exceeds a critical value in $(0.0823170908,0.0823170909)$ and $(0.0626120607,0.0626120608)$, respectively. At $c=g$ the largest guaranteed demands are 23 and 45.

**Table 2.** Common worst failure probability and expected cost from (8), rounded to nine significant digits. Parentheses give a minimizing order. The middle column of values uses the earlier reserve parameter of [1].

| $(n,L)$ | $c=0$ | $c=1/91$ | $c=g$ |
|---|---|---|---|
| $(48,26)$ | $2.46154190\cdot10^{-4}$ (16) | $2.39475962\cdot10^{-4}$ (16) | $1.95248082\cdot10^{-4}$ (16) |
| $(96,52)$ | $9.55950457\cdot10^{-8}$ (31) | $9.06341361\cdot10^{-8}$ (31) | $6.00592314\cdot10^{-8}$ (32) |

*Proof.* The values of $a$ are 10 and 21. Apply Theorem 4.2. Starting at $R_1=\lambda/L$, the recurrence in its proof gives the entries in Table 2. Evaluating at the two rational endpoints of each indicated interval gives a minimum above the budget on the left and below it on the right. Every minimizing order is at least two. The minimum is continuous and strictly decreasing.

For one additional unit of demand the thresholds are 25 and 51. At $c=g$, the same recurrence gives minima greater than $21/100000$ and $8/10^8$, respectively. Both exceed the budgets, and Theorem 4.2 applies again. Monotonicity in demand and the choice $q=1$ prove the claim. ∎

**Robustness of the universal column.** Theorem 3.2 of [1] bounds any universal reserve constant common to redirection and rescue by $58/553$. Even at that ceiling, (8) gives
$$
U_{48,25}(58/553)>47/10^5,\qquad U_{96,51}(58/553)>14/10^8.
$$
The minimizing orders are 15 and 31, respectively. Theorem 4.2 makes both bounds attainable in the moment model. Since the caps in (5) decrease with $c$, the same witnesses remain admissible for every smaller $c$. Thus improving $g$ up to this ceiling would leave the guarantees at 23 and 45. This argument places no ceiling on a constant for rescue alone.

## 5. Keeping the rescue law

We first describe which private proposals survive. The count distribution then gives the entries of Table 3. Only the first rejection probability is needed to locate the two demand thresholds.

### 5.1. The private positions

In each group of 48 indices take the cycle network of [1] with rescue parameter one and bank order 192. Block $i$ has rows $A_i,C_{i-1},C_i$ and columns $B_i,E_i$, with cyclic indices within the group. Only the private pair $A_iB_i$ is read out. Its presence in the output spends the corresponding central edge in Section 3. The bank influences the precoloring only through these indicators. For $n=96$ the two networks and banks are independent.

We describe the joint sampling law needed for this projection. In each block choose a uniform injection of the two columns into the three rows and independently open a gate with probability $3/4$. Each shared row chooses either incident block with equal probability. Each private row chooses its block or the null symbol with equal probability. All these choices are independent. An injected pair is initially marked if its row chose this block and the gate opened. Write $P_i$ for the local marks and $R_i$ for their covered rows.

Conditional on these choices the bank $T$ has density $\prod_i\kappa_i(T)$ relative to the uniform perfect matching on the 192 vertices, where
$$
\kappa_i(T)=
\begin{cases}
2 &\text{if }P_i\cap T\ne\varnothing,\\
0 &\text{if }T\cap(R_i\times K_i^{\mathrm{all}})\not\subseteq P_i,\\
1 &\text{otherwise}.
\end{cases}
$$
Here $K_i^{\mathrm{all}}=\{B_i,E_i\}$. This is the completion rule of Appendix B of [1]. Interchanging the columns of a block averages its factor to one and preserves every other factor. Thus the product integrates to one. The density depends on the preliminary choices only through the marks, as required by the conditional redraw in [1].

The private position is proposed if the injection sends $B_i$ to $A_i$ and either the row chooses the block or it chooses null and an independent clock rings. The clock probability is
$$
\alpha=\frac13+\frac{1}{6d(1-1/d-3/(8d(d-2)))},\qquad d=191.
$$
An initially marked proposal is kept. Any other private proposal is kept exactly when its pair is absent from $T$. This is the private part of rescue. Write $S_i$ for a proposal, $U_i$ for an initially unmarked proposal, and $F_i$ for $U_i$ together with $A_iB_i\in T$. Set
$$
z=\Pr(S_i)=\frac{1+\alpha}{6}=\frac{191644}{861831},\qquad
u=\Pr(U_i)=z-\frac18,\qquad b_0=\frac{\alpha}{16}.
$$
The independent proposals give an immediate domination $X\le Y$ with $Y\sim\mathrm{Bin}(n,z)$. In fact this domination already proves the positive guarantees for demands 26 and 51. The critical values in Corollary 4.3 concern what follows from the moment bounds alone.

### 5.2. Joint rejection probabilities

For $B$ a subset of the cycle, let $\eta(B)$ be the probability that independent fair choices of left or right shared row by the indices in $B$ select distinct rows. Put $D_l=\prod_{i=0}^{l-1}(191-2i)$, including $D_0=1$. For $R\subseteq J$ in one cycle, write $h=|R|$ and $j=|J|$. Then
$$
\Pr\left(\bigcap_{i\in J} S_i\cap\bigcap_{i\in R} F_i\right)
=z^{j-h}\sum_{B\subseteq R}
\frac{u^{h-|B|}b_0^{|B|}\eta(B)}{D_{h+|B|}}. \tag{10}
$$

To see this, require $U_i$ in $R$ and proposals on $J\setminus R$. Integrate the indicator of the $h$ private bank pairs. Column swaps outside $R$ preserve the indicator, so the corresponding density factors disappear. In a block of $R$, column $B_i$ has no mark. If $E_i$ has a mark, its row cannot be paired to the already occupied $B_i$. The factor is therefore one plus the indicator of the marked pair in the bank. Otherwise the factor is one.

Expanding this product chooses a subset $B$ of blocks requiring a second bank pair. In each such block the private injection has probability $1/3$. The private row must choose null, the clock must ring, the gate must open, and the chosen shared row must request the block. Generate the direction by a separate fair coin conditional on the private injection. For a fixed coin outcome the product, including the private injection, is $(1/3)(1/2)\alpha(3/4)(1/2)=b_0$. Averaging over these independent directions gives $\eta(B)$. Colliding directions would require opposite choices by a single shared row. Without collisions these choices are independent. Finally, successive exposure of $h+|B|$ disjoint pairs costs $1/D_{h+|B|}$. This proves (10), including the case of 96 pairs. In particular
$$
\Pr(I_i=1)=z-u/191-b_0/D_2=\mu.
$$

### 5.3. Exact count distribution

Let $c_a$ denote the average of $\eta(B)$ over subsets of size $a$. A collision fixes two opposite directions on adjacent vertices. Simultaneous collisions must form a matching of the cycle. There are $\binom{48-t}{t}+\binom{47-t}{t-1}$ matchings of size $t$, according as a specified edge is absent or present, with the second term zero at $t=0$. By inclusion and exclusion,
$$
c_a=\binom{48}{a}^{-1}\sum_{t=0}^{\lfloor a/2\rfloor}
(-1/4)^t\frac{48}{48-t}\binom{48-t}{t}\binom{48-2t}{a-2t}. \tag{11}
$$
Average (10) over nested subsets of fixed sizes. The innermost subset is uniform by counting, even though the spent set need not be exchangeable. Excluding all rejections gives the single-cycle moments
$$
\begin{aligned}
h_r&=\sum_{a=0}^r\binom ra u^{r-a}b_0^a c_a/D_{r+a},\\
M_j&=\mathbb E\binom{X}{j}
=\binom{48}{j}\sum_{r=0}^j(-1)^r\binom jr z^{j-r}h_r.
\end{aligned} \tag{12}
$$
For $m$ independent cycles write $N=48m$ and now let $X$ count all spent positions. Define
$$
F(t)=\sum_{a=0}^{48}M_a t^a,\qquad A_j=[t^j]F(t)^m.
$$
Since $\mathbb E t^X=F(t-1)^m$, the probability of $x$ hits is
$$
p_x=\sum_{j=x}^N(-1)^{j-x}\binom jx A_j. \tag{13}
$$
Every specified pattern of size $x$ has probability at least $(1/8)^x(2/3)^{N-x}$. Require the initial private mark at each selected index and exclude its private injection elsewhere. These requirements use independent local choices and force the pattern regardless of the bank.

**Theorem 5.1** (exact rescue budgets). With one and two independent cycles, respectively, the largest demands in Theorem 3.1 satisfying both strict budgets of Table 1 are 26 and 51.

**Table 3.** The last feasible demand and its successor under rescue. Values are rounded to seven significant digits. The final column counts expected quartet reversals.

| $n$ | $kq$ | $L$ | $\Pr(X\ge L)$ | $\mathbb E D_X$ |
|---|---|---|---|---|
| $48$ | $26$ | $23$ | $7.491855\cdot10^{-5}$ | $1.040760\cdot10^{-4}$ |
| $48$ | $27$ | $22$ | $2.403848\cdot10^{-4}$ | $3.444608\cdot10^{-4}$ |
| $96$ | $51$ | $46$ | $2.505987\cdot10^{-8}$ | $3.547374\cdot10^{-8}$ |
| $96$ | $52$ | $45$ | $8.068917\cdot10^{-8}$ | $1.161629\cdot10^{-7}$ |

*Proof.* The positive direction uses the proposal count $Y\sim\mathrm{Bin}(n,z)$. The expected excess bounds the failure probability. At $L=23,46$ the binomial excesses are below $11/10^5$ and $4/10^8$, respectively.

For the converse, (10) with $R=\{i\}$ shows that $F_i$ has probability $z-\mu$ and is independent of the vector of proposals outside $i$. Indeed the formula factors for every subset of outside proposals, and inclusion and exclusion gives every binary pattern. Proposals in another cycle are independent as well. On $Y\ge L$, if $X<L$, some position $i$ was rejected and at least $L-1$ other positions were proposed. A union bound over $i$ gives
$$
\Pr(X\ge L)\ge\Pr(Y\ge L)-n(z-\mu)\Pr(\mathrm{Bin}(n-1,z)\ge L-1).
$$
At $L=22,45$ the right sides exceed $23/10^5$ and $77/10^9$, respectively. These exceed the budgets. All four comparisons use the finite binomial sum with terms $\binom ni z^i(1-z)^{n-i}$. Monotonicity and $q=1$ finish the proof. ∎

This argument uses only first-order rejection information. Equations (11)–(13) give the actual probabilities and costs in Table 3 and the coefficients for Section 6.

For the extremizer in Theorem 4.2, a single reversal suffices on every failing outcome. Under rescue the excess can be larger. For instance, in the first row of Table 3 the last column divided by the preceding one gives approximately 1.39 reversals conditional on failure.

## 6. Sharp weighted bounds for private positions

The count distribution gives the exact answer for the matching center. We now allow different activities on its edges. A rotation argument will reduce the optimization over weights to one number per cycle. The difficulty is to justify averaging, since rotation invariance by itself gives no such inequality.

### 6.1. Conditioning on all proposals

Let $s\ge3$ positions be proposed independently with common probability $z>0$. The retained set $I$ is a subset of the proposals. Write $\mathcal P$ for the event that all proposals occur. Assume that for every subset $A$,
$$
\Pr(A\subseteq I)=z^{|A|}\Pr(A\subseteq I\mid\mathcal P). \tag{14}
$$
This is an additional condition on the rejection rule. Independence of the proposals alone does not imply it. Put $r=\max_i\Pr(i\notin I\mid\mathcal P)$, and use $J_j(w)$ for the weighted coefficient of $I$.

**Lemma 6.1** (averaging on a single cycle). Suppose (14) holds, $sr<1$, and the retained law is invariant under cyclic shifts. For $0\le j\le s$,
$$
J_j(w)\le\mathbb E\binom{|I|}{j}(W/s)^j.
$$
For $j\ge2$ the coefficient polynomial is Lorentzian even without the symmetry assumption. These conclusions apply to the private rescue positions in a cycle of any length $s\ge3$ with an odd bank parameter $d\ge4s-1$ and rescue parameter one.

*Proof.* Write $H(A)=\Pr(A\subseteq I\mid\mathcal P)$. The union bound gives $H(A)\ge1-|A|r$ and $H(A)-r\le H(A\cup\{i\})\le H(A)$. For $j\ge2$ the multiaffine polynomial $J_j$ has positive coefficients on all squarefree monomials of degree $j$. Differentiate in $a=j-2$ distinct positions $A$. In the remaining $s-a$ variables the Hessian divided by $z^j$ has zero diagonal and off-diagonal entries $H(A\cup\{i,l\})$ in $[H(A)-2r,H(A)]$.

On the zero-sum subspace the constant off-diagonal matrix with value $H(A)-r$ has quadratic form $-(H(A)-r)\|v\|^2$. The remainder contributes at most $(s-a-1)r\|v\|^2$ by $2|v_iv_l|\le v_i^2+v_l^2$. The sum is nonpositive since $(s-a)r\le1-ar\le H(A)$. Thus every such Hessian has at most one positive eigenvalue. Repeated differentiation in a single variable gives zero.

The squarefree support consists of all bases of the uniform matroid, hence satisfies the exchange condition for an M-convex support. The characterization following Theorem 2.25 of [7] gives the Lorentzian property. Theorem 2.30 of [7] then gives log-concavity. Apply log-concavity to the cyclic shifts of a positive weight vector. They have equal values and average to the constant vector $W/s$. Continuity gives the boundary cases. Degrees zero and one follow from normalization and symmetry.

For the rescue law, replace 191 by $d$ in Section 5.1. The bank has $d+1$ vertices, including $d+1-4s$ outside the blocks. The column swaps and pair exposure in (10) still apply with $D_l=\prod_{i<l}(d-2i)$, since at most $2s$ pairs are exposed. Adding all proposals outside $A$ multiplies each rejection intersection for $R\subseteq A$ by $z^{s-|A|}$. Inclusion and exclusion over $R$ gives (14). The single-position calculation yields
$$
r=\frac{u/d+b_0/(d(d-2))}{z},\qquad
sr\le\frac{s}{d}\left(1+\frac1{d-2}\right)\le\frac3{11}\frac{10}{9}<1.
$$
Here $u=z-1/8$, $b_0=\alpha/16<z=(1+\alpha)/6$, and $d\ge4s-1\ge11$. The law is cyclically invariant. ∎

The comparison between cycles below uses additional inequalities verified for length 48 and bank order 192. We return to these parameters for the rest of the paper.

### 6.2. Averaging between cycles

Use $A_j,F,M_i$ from Section 5 and set $A_{N+1}=0$. Define
$$
Q_j=\frac{(j+1)A_{j+1}}{\mu A_j}\quad(0\le j\le N),\qquad
q_i=\frac{(i+1)M_{i+1}}{\mu M_i}\quad(0\le i<48),\qquad q_{48}=0.
$$
These ratios refer to the coefficients at equal weights.

**Theorem 6.2** (sharp weighted profile). Take $m\ge1$ independent cycles of 48 blocks with bank parameter $d=191$ and rescue parameter one. Designate one private edge per block and set $N=48m$. For every fixed $w\ge0$ and $0\le j\le N$,
$$
J_j(w)\le A_j(W/N)^j,\qquad
j!J_j(w)\le(\mu W)^j\prod_{i=0}^{j-1}(1-iC/N), \tag{15}
$$
where
$$
C=48-q_1=\frac{93761519147114212373024673}{93761766490885167566443750}
\approx0.999997361997537.
$$
The first bound is attained simultaneously in all degrees by constant weights. The largest common parameter in the second bound is $C$ for every $m$.

*Proof.* Equations (11) and (12) give the finite comparisons
$$
q_i>q_{i+1},\qquad q_i\le48-Ci\qquad(0\le i<48). \tag{16}
$$
They can be checked by multiplying through by the positive denominators.

Let $x_l$ be the mean weight in cycle $l$. Independence and Lemma 6.1 bound $J_j$ by the coefficient of $t^j$ in $\prod_l F(x_lt)$. For $x\ge y\ge0$ and $k\ge1$,
$$
(\partial_x-\partial_y)[t^k]F(xt)F(yt)
=\mu\sum_{a+b=k-1}M_aM_b(q_a-q_b)x^a y^b\le0,
$$
where $0\le a,b\le48$. Pair the terms with $a>b$ and their reverses and use (16). Replacing the two means by their average increases or preserves each coefficient, also after multiplication by the other factors. Repeatedly averaging the extreme means decreases the sum of squared deviations by half the squared range at each step. The range therefore tends to zero. Continuity proves the first inequality, with equality at constant weights.

Give a composition $a_1+\cdots+a_m=j$ with $0\le a_l\le48$ probability $\prod_l M_{a_l}/A_j$. Differentiating the product gives
$$
Q_j=\mathbb E\sum_l q_{a_l}\le N-Cj. \tag{17}
$$
Multiplying the transitions gives the second inequality in (15). At $j=1$ exactly one coordinate is 1, so $Q_1=N-C$. The degree-two inequality at constant positive weights prevents any increase in $C$. ∎

For a specified degree $j$ the upper bound also holds if each successive cycle, conditional on every earlier history of positive mass, satisfies the one-cycle bound at its specified weight vector through degree $\min(j,48)$. Expand the coefficient of the product, integrate the last factor first and repeat. Only nonnegative coefficients of those degrees occur. Conditional marginals alone would control only the first degree. The independent product still realizes equality in this larger class.

The constant in (15) applies to one private position per block at the stated rescue parameter and bank order. It does not replace the universal parameter $g$ of [1]. Nor does (15) assert that the quotient of consecutive coefficients for arbitrary weights is bounded by the corresponding quotient at equal weights.

### 6.3. How much is lost by keeping upper bounds?

**Corollary 6.3** (private moment budgets). Take $n=N=48$ or $96$. Keep the marginal $\mu$ and require either (5) at $c=C$ or the first inequality of (15) for all weights and degrees. Under either set of constraints the maximum guaranteed demands at the budgets of Table 1 are 25 and 50, respectively.

**Table 4.** Simultaneous maxima of failure probability and expected repair cost, rounded to nine significant digits. The last column gives a minimizing order for both upper-bound models.

| $n$ | Demand | $L$ | Common $C$ | Sharp by degree | Order |
|---|---|---|---|---|---|
| $48$ | $25$ | $24$ | $9.20946241\cdot10^{-5}$ | $9.20943789\cdot10^{-5}$ | $18$ |
| $48$ | $26$ | $23$ | $3.16869369\cdot10^{-4}$ | $3.16868816\cdot10^{-4}$ | $16$ |
| $96$ | $50$ | $47$ | $4.43254494\cdot10^{-8}$ | $4.43252392\cdot10^{-8}$ | $34$ |
| $96$ | $51$ | $46$ | $1.46962630\cdot10^{-7}$ | $1.46962065\cdot10^{-7}$ | $32$ |

*Proof.* Theorem 4.2 applies to the common reserve in all four rows. For the sharper model use $B_j=j!A_j$ instead. Unit weights give these upper bounds and the lift in Section 4.1 gives the converse. In each row compute $v=\min_{1\le j\le L}B_j/(L)_j$. The minimizing order in Table 4 satisfies (7). To verify attainment put mass $v$ at $L$ and masses
$$
p_{a+1}=\lambda-a-(L-a)v,\qquad p_a=1-v-p_{a+1}
$$
at $a+1,a$, respectively, with $a=\lfloor n\mu\rfloor$ and $\lambda=n\mu$. In each row, substituting (12) into $A_j$ gives nonnegative masses and
$$
p_a(a)_j+p_{a+1}(a+1)_j+v(L)_j\le j!A_j
\qquad (2\le j\le a+1).
$$
The other orders follow from the mean and the definition of $v$. The rational verification script checks every order. The two rows for each size straddle the budget under both models. Monotonicity proves the assertion. ∎

The extremal count laws in this proof use the information in the sharp upper bounds without assuming a bank representation. In contrast, the retained count under rescue has positive mass at every integer. Even the sharp upper bounds in all degrees leave room for a different tail.

## 7. Scope and further questions

The cost formula counts only reversals of prescribed quartets. Recoloring the entire graph without preserving the crossing commitments is a different problem. The private positions are particularly simple because their proposals are independent. A natural next question is whether the comparison of information models changes for shared rows, where even the proposal counts can be dependent. A second question is how to exploit several critical rectangles when the center has vertices of degree greater than $k$. Then the location of the surviving edges can matter as much as their number.

### Formal verification

Lean 4.35.0-rc3 and Mathlib (revision `c55e6e78`) [8, 9] verify the residual criteria, the moment bounds, and the derivation of (10) for every admissible cycle and bank. For Theorem 3.1, Lean verifies the extension criterion for every simple center with arbitrary exterior completion. The switch cost concerns the matching center with $kq\le n$. The companion lists 120 modules and 1,052 declarations for this paper. The only axioms used are `propext`, `Classical.choice`, and `Quot.sound`.

### Data and code availability

The manuscript sources, rational verification script, and formal companion accompany this preprint. The companion identifies the source revisions and gives reproduction instructions. The sampling rule and the underlying block graph are described in [1, 2].

### Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

### Use of artificial intelligence and computational tools

Lean 4 and Mathlib were used for formal verification. Certo Math 0.41.0 [10] checked finite inequalities and optimization certificates. Python was used for exact arithmetic and the preparation of the tables. ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, preparing the certificates, formalizing the results in Lean, and preparing the manuscript. Claude (Anthropic) and Gemini (Google) were used to audit the manuscript and the results. The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.

## References

[1] J. P. Traverso Gianini. Poisson reserves for marked matchings in networks of $K_{3,2}$ blocks. Preprint 1.0, Zenodo (2026). https://doi.org/10.5281/zenodo.25700866

[2] J. P. Traverso Gianini. Weighted edge recoloring and 1-factorization across a cut. Zenodo (2026). https://doi.org/10.5281/zenodo.24521352

[3] J. Vandenbussche and D. B. West. Extensions to 2-factors in bipartite graphs. *Electronic Journal of Combinatorics* **20**(3) (2013), P11. https://doi.org/10.37236/3594

[4] L. Karapetyan and V. Mkrtchyan. On maximum $k$-edge-colorable subgraphs of bipartite graphs. *Discrete Applied Mathematics* **257** (2019), 226–232. https://doi.org/10.1016/j.dam.2018.10.013

[5] C. J. Casselgren, K. Markström, and L. A. Pham. Edge precoloring extension of hypercubes. *Journal of Graph Theory* **95** (2020), 410–444. https://doi.org/10.1002/jgt.22561

[6] A. Prékopa. Sharp bounds on probabilities using linear programming. *Operations Research* **38** (1990), 227–239. https://doi.org/10.1287/opre.38.2.227

[7] P. Brändén and J. Huh. Lorentzian polynomials. *Annals of Mathematics* **192** (2020), 821–891. https://doi.org/10.4007/annals.2020.192.3.4

[8] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. *Automated Deduction – CADE 28*, Lecture Notes in Computer Science **12699** (2021), 625–635. https://doi.org/10.1007/978-3-030-79876-5_37

[9] The mathlib Community. The Lean mathematical library. *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs* (2020), 367–381. https://doi.org/10.1145/3372885.3373824

[10] J. P. Traverso Gianini. *Certo Math*, version 0.41.0. https://pypi.org/project/certo-math/0.41.0/

[11] J. P. Schmidt, A. Siegel, and A. Srinivasan. Chernoff–Hoeffding bounds for applications with limited independence. *SIAM Journal on Discrete Mathematics* **8** (1995), 223–250. https://doi.org/10.1137/S089548019223872X

[12] E. Boros and A. Prékopa. Closed form two-sided bounds for probabilities that at least $r$ and exactly $r$ out of $n$ events occur. *Mathematics of Operations Research* **14** (1989), 317–342. https://doi.org/10.1287/moor.14.2.317

[13] L. Gao and A. Prékopa. Lower and upper bounds for the probability that at least $r$ and exactly $r$ out of $n$ events occur. *Mathematical Inequalities & Applications* **5** (2002), 315–333. https://doi.org/10.7153/mia-05-35

[14] A. Ramachandra and K. Natarajan. Tight probability bounds with pairwise independence. *SIAM Journal on Discrete Mathematics* **37** (2023), 516–555. https://doi.org/10.1137/21M1408294
