# Poisson reserves for marked matchings in networks of $K_{3,2}$ blocks

**Juan Pablo Traverso Gianini** · Independent researcher, Santiago, Chile · jtraverso@gmail.com · ORCID 0009-0003-6068-4096

**Preprint 1.0 · December 27, 2026** · [DOI 10.5281/zenodo.25700866](https://doi.org/10.5281/zenodo.25700866)

### Abstract

A random matching has a prescribed set of marks and a set of rejected edges. How much can we save in each factorial moment if we keep the marks and honor the rejections? We study two continuation rules, redirection and rescue, for a prescribed joint law of the marks and a uniform perfect matching called the bank. The network consists of $s$ copies of $K_{3,2}$ with private columns and each row in one or two blocks. For every bank of even order at least six containing the network, we prove that both rules improve the Poisson bound in degree $j\le 2s$ by the factor $\prod_{a=0}^{j-1}(1-0.091755a/s)$. The bound uses the exact output marginals for all nonnegative activities and all times in $[0,1]$. A contraction argument gives the lower bound. An eight-block example with positively correlated edges limits the common constant to $58/553$. We determine the exact reserve for two blocks on eight bank vertices. We also give a sharp uniform bound under a positivity condition for two shared banks and combine two coefficients to bound a weighted overload probability by $10^{-4}$ in a $48$-block example.

**2020 Mathematics Subject Classification.** Primary 60C05, 05C70. Secondary 60E15, 68V20.

**Keywords.** Random matchings, Poisson comparison, factorial moments, negative dependence, bipartite blocks, certified computation, formal verification.

## 1. Introduction

Two disjoint edges of a random matching can occur together more often than the product of their marginals predicts. Can we still improve on the Poisson bound after summing over all pairs, uniformly over the weights on the edges? We ask the same question in every degree.

Let $M$ be a random matching of a finite graph and write $p_e=\mathbb P(e\in M)$. For activities $w_e\ge0$, the inclusion polynomial

$$
\mathbb E\prod_{e\in M}(1+zw_e)=\sum_{j\ge0}J_j(w)z^j
$$

has coefficients $J_j(w)=\sum_{|S|=j}\mathbb P(S\subseteq M)\prod_{e\in S}w_e$. Write $\Lambda=\sum_ep_ew_e$. Independent Poisson counts of means $p_e$ give the generating function $\exp(z\Lambda)$, whose coefficient of degree $j$ is $\Lambda^j/j!$. We ask for the *coefficientwise Poisson comparison* $j!J_j(w)\le\Lambda^j$ for every $j$ and every $w\ge0$.

One reason to ask for all activities is that we may take $w'_e=e^{tw_e}-1$ for $t\ge0$. Then $\mathbb E\,e^{t\sum_{e\in M}w_e}=\sum_jJ_j(w')$. Summing the comparison bounds this exponential moment by the one for independent Poisson counts with the same means. This gives the product-moment form of the Chernoff bound [17]. For uniform perfect matchings, [22] studies the product comparison at scale one.

We measure the saving in each degree by a single number $\gamma$, the *reserve*. For $\gamma\ge0$ put

$$
C_j(\gamma)=\prod_{a=0}^{j-1}(1-a\gamma),\qquad C_0(\gamma)=C_1(\gamma)=1.\tag{1}
$$

A law has reserve $\gamma$ up to rank $n$ if $j!J_j(w)\le\Lambda^jC_j(\gamma)$ for $0\le j\le n$ and every $w\ge0$, and $J_j\equiv0$ for $j>n$. For example, $C_j(1/N)$ is the factorial moment profile of a binomial law with $N$ trials. Degrees zero and one always give equality. In degree two the bound reads $2J_2(w)\le(1-\gamma)\Lambda^2$. Thus we can ask for a positive reserve even when some individual pairs of edges are positively correlated.

Consider a network of $s$ copies of $K_{3,2}$. Each block has three rows and two private columns. A row requests one or two blocks. The input consists of a uniform perfect matching $T$, called the *bank*, and a marked matching $P$ with the joint law of Appendix B. A row left idle in its chosen block may move to its other block. This is *redirection*, which also activates idle private rows. At the end of redirection, a row whose first choice the bank rejected may still have a second choice. We call this step *rescue*. Both paths are increasing, contain $P$, and avoid $T\setminus P$. We write $R_h$ and $Q_\lambda$ for the two matchings at times $h$ and $\lambda$.

> **Main Theorem** (Theorems 3.1 and 3.2). For every admissible network of $s\ge1$ blocks, every bank on $d+1$ vertices containing all physical vertices, with $d$ odd and $d\ge5$, every $h,\lambda\in[0,1]$, and every degree $j\le2s$, both $R_h$ and $Q_\lambda$ have reserve

$$
\frac{\bar g}{s},\qquad \bar g=\frac{18351}{200000}=0.091755,
$$

measured with their exact marginals. The optimal common constant $g^\ast$ satisfies $\bar g\le g^\ast\le58/553$. <!-- end -->

The comparison without the atlas gives $1/(91s)$ (Section 8). Theorem 3.1 improves this reserve by a factor of more than eight and reaches about $87.5\%$ of the upper bound (Table 1).

**Table 1.** Common reserve constants in the normalization $g/s$. The last row gives an upper bound, with its decimal rounded up.

| Bound | $g$ | Decimal | % of $58/553$ | Source |
|---|---|---|---|---|
| Uniform comparison without the atlas | $1/91$ | $0.010989$ | 10.5 | Section 8 |
| Present reserve | $18351/200000$ | $0.091755$ | 87.5 | Theorem 3.1 |
| Degree-two witness (upper bound) | $58/553$ | $0.104883$ | 100 | Theorem 3.2 |

The upper bound comes from degree two. For the unrepaired redirection law $V_h$, the degree-two reserve $58/(553s)$ holds on every network (Proposition 3.3), with equality for $V_1$ on a sixteen-edge support in a tree of eight blocks. On that network the marked law $R_1$ approaches $V_1$ as the bank grows, which gives $g^\ast\le58/553$. Whether higher degrees force a smaller constant is open.

For the lower bound we first move the activity onto a matching. We then compare both laws with a simpler array of inclusion probabilities. For $s\ge48$ we bound its successive conditional moments by a product. Each factor comes from a quadratic inequality on the edges that remain after we fix part of the matching. A finite collection of rational certificates, the *atlas*, covers the possible support densities and ranks.

For $s<48$ we compare the product with the required bound directly. We call this comparison the *finite bridge*. It fails on a network of two blocks with an eight-vertex bank, although the desired reserve holds there with room to spare. Exact pair probabilities give the largest common reserve for these parameters (Theorem 4.2).

The distribution of the activity also matters. For star blocks with two shared banks, the uniform reserve $(d-s)/(s(d-1))$ is sharp under a positivity condition. Splitting the activity between types can give a strictly larger reserve. In the original model, consider a fixed set of $48$ edges on a cycle of $48$ blocks. Theorem 3.1 puts the probability of at least $26$ hits below $2\cdot10^{-4}$. Both the Poisson bound and the bound with reserve $1/(91s)$ exceed that budget.

Section 8 describes the Lean proofs and the rational computations. Appendix A identifies the corresponding declarations.

### 1.1. Relation to earlier work

For a uniform perfect matching, [22] characterizes the marked sets that admit the full Poisson product comparison at scale one. It also realizes prescribed smaller marginals by independent thinning and determines the largest expected size of a partial matching under the comparison when all perfect matchings have the same expected number of hits. We use only the inclusion masses of a uniform perfect matching from [22]. Here we must continue a prescribed sample, respect its rejections, and use the exact output marginals. We require a saving in each degree $j\ge2$ through the stated rank. In our coefficientwise comparison the scale-one bound corresponds to $\gamma=0$.

Why do the usual negative dependence arguments fail here? If $\mathbb P(S\subseteq M)\le\prod_{e\in S}p_e$ for every $S$, the negative correlation of dependent rounding [6, 17], then $J_j(w)$ is at most the $j$th elementary symmetric function of the numbers $p_ew_e$, and Maclaurin's inequality gives the reserve $1/|E|$. If $z\mapsto\mathbb E\prod_{e\in M}(1+zw_e)$ is real-rooted for every $w\ge0$, as for strongly Rayleigh laws [1], its coefficients are elementary symmetric functions of nonnegative numbers [19], and Newton's inequalities give the reserve $1/n$, where $n$ is the largest size of $M$. The same holds when the homogenized generating polynomial is Lorentzian, since its coefficients are then ultra-log-concave [2, 10]. For the size of a hard-core random matching, real-rootedness is the Heilmann–Lieb theorem [8].

The witness in Section 5 rules out all three explanations. On its sixteen selected edges, $2J_2^{V_1}(w)=\Lambda^2(1-29/2212)$, whereas each of the three properties would force $2J_2\le\Lambda^2(1-1/16)$. By the limit in the proof of Theorem 3.2, the same holds for $R_1$ when $d$ is large. In particular, some pairs of edges are positively correlated. The reserve we obtain is smaller than the reserve $1/(2s)$ for a strongly Rayleigh law of rank $2s$.

Dependent rounding constructs matchings and assignments with prescribed marginals and negative correlation [6, 4]. Its strong form gives a constant-factor deficit $\mathbb E[X_eX_f]\le c\,x_ex_f$, $c<1$, for pairs of edges at a common vertex [7], a degree-two statement, whereas a reserve controls every degree. Online and two-stage rounding keep earlier irrevocable decisions [14, 20], and contention resolution schemes control the conditional survival of each element [5, 16]. Strongly Rayleigh measures and their closure properties give negative dependence and concentration for a broad class of laws [1, 18], and hard-core distributions realize marginals inside the matching polytope with approximate independence at distance [9]. None of these results starts from a prescribed sample that must be kept, fixes the output marginals exactly, and asks for a quantitative loss in every factorial moment relative to those marginals.

The compression of Section 4.2 is the argument of Motzkin and Straus for quadratic forms on the simplex [12], and the tail bounds of Section 7 follow the binomial-moment method of Schmidt, Siegel, and Srinivasan [21] and the product-moment form of the Chernoff bound of Panconesi and Srinivasan [17]. The comparison proof does not use Lorentzian polynomials or require an external theorem.

### 1.2. Organization

Section 2 defines the two laws. Section 3 states the universal bounds. Sections 4 and 5 prove the lower and upper bounds, respectively. Section 6 treats two shared banks. Section 7 applies the bounds to a fixed edge set, successive stages, and weighted loads. Appendix B constructs the input and computes the conditional bank probabilities.

## 2. Block networks and the two marked laws

### 2.1. Networks and banks

A *block network* has $s\ge1$ blocks. Block $i$ has a set $D_i$ of three distinct rows and a set $C_i$ of two private columns. Rows and columns are disjoint, and each row belongs to $D_i$ for one or two blocks $i$, its *requests*. We call a row *shared* if it has two requests and *private* if it has one. The physical edges are

$$
E=\bigcup_{i=1}^s D_i\times C_i,\qquad |E|=6s.
$$

The graph of blocks joined by shared rows may have cycles or several components. Two blocks may share two or three rows. Figure 1 shows one block.

> **Figure 1.** A block $K_{3,2}$ with rows $D_i=\{v_1,v_2,v_3\}$ and private columns $C_i=\{c_1,c_2\}$. Thick edges show one of the six injections $C_i\to D_i$. Here the omitted row is $v_2$. The shared row $v_3$ also requests a second block, shown only in part by dashed lines.

*(TikZ source: `01_manuscript/figures/fig1.tex`.)*

Let $r$ be the matching number of $(\bigcup_iD_i\cup\bigcup_iC_i,E)$, the *physical rank*. Every matching uses at most two columns per block, so $r\le2s$.

The *bank* lives on a vertex set $V$ of $d+1$ vertices containing all physical vertices, with $d$ odd and $d\ge5$, and is a uniform perfect matching $T$ of $V$. (If the bank has an odd number $d$ of genuine vertices, $V$ adds one auxiliary vertex, and the restriction of $T$ to the genuine vertices is a uniform maximum matching. The auxiliary vertex is a device of the proof and does not change the bank.)

A network has at least $3s/2$ rows and exactly $2s$ columns, so

$$
7s\le2d+2,\qquad j+2s\le d+1\quad(j\le r),\qquad\text{and}\quad s\ge48\Rightarrow d\ge167.\tag{2}
$$

In the second inequality, a matching of size $j$ uses $j$ distinct rows in addition to the $2s$ private columns.

### 2.2. The prescribed input

Appendix B constructs the joint law of the input $(T,P)$. The bank $T$ is uniform, and the marked matching $P\subseteq E$ has inclusion probabilities

$$
\mathbb P(S\subseteq P)=\frac{4^{-|S|}}{\prod_i(2)_{|S\cap E_i|}}\tag{3}
$$

for every matching $S\subseteq E$, where $E_i=D_i\times C_i$ and $(2)_k$ is the falling factorial, $(2)_0=1$ and $(2)_1=(2)_2=2$. A block contributing one edge has factor $1/8$, a block contributing two edges has factor $1/32$, and incompatible sets have probability zero. Every continuation must avoid the edges of $T\setminus P$, which we call the *rejections*.

To generate the marks alone, we can use independent local choices. In each block $i$ choose a uniform injection $U_i$ of $C_i$ into $D_i$ from the six possibilities and open a gate $G_i$ with probability $3/4$. Each row $v$ chooses a category by a fair coin toss. A shared row chooses between its two blocks, while a private row chooses between its block and the null symbol. Keep an edge $vc$ of $U_i$ if the category of $v$ is $i$ and $G_i=1$. Call the resulting matching $N_0$.

The injection $U_i$ contains a specified edge with probability $1/3$ and two compatible edges with probability $1/6$. Each required row category contributes a factor $1/2$, and the gate contributes $3/4$ once per occupied block. We recover the factors $1/8$ and $1/32$ in (3), so $\mathrm{Law}(N_0)=\mathrm{Law}(P)$.

Once we observe $P$, we draw $(U,\text{categories},G)$ from their conditional law given $N_0=P$, without consulting $T$. Averaging over $P$ restores the joint law of these auxiliary variables. For a physical edge $e$ of block $i$ with both endpoints free in $P$, the conditional bank probability is

$$
\mathbb P(e\in T\mid P)=\frac1d\Bigl(1+\frac{\mathbf 1_{\{|P\cap E_i|=1\}}}{d-2}\Bigr).\tag{4}
$$

Appendix B proves (4) and the conditional bank bound (B.3). The latter is the only property of the joint law needed for the comparison (7).

### 2.3. Redirection

Open all gates, so that the starting matching is $W=\{vc\in U_i: \text{the category of }v\text{ is }i\}$. Each row carries one uniform threshold, shared by all times. For $0\le h\le1$ define $V_h$ from $W$ as follows. If a shared row $v$ has category $i$, the injection $U_i$ does not use $v$, and the injection of the other block $i'$ requested by $v$ does use $v$, then $v$ is redirected to $i'$ when its threshold is at most $h$. If a private row has the null category and the injection of its block uses it, it is activated when its threshold is at most $h/3$.

Redirection only occurs at idle rows and each column has a single row in its injection, so $V_h$ is a matching, and $W=V_0\subseteq V_h\subseteq V_{h'}$ for $h\le h'$. Each physical edge has

$$
\mathbb P(e\in V_h)=\frac{3+h}{18}.\tag{5}
$$

For a matching $S\subseteq E$ let $k_i=|S\cap E_i|$, let $l_i$ be the number of rows of $D_i$ used by edges of $S$ in the other block they request, and let $n_0(S)$ be the number of private rows used by $S$. Conditioning on the injections and using the independence of categories gives the exact inclusion formula

$$
\mathbb P(S\subseteq V_h)=2^{-|S|}\Bigl(1+\frac h3\Bigr)^{n_0(S)}\prod_i\frac{1+h l_i/(3-k_i)}{(3)_{k_i}}.\tag{6}
$$

The *redirection law* repairs $V_h$ with the original marks. We put

$$
R_h=V_h\setminus(T\setminus P),\qquad 0\le h\le1.
$$

Thus $R_h\cap T=P\cap T$, and $R_h$ is monotone in $h$. Write

$$
L_d=1-\frac1d-\frac3{8d(d-2)}.
$$

**Proposition 2.1** (exact marginal of redirection).
For every physical edge $e$,

$$
p_R(h,d):=\mathbb P(e\in R_h)=\frac16-\frac1{24d}+\frac h{18}L_d .
$$
<!-- end -->

The proof combines (4) with the probability $3/8$ that the receiving block holds exactly one edge of $P$, given a redirection proposal, and with the conditional independence of the auxiliary variables and $T$ given $P$.

### 2.4. Rescue

The rescue family continues from $R_1$. Suppose a shared row has two options in the injections and the bank rejects its chosen option. The row adds the other option when its uniform variable is at most $\lambda$. The second option cannot belong to $T$ because the bank already matches that row to the rejected option. A private row with the null category uses the threshold

$$
r_\lambda=\frac13+\frac{\lambda}{6dL_d},\qquad 0\le\lambda\le1,
$$

and its new private edge is accepted only if it does not belong to $T\setminus P$. The uniform variables are kept along the whole path. The private uniform is the one that decides activation at threshold $1/3$ in $R_1$. Call the output $Q_\lambda$ (the *rescue law*). Then

$$
P\subseteq R_1=Q_0\subseteq Q_u\subseteq Q_v,\qquad Q_\lambda\cap T=P\cap T\qquad(0\le u\le v\le1).
$$

**Proposition 2.2** (exact marginal of rescue).
For every physical edge $e$,

$$
p_Q(\lambda,d):=\mathbb P(e\in Q_\lambda)=\frac29-\frac{7-2\lambda}{72d}-\frac1{48d(d-2)}=p_R(1,d)+\frac{\lambda}{36d}.
$$
<!-- end -->

At $\lambda=1$ the marginal is $2/9-5/(72d)-1/(48d(d-2))$. When some row is shared, this is the largest uniform marginal of any continuation that keeps the sample and the rejections within the fixed injections. The formal development proves this ceiling together with the reserve $1/(91s)$ (Appendix A).

### 2.5. Factorial moments and reserves

For a law $X$ on matchings of $E$ and $w\in\mathbb R_{\ge0}^E$ put

$$
J^X_j(w)=[z^j] \mathbb E\prod_{e\in X}(1+zw_e),\qquad \Lambda_X(w)=\sum_{e\in E}\mathbb P(e\in X) w_e .
$$

For both laws the marginals are uniform, so $\Lambda_X(w)=p_X\sum_ew_e$ with $p_X$ the marginal of Proposition 2.1 or 2.2 at the actual time. Always $J_0^X=1$, $J_1^X=\Lambda_X$, and $J_j^X\equiv0$ for $j>r$.

**Definition 2.3**.
Let $\gamma\ge0$ and $n\in\mathbb N$. A law $X$ has *reserve $\gamma$ up to rank $n$* if

$$
j! J^X_j(w)\le\Lambda_X(w)^j C_j(\gamma)\qquad(w\ge0, 0\le j\le n),
$$

and $J^X_j\equiv0$ for $j>n$. A constant $g$ is a *common reserve constant* if, for every admissible network with $s$ blocks, every odd $d\ge5$, and every $h,\lambda\in[0,1]$, both $R_h$ and $Q_\lambda$ have reserve $g/s$ up to rank $2s$. Let $g^\ast$ be the supremum of the common reserve constants. <!-- end -->

If $\gamma\le1/(2n)$, every factor of $C_j(\gamma)$ with $j\le n$ is positive and $C_j$ decreases in $\gamma$. A reserve $\gamma$ then implies every smaller reserve. In particular the set of common reserve constants is an interval containing $0$.

## 3. Main results

**Theorem 3.1** (universal reserve).
Let $\bar g=18351/200000$. Consider a block network with $s\ge1$ blocks, a bank on $d+1$ vertices containing all physical vertices, with $d$ odd and $d\ge5$, and the prescribed input $(T,P)$. For every $h\in[0,1]$ and every $\lambda\in[0,1]$, the laws $R_h$ and $Q_\lambda$ have reserve $\bar g/s$ up to rank $2s$:

$$
j! J^{X}_j(w)\le\bigl(p_X\textstyle\sum_ew_e\bigr)^j\displaystyle\prod_{a=0}^{j-1}\Bigl(1-\frac{a\bar g}{s}\Bigr)\qquad(X\in\{R_h,Q_\lambda\}, w\ge0, 0\le j\le2s),
$$

where $p_X$ is the exact marginal of $X$, and $J^X_j\equiv0$ for $j>2s$. Degrees $0$ and $1$ hold with equality. <!-- end -->

**Theorem 3.2** (optimal common constant).
The optimal common reserve constant satisfies

$$
\frac{18351}{200000}\le g^\ast\le\frac{58}{553}.
$$
<!-- end -->

The lower bound is Theorem 3.1. The upper bound uses only the redirection law, at $h=1$, on one fixed network of eight blocks. Its degree-two input is the following exact statement for the unrepaired law.

**Proposition 3.3** (degree-two reserve of $V_h$).
For every block network with $s\ge1$ blocks, every $h\in[0,1]$ and every $w\ge0$,

$$
2J_2^{V_h}(w)\le\Bigl(1-\frac{58}{553 s}\Bigr)\Bigl(\frac{3+h}{18}\sum_ew_e\Bigr)^2 .
$$

Equality holds for the network and load of Section 5 at $h=1$. Hence $\gamma_2(V)=58/(553s)$ is the largest degree-two reserve of $V_h$ that holds uniformly over networks and times. <!-- end -->

**Remark 3.4** (scope).
Theorems 3.1 and 3.2 concern the two prescribed laws, measured with their exact marginals, on the stated class of networks and under the canonical injections. Other laws of $P$, continuations that change the injections, and matchings of general graphs lie outside their scope. The value of $g^\ast$ is open (Section 9). <!-- end -->

## 4. Proof of the universal reserve

We start by reducing the activity to a matching. The cost of passing from the marked laws to an auxiliary array depends on the bank size and the degree. To offset that cost, we need a saving in the auxiliary moment. Lemma 4.1 gives it as a product. For $s\ge48$ we estimate the logarithm of the product, and for $s<48$ we use the factors directly.

### 4.1. Exact marginals and boundary degrees

We may draw the auxiliary variables in advance as in Section 2.2. Alternatively, given an observed $P$, we may draw them from their posterior given $N_0=P$. For both families and at every time, the two constructions have the same inclusion probabilities. Propositions 2.1 and 2.2 follow, and with them the equalities in degrees $0$ and $1$ and the vanishing of the coefficients above the physical rank. If $\Lambda_X(w)=0$, all positive degrees vanish.

### 4.2. Reduction to compatible supports and comparison with an auxiliary array

Fix $j\ge2$. Suppose two active edges share an endpoint. No inclusion monomial contains both edges. If we fix the sum of their activities, $J_j$ is affine in the first activity. We may therefore move the entire sum to one of the two edges without decreasing $J_j$. The marginals are uniform, so this move preserves $\Lambda_X$. Repeating the move leaves a matching. We call such a support *compatible*. The choice of support may depend on $j$.

The marked laws are then compared with the unrepaired redirection law at an auxiliary time. For $j\ge2$ put

$$
a=\Bigl(d+\frac{2(j-1)}{d-3}\Bigr)^{-1},\quad q=1-a,\quad g_1=\frac{3+q}4,\quad c=\frac q{dL_d},\quad m_V(u)=\frac{3+u}{18}.
$$

For the rescue law set $\alpha_\lambda=g_1+\lambda c/4$, $u_\lambda=(q-\lambda c/4)/\alpha_\lambda$ and $H_\lambda^2=1+3(a^2+\lambda^2c^2)/(16\alpha_\lambda^2)$. The comparison of inclusion probabilities gives

$$
J_j^{Q_\lambda}(w)\le K_j^\ast(\lambda) (H_\lambda\alpha_\lambda)^j J_j^{V_{u_\lambda}}(w),\tag{7}
$$

where, for $j=2n+\epsilon$ with $\epsilon\in\{0,1\}$,

$$
K_j^\ast(\lambda)=\sum_{k=0}^j[t^k]W_j(t)\,\rho_k,\qquad W_j(t)=\bigl[1-\beta+\beta(1-\theta+\theta t)^2\bigr]^n\bigl[1-\beta\theta+\beta\theta t\bigr]^\epsilon,
$$

with $\theta=\lambda/(dq+\lambda)$, $\beta=1/(1+3(1-\theta)^2)$, and $\rho_k=d^k\prod_{u=0}^{k-1}(d-2u)^{-1}$. Here $\prod_{u=0}^{k-1}(d-2u)^{-1}$ is the probability that $k$ fixed disjoint pairs of $V$ belong to the uniform bank.

*Proof of (7).* Fix a matching of size $j$ and injections that realize it. For an edge in block $i$ put $f_i=q+aG_i$. Lemma B.5 bounds a term with $k$ triggers and $b$ ordinary requirements by $d^{-k}q^b\rho_k$. First omit $\rho_k$. After averaging over categories and clocks, each row contributes $1/2$ times one of the following factors, in the order private, shared with the other injection missing the row, and shared with the other injection hitting it in block $i'$.

$$
f_i+qr_\lambda,\qquad f_i+q,\qquad f_i+(\lambda/d)(1-G_{i'}).
$$

Indeed the own category contributes one for a retained edge and $q$ otherwise. The opposite category in the last case requires a trigger. Under the weights of this expansion the gate law is tilted by the product of row factors. Closing a gate can only decrease its own contributions and increases at most two opposite factors, each by a ratio at most $1+\lambda/(dq)=(1-\theta)^{-1}$. The prior odds of closure are $1/3$. Hence even conditionally on the other gates the closure probability is at most $\beta$.

Expose gates in order with fresh uniforms. The conditional bound persists after averaging over unexposed gates, so independent Bernoulli variables of parameter $\beta$ dominate the closure indicators. Given the gates, trigger choices are independent, with probability at most $\theta$ at a closed source and zero otherwise. Using another uniform per row and padding unused slots by singletons gives independent groups $C\cdot\mathrm{Bin}(m,\theta)$ with $C\sim\mathrm{Bernoulli}(\beta)$, $m\le2$, and total size $j$.

Since $\rho_k$ increases with $k$, it suffices to use these groups. To see why pairs give the upper bound, fix the total $r$ from all other groups and consider two singletons. Replacing their independent gates by one common gate leaves each success probability at $\beta\theta$ but raises the probability of two successes from $\beta^2\theta^2$ to $\beta\theta^2$. The change in the conditional mean of $\rho$ is therefore
$$
\beta(1-\beta)\theta^2\bigl(\rho_{r+2}-2\rho_{r+1}+\rho_r\bigr)\ge0,
$$
by discrete convexity. Pairing the singletons until at most one remains gives the generating polynomial $W_j$.

This restores $\rho_k$ at cost at most $K_j^\ast$. In the remaining untilted expectation increase $\lambda/d$ to $\lambda c$ since $q\ge L_d$. Each gate occurs in at most two row factors in total, one per injection edge. Thus the expectation of their product is at most the product of their second-moment norms. Indeed, integrate one gate at a time by Cauchy–Schwarz on its two factors, using a constant one if needed. Repeating this operation integrates the squares of each original factor over all its gates.

The three means are $\alpha_\lambda(1+u_\lambda/3)$, $\alpha_\lambda(1+u_\lambda)$ and $\alpha_\lambda$. Each variance is at most $3(a^2+\lambda^2 c^2)/16$ by independence. Hence each norm is at most $H_\lambda$ times its mean. Removing $\alpha_\lambda$ per row leaves exactly the category factors of $V_{u_\lambda}$. Averaging the injections gives (6), since each block omits one uniformly chosen available row. Multiplying by the activity monomials and summing proves (7). ∎

The bound requires $j\le(d+1)/2$, which holds by (2). At $\lambda=0$ we have $\theta=0$ and $K_j^\ast(0)=1$. After division by $\Lambda_{Q_\lambda}^j$ the price of this transfer is exactly

$$
K_j^\ast(\lambda)\Bigl(\frac{H_\lambda b_\lambda}{p_Q(\lambda,d)}\Bigr)^j,\qquad b_\lambda=\alpha_\lambda m_V(u_\lambda)=\frac29-\frac{7a}{72}+\frac{\lambda c}{36}.
$$

The numerator carries the intensity of the comparator and the denominator the exact marginal of the output. The identity

$$
q p_R(1,d)-L_d b_0=\frac{1/d-a}8+\frac{3+q}{64d(d-2)}>0
$$

shows, by comparing the coefficients $c/36$ and $1/(36d)$ of $\lambda$, that $b_\lambda/p_Q(\lambda,d)$ increases in $\lambda$, and $K_j^\ast$ increases as well. The variable part of $H_\lambda^2$ is maximized at an endpoint, and on $[0,1]$ at $\lambda=1$. For redirection put $g_2=(3+q^2)/4$ and $\eta=q/g_1$. Then

$$
J_j^{R_h}(w)\le g_2^{j/2}J_j^{V_{\eta h}}(w),
$$

with normalized price $(\sqrt{g_2} m_V(\eta h)/p_R(h,d))^j$, increasing in $h$. At $h=1$ it equals the rescue price at $\lambda=0$, since $g_1^2H_0^2=g_2$, $u_0=\eta$, $p_Q(0,d)=p_R(1,d)$ and $K_j^\ast(0)=1$. Both costs are therefore bounded by the rescue cost at time one on the large bank rays.

For $s\ge48$ we use the following degree-dependent bound on the cost of the bank.

$$
K_j^\ast(1)\Bigl(\frac{H_1b_1}{p_Q(1,d)}\Bigr)^j\le(1-A'_d)^{-j},\qquad A'_d=\frac{197}{528d^2}+\frac{(115/72)(j-1)+10/9}{d^3}.\tag{8}
$$

*Proof of (8).* We give the estimates for $d\ge167$, the full range needed here. Write $\Delta$ for the forward difference and $N$ for a variable with generating polynomial $W_j$ at $\lambda=1$. All differences of $\rho$ with indices at most $j$ are nonnegative. For any sequence $f$, the product rule gives $\Delta^n(rf_r)=(r+n)\Delta^n f_r+n\Delta^{n-1}f_r$. Apply it to both sides of $(d-2r)\Delta\rho_r=2r\rho_r$. Moving the term $-2n\Delta^n\rho_r$ to the right gives
$$
(d-2r-2n)\Delta^{n+1}\rho_r=2(r+2n)\Delta^n\rho_r+2n\Delta^{n-1}\rho_r
$$
for $n\ge1$ and $r+n+1\le j$. In particular $\Delta\rho_0=0$. Put $m=j-2$, $B=\beta^2\binom j2+\beta(1-\beta)j/2$. Among the pairs of slots at most $j/2$ share a gate. Summing over distinguished successful pairs and bounding each further success by $\theta$ gives
$$
\mathbb E\binom N{k+2}\le B\theta^2\binom mk\theta^k\quad(0\le k\le m).
$$
Each successful subset is counted at least once. As $\theta\le1/d$, Newton expansion now gives, for $R\sim\mathrm{Bin}(m,1/d)$,
$$
K_j^\ast(1)=\mathbb E\rho_N\le1+B d^{-2}\mathbb E\Delta^2\rho_R .
$$

For $r=2,3$ and $0\le h\le j-r$, the expectation of $\rho_{r+\mathrm{Bin}(h,1/d)}$ is at most $2\rho_r$. After division by $\rho_r$, term $k\ge1$ in the binomial sum is at most
$$
\frac1{k!}\prod_{v=0}^{k-1}\frac{h-v}{d-2r-2v}\le\frac{0.51}{k!}.
$$
Indeed $2h\le d-2r+1$, so the first ratio is at most $0.51$ and the others at most one. Sum using $1+0.51(e-1)<2$. Now $d\Delta^2\rho_r=2\rho_{r+2}+2r\Delta\rho_{r+1}$. In the expectation of the second term distinguish one binomial success and bound $\Delta\rho_{r+1}\le\rho_{r+2}$. This gives
$$
d\mathbb E\Delta^2\rho_R\le4\rho_2+(4m/d)\rho_3\le4\rho_2+2\rho_3<7,
$$
with the second term absent for $m=0$. Since $\beta\le0.29$, we have $7B\le j((j-1)/3+5/6)$.

Finally $H_1\le1+1/(4d^2)$ by $a\le1/d$, $c\le1/(d-2)$ and $\alpha_1\ge1-1/(4d)$. Write $p=p_Q(1,d)\ge1/5$. Direct subtraction gives
$$
b_1-p=\frac7{72}(1/d-a)+\frac{c-1/d}{36}+\frac1{48d(d-2)}.
$$
Here $1/d-a\le13(j-1)/(5d^3)$ and $c-1/d=(1/d-a+3/(8d(d-2)))/(dL_d)\le2/d^3$ by $2j\le d+1$. Thus
$$
\frac{b_1}{p}-1\le\frac{65}{528d^2}+\frac{91(j-1)/72+5/18}{d^3}.
$$
Adding the three logarithmic bounds via $\log y\le y-1$ gives at most $jA'_d$. As $0<A'_d<1$, exponentiation proves (8). ∎

### 4.3. A contraction product with certified prices

Fix a compatible support $S$, that is, a set of active edges no two of which share an endpoint, and an auxiliary time $u\in[0,1]$. The *auxiliary array* is $q_W=\mathbb P(W\subseteq V_u)$ for $W\subseteq S$. Its singleton entries all equal $m_V(u)$, and the normalized entries $q_W/m_V(u)^{|W|}$ factor over blocks into local factors that depend only on the numbers of outgoing and incoming selected rows of each block. An edge of $S$ is outgoing at the block containing its column. If its row is shared, it is incoming at the other block requested by the row.

The proof uses either $q$ itself (the *original array*) or a coefficientwise majorant $q^+\ge q$ with the same empty and singleton entries (the *topological array*). Put $x=u/(3+u)$. When $W$ uses one output and one input of a block, its original factor is $1+x/2$. We call the amount above one the *excess*, here $x/2=u/(2(3+u))$. It reaches $1/8$ at $u=1$. If the full support $S$ has two outputs and one input at that block, the topological array replaces this factor by $1+\mu_m x$, where $m$ counts the shared outputs of the block and $(\mu_0,\mu_1,\mu_2)=(1/2,66/125,131/250)$. All other factors stay the same. Since $q$ and $q^+$ have the same intensity, a bound on the normalized coefficients of $q^+$ also holds for $q$.

Let $q$ be a strictly positive array on the subsets of $S$ with $q_\emptyset=1$. For a set $A\subseteq S$ of $a$ *pinned* edges, the conditional array is $W\mapsto q_{A\cup W}/q_A$ on $W\subseteq S\setminus A$, with singleton entries $p^A_e=q_{A+e}/q_A$. The *normalized $m$th coefficient* at $A$ is

$$
L(A,m)=\max\Bigl\{m!\sum_{|W|=m}\frac{q_{A\cup W}}{q_A}\prod_{e\in W}b_e:\ b\ge0,\ \sum_{e\notin A}p^A_eb_e=1\Bigr\},
$$

and the *normalized deficit matrix* of the remaining edges is

$$
M_A=\mathbf 1\mathbf 1^{\mathsf T}-R^A,\qquad R^A_{ef}=\frac{q_{A+e+f}\,q_A}{q_{A+e}\,q_{A+f}}\ (e\ne f),\qquad R^A_{ee}=0,
$$

indexed by $S\setminus A$ and used in the coordinates $x_e=p^A_eb_e$. For $A=\emptyset$ and the original array this is the deficit matrix of Section 5. A number $K>0$ is a *capacity* at $A$ if $\mathbf x^{\mathsf T}M_A\mathbf x\ge(\sum_ex_e)^2/K$ for all $\mathbf x\ge0$.

The physical rank $r$ bounds the degree of the polynomial on the whole network. The product below uses the size of the particular support $S$. We have $|S|\le r\le2s$, and the coefficients on $S$ vanish above $|S|$.

**Lemma 4.1** (contraction product). Let $S$ be a compatible support, $q$ a strictly positive array on the subsets of $S$ with $q_\emptyset=1$, and $2\le j\le|S|$. Suppose that for every depth $0\le a\le j-2$ there is $K_a\ge1$ that is a capacity at every $A\subseteq S$ with $|A|=a$. Then

$$
L(\emptyset,j)\le\Pi_j=\prod_{a=0}^{j-2}\Bigl(1-\frac1{K_a}\Bigr)^{j-1-a}.
$$

If moreover $\mathbf x^{\mathsf T}M_\emptyset\mathbf x\ge\eta$ for all $\mathbf x\ge0$ with $\sum_ex_e=1$, where $\eta>1/K_0$, then $\Pi_j$ may be multiplied by $\min\{1,(1-\eta)/(1-1/K_0)\}^{j-1}$. <!-- end -->

*Proof.* Write $F_{A,m}(b)$ for the polynomial maximized in the definition of $L(A,m)$. The normalized simplex is compact because all $p_e^A$ are positive. Choose a maximizer $b$ and put $x_e=p_e^A b_e$. For each active edge $e$ (one with $x_e>0$), the direction $b-\mathbf e_e/p_e^A$ is feasible for small steps of either sign, where $\mathbf e_e$ is the coordinate vector. The directional derivative vanishes. Euler's identity and differentiation of the squarefree monomials give
$$
mL(A,m)=\frac{\partial_eF_{A,m}(b)}{p_e^A}
       =mF_{A+e,m-1}(b).
$$
Here the child polynomial uses the restriction of $b$ to the remaining edges. Its intensity is $t_e=\sum_{f\ne e}R^A_{ef}x_f$. Since $\sum_e x_e=1$, the capacity bound gives
$$
\sum_e x_et_e=1-\mathbf x^{\mathsf T}M_A\mathbf x\le1-1/K_a.
$$
Some active edge therefore satisfies $t_e\le1-1/K_a$. If every child maximum is at most $D_{a+1,m-1}$, homogeneity at this edge gives $L(A,m)\le D_{a+1,m-1}(1-1/K_a)^{m-1}$. When $t_e=0$ the child polynomial vanishes for $m\ge2$. Iterating down to $m=1$, where $L=1$, gives $\Pi_j$. The stronger bound at the root replaces $1-1/K_0$ by $1-\eta$ in the first step. Applied to $q^+$, the lemma bounds $j!J_j/\Lambda^j$ for the auxiliary law. ∎

Two blocks form a *complete reciprocal pair* if each has two outputs and one input in $S$ and two distinct shared rows give one edge in each direction between them. Blocks $0$ and $1$ in Figure 2 form such a pair. Each block's unique input determines its partner.

The capacities come from certified prices. A *price* is a rational vector that assigns a budget to each block through its local features. These include the block itself, its pinned outgoing and incoming edges, the flow at its ports, its free outgoing edges, membership in a complete reciprocal pair, the indicator of two shared outputs, and the number of pinned private edges. Summed over the blocks, the budgets give an affine *capacity line*

$$
K_\pi(A)=A_0s+A_1a+A_QY+A_2B-w\Delta-\tau p,\qquad w,\tau\ge0,
$$

where $a=|A|$, $B$, $Y$ and $\Delta$ are the support invariants defined below, and $p$ is the number of pinned private edges.

Two nonnegative piecewise affine potentials with rational knots are attached to the receivers of shared edges. Each shared edge adds a potential at its receiver and subtracts it at its source, so the potentials cancel in the sum over blocks. In each local configuration the block's contribution to $K+\mathbf x^{\mathsf T}M_A\mathbf x-2\|\mathbf x\|_1$ is a quadratic form. Its positive definiteness is checked by exact leading principal minors, and completing the square bounds its minimum at the knots and on the final ray. Summing over blocks gives $K+\mathbf x^{\mathsf T}M_A\mathbf x-2\|\mathbf x\|_1\ge0$ for $\mathbf x\ge0$, and scaling $\mathbf x$ gives $\mathbf x^{\mathsf T}M_A\mathbf x\ge\|\mathbf x\|_1^2/K$.

Dropping $-w\Delta$ and $-\tau p$ gives the simpler capacities $A_0s+A_1a+A_2B$ and $A_0s+A_1a+A_QY+A_2B$. Keeping $-w\Delta$ is the *rank price*, and keeping $-\tau p$ is the *private credit*. The credit, a discount of $\tau\in\{4,6,8,10,12,16\}$ per pinned private edge, is spent only at shallow depths, under a schedule fixed for each record before conditioning, and only at times $u\ge49/50$, where the private reserve holds.

A *window price* applies only on $[0,\bar u]$ with $\bar u\in\{19/20,97/100,49/50\}$. Its local checks use the excess coefficients at $x=\bar u/(3+\bar u)$. Since $1-1/K$ increases with $K$, every capacity line is an admissible value of $K_a$ in Lemma 4.1, and the proof takes for $K_a$ the minimum over a finite family of lines of the same array. We keep the two arrays separate until after the contraction.

A support is described by its densities $(B/s,Y/s,\Delta/s)$, where $B$ counts blocks with two shared outputs, $Y$ counts complete reciprocal pairs, and $\Delta=2s-|S|$ is the rank loss of the support. Each selected shared edge uses two row incidences, which gives $4B\le3s$. Reciprocal pairs are disjoint, so $Y\le s/2$. The incidence counts give $|S|\le\min\{2s,3s-2B,3s-B-2Y\}$. The atlas therefore covers the box $[0,3/4]\times[0,1/2]\times[0,2]$.

The auxiliary time $u$ may depend on the degree, and we split its range at $u=49/50$. On the *cold window* $u\le49/50$, prices valid on time windows (the *window prices*) already give the reserve. The range $49/50\le u\le1$, the *warm window*, is handled by the atlas of Section 4.5. The laws remain the same across the two windows.

### 4.4. The scalar inequality

Write $x=1/s$ and $t=(j-1)/s$, and let $U_j$ be the bound on the normalized auxiliary moment given by Lemma 4.1 with the capacities of Section 4.3. By (8), Theorem 3.1 for $s\ge48$ follows from

$$
x\bigl(\log C_j(\bar g/s)-\log U_j\bigr)\ge x j [-\log(1-A'_d)]\tag{9}
$$

whenever $U_j>0$. A vanishing auxiliary moment closes the comparison directly. With $S_0=48$, $q_0=(7S_0-2)/(2S_0)$, $u_0=197/(528q_0^2)+10/(9S_0q_0^3)$ and $u_1=115/(72q_0^3)$, (2) gives $A'_d\le x^2(u_0+u_1t)$, and the right side of (9) is at most $c_0x^2(t+x)(u_0+u_1t)$ with $c_0=[1-(u_0+2u_1)/S_0^2]^{-1}$.

We compare the sum over depths on the left with its triangular integral by an exact quadrature rule. For a step of height $J_v$ at depth $v$ the discrete sum differs from the integral by at most $x|J_v|(t-v)_+/2$, and the total charge for all jumps is linear in the heights.

Records that transport an earlier profile to the new constant subtract a majorant of the additional cost

$$
\frac{g}{1-gu}-\frac{g_0}{1-g_0u}=\frac{g-g_0}{(1-g_0u)(1-gu)}
$$

from an already certified minorant, either with a constant or with an affine chord. When the rank cutoff increases, the gain $1/K'-1/K=(K-K')/(KK')\ge(K-K')/M^2$ pays the bridge between cutoffs.

### 4.5. The rational atlas for $s\ge48$

Sections 4.5 and 4.6 report the cover checked in Lean. Section 8 gives the counts for the separate rational computation.

A *record* specifies a box of densities and ranks, the capacity lines, their cutoffs, and a profile. Its assertion is (9) throughout that box for $0\le x\le1/48$. A record may use a profile already certified at $g_0$ and subtract the constant or affine majorant of Section 4.4. We fix all cutoffs and private credits before conditioning. They affect only the bound.

The Lean proof covers the warm window $49/50\le u\le1$ with $866$ boxes. There are $520$ ordinary records, including $20$ with private credit, $254$ adaptive records, and $92$ records that use vertex certificates. The last group uses $592$ profiles, of which $72$ contain a total of $1204$ price jumps. The $1698$ leaves of the coverage tree refer to all $866$ records, with some records covering more than one leaf.

To check a box, we first compare the profile with a concave tangent bound at the two ends of each cell in $z=a/s$, where the capacity line is affine. In $x=1/s$ the slack has the form $I+Lx+Dx^2-Vx^3$ with $L,V\ge0$, so it suffices to check nonnegativity at $0$ and $m$ on each interval $[0,m]$. We use Bernstein coefficients in $t$, bisecting intervals as needed. For the densities we either take the worst intercept over the box or combine certificates at its vertices. Lean evaluates these rational tests in the kernel.

*Example* (a record of the warm atlas). Consider the box $B/s\in[9/16,3/4]$, $Y/s\in[0,1/2]$, $\Delta/s\in[0,2]$, with $s\ge48$, $u\in[49/50,1]$, target $\bar g$, and no private credit. Its profile is $\varphi(t)=A+L_0t+\sum_{i=1}^{22}c_i(t-b_i)_+$ with $A=55081611/5000000000$, $L_0=-6795061/50000000$, and $22$ hinges with $c_i>0$ and $b_i\in[1/25,1]$. The depth axis $z\in[0,2]$ is cut into $32$ cells, each with a capacity line $k(z)=\alpha+\beta z$ and a tangent point $r$.

On the first cell, $0\le z\le1/25$, we use a price from Section 4.3 with $A_Q=w=\tau=0$ and
$$
(A_0,A_1,A_2)=\left(\frac{5369823}{400000},\frac{25377291}{2000000},-\frac{3289343}{500000}\right).
$$
Since $A_2<0$, the intercept $A_0+A_2 B/s$ is largest at $B/s=9/16$. Thus the capacity bound on this cell is
$$
k(z)=\frac{K_a}{s}=\frac{77792373}{8000000}+\frac{25377291}{2000000}z.
$$
With $r=9977819/1000000$ and $T(z)=2/r-k(z)/r^2-\bar g/(1-\bar gz)$, the kernel checks $\varphi(0)\le T(0)$ and $\varphi(1/25)\le T(1/25)$, with gaps of about $5\cdot10^{-11}$. Since $T$ is concave and lies below $1/k(z)-\bar g/(1-\bar gz)$, this gives $\varphi(z)\le1/k(z)-\bar g/(1-\bar gz)$ on the cell.

On each of $23$ pieces of the $t$-axis the slack

$$
G(x,t)=I(t)+xt\Bigl(\frac A2-\frac{t}{4000}\Bigr)+x^2\Bigl(\frac{A-\varphi(t)}6-\frac{t}{4000}\Bigr)-c_0x^2(t+x)(u_0+u_1t),
$$

where $I(t)=\int_0^t(t-v)\varphi(v)\,dv$ and the terms in $t/4000$ come from the quadrature error $1/2000$ of Section 4.4, must be nonnegative for $0\le x\le\min(t,1/48)$. On the first piece, $t\in[0,1/25]$, the kernel checks $G(0,t)\ge0$, $G(t,t)\ge0$ on $[0,1/48]$, and $G(1/48,t)\ge0$ on $[1/48,1/25]$. The cubic endpoint principle then covers every $x$. The point $x=0$ is not physical but is kept as the left endpoint. There $G(0,t)=I(t)$, which vanishes to second order at $t=0$ and is accepted with nonnegative Bernstein coefficients.

### 4.6. The finite bridge for $s<48$ and the pair $(2,7)$

For $1\le s<48$ the proof works at the larger constant $g_f=1147/12500=0.09176$. Let $B$ and $Y$ be as above and put $r_{\max}=\min\{2s, 3s-2B, 3s-B-2Y\}$, the largest possible support size. For every admissible $j\le r_{\max}$ and every depth $a$, each price of the chosen family gives a capacity, and the minimum over the family gives $K_a$.

We use three comparators, each with its own family of affine capacity bounds and its own initial bound $\eta$. The first uses five lines $A_0s+A_1a$ for the original array. The second uses joint lines $A_0s+A_1a+A_QY+A_2B-w\Delta$ for the topological array, valid at all times, with $\Delta$ evaluated at $|S|=r_{\max}$. The third uses lines $A_0s+A_1a$ for the topological array certified on the cold windows $u\le19/20$, $97/100$, $49/50$, used only when the auxiliary time lies in the window.

For either array we may take $\eta=1/(Ds)$ with the smallest admissible window parameter $D$. The quadratic bound in Section 5 allows $D=553/58$ when every one-output, one-input factor has excess at most $1/8$. It suffices that $x\le1/4$ for the original array and $x\le125/528$ for the topological array, since $(66/125)(125/528)=1/8$. For these two windows the Lean table uses the conservative value $D=(1001/1000)(553/58)$. For $s=1$ we use the exact value $1/4$. The contraction gives, for each comparator, the product

$$
\min\bigl(1-1/K_0, 1-\eta\bigr)^{j-1}\prod_{a=1}^{j-2}\bigl(1-1/K_a\bigr)^{j-1-a},
$$

which we divide by $C_j(g_f/s)$ and square. We maximize over the admitted states within each comparator and then take the minimum over comparators.

For fixed $(s,j)$ a *ray* covers all odd banks from a given endpoint onward. For $d\ge13$ the bank charges have the form $b/d^2+c/d^3$ with positive coefficients, and the factor decreases beyond the certified endpoint. For smaller banks we use the exact polynomial for the bank factor with gates. On a rescue interval we evaluate the bank and intensity at the right endpoint, the norm at the endpoint giving the larger value, and the auxiliary time at the left endpoint.

The Lean proof treats one block separately and uses $2208$ rays for $2\le s\le47$. Its finite list has $89$ rows with $s\le10$ covering a total of $897$ time intervals, and its table of initial bounds has $18$ rows.

*Why two blocks require a separate argument.* Take $s=2$, $d=7$, and $j=2$. On a support with four edges, the product of the transfer cost and the auxiliary bound must be at most $C_2(g_f/2)=0.95412$. At $\lambda=0.664$ the bound $U=0.933995$ suffices on this support. At $\lambda=0.665$ and at $\lambda=1$ no valid auxiliary bound gives the required product. The obstruction comes from the comparison, so we estimate the marked law directly.

For either law, we average the row bounds over the injections, categories, and gates on each compatible support of size at most four. Write $a_j$ and $q_j=1-a_j$ for the hazard $a$ and survival probability $q$ of Section 4.2 at degree $j$. For rescue we also use $c_j=\min\{1/(d-2j+2),3/d\}$. For $j=2,3,4$ the triples $(q_j,a_j,c_j)$ are $(13/15,2/15,1/5)$, $(7/8,1/8,1/3)$, and $(15/17,2/17,3/7)$. The resulting polynomial inequalities give $g_f/2$ for both laws throughout $[0,1]$. At $\lambda=1$ the four-edge quadratic test for rescue has relative slack about $1.60\%$, measured as one minus the ratio of the two sides of its determinant inequality.

Keeping the exact bank probabilities in degree two gives the optimal reserve $\gamma_\ast$ for $(s,d)=(2,7)$. This value applies only to that pair and does not raise the universal lower bound $\bar g$ for the numerator $g^\ast$ in Theorem 3.2.

**Theorem 4.2** (sharp reserve for two blocks and eight bank vertices).
For $(s,d)=(2,7)$ the largest reserve common to $R_h$ and $Q_\lambda$ on every admissible network, for all $h,\lambda\in[0,1]$ and all nonnegative activities through rank four, is
$$
\gamma_\ast=\frac{22425197419}{365142833064}.
$$
Equality occurs in degree two for $Q_0=R_1$. <!-- end -->

*Proof.* Compress the activity as in Section 4.2. The four columns leave room for at most four rows in the bank. A support of size four uses four distinct rows, so the two blocks share exactly two rows and each has one private row. Both private rows must occur, each in its own block. To fill its second column, each block must therefore use one of the shared rows.

Write $u,e$ for the activities on the private and shared rows selected in the first block and $v,f$ for those in the second. There are four pair probabilities. Write $A$ for a pair in one block and $B,C,D$ for pairs in different blocks with zero, one, and two shared rows, respectively. Then
$$
J_2=A(ue+vf)+Buv+C(uf+ev)+D e f.
$$
Once we fix the injections, row categories, and gates, some edges must avoid the bank while others require a rejection on the same row. Averaging the joint probability of these requirements from (B.4) gives the eight polynomials in Table 2. Write $t=\lambda$ for rescue and $t=h$ for redirection. The corresponding marginals are $349/1680+t/252$ and $9/56+79t/1680$.

Put $K=(1-\gamma_\ast)p^2$ for the appropriate marginal $p$. Express $A,B,C,D,K$ in the degree-two Bernstein basis. A polynomial $a+bt+ct^2$ has coefficients $(a,a+b/2,a+b+c)$ in this basis. For each of the three coefficient positions, use the same letters for the five coefficients in that position. The rational checks are
$$
\begin{gathered}
 B,D\ge0,\qquad (A-C)^2\le BD,\qquad 4K-2B>0,\\
 [4K-2(A+C)]^2\le(4K-2B)(4K-2D).
\end{gathered}
$$
These are the two quadratic tests obtained by grouping the differences $u-v,e-f$ and the sums $u+v,e+f$. They give $2J_2\le K(u+e+v+f)^2$ coefficient by coefficient. The Bernstein basis functions are nonnegative on $[0,1]$.

For supports of size two or three the pair bounds $77p^2/50$ within a block and $127p^2/100$ between blocks suffice. For a three-edge support the probability of including all three edges is at most $27p^3/10$. On a four-edge support the cubic and quartic bounds used in the proof are
$$
\begin{aligned}
J_3&\le p^3\left[\frac{44}{25}uv(e+f)+\frac{127}{50}ef(u+v)\right],\\
J_4&\le\frac{26}{5}p^4uevf.
\end{aligned}
$$
Put $\sigma=u+v$ and $\tau=e+f$. Using $uv\le \sigma^2/4$ and $ef\le \tau^2/4$ gives $6J_3\le (41/50)p^3(\sigma+\tau)^3$, where $41/50\le C_3(\gamma_\ast)$. The product bound for $24J_4$ uses $3(26/5)/32\le C_4(\gamma_\ast)$. This proves the bound through rank four, above which all coefficients vanish.

For an explicit equality case, use both private rows and a different shared row in each block. At $\lambda=0$ take the activities
$$
(u,e,v,f)=(57358,67553,57358,67553).
$$
The constant coefficients in the rescue rows of Table 2 give $2J_2=(1-\gamma_\ast)\Lambda^2$ with $\Lambda>0$. Any larger common reserve fails on this matching. ∎

**Table 2.** Exact pair probabilities $a+bt+ct^2$ on a four-edge support for $(s,d)=(2,7)$. The parameter $t$ is the time of the indicated law.

| Law | Pair | $a$ | $b$ | $c$ |
|---|---|---|---|---|
| Rescue | $A$ | $1961/30240$ | $5003/2047680$ | $1/44793$ |
| | $B$ | $20929/483840$ | $4757/2866752$ | $605/37745568$ |
| | $C$ | $15553/322560$ | $27857/19111680$ | $1/89586$ |
| | $D$ | $17351/322560$ | $1/840$ | $1/80640$ |
| Redirection | $A$ | $131/3360$ | $113/5040$ | $13/3780$ |
| | $B$ | $521/20160$ | $131/8640$ | $121/53760$ |
| | $C$ | $521/20160$ | $383/20160$ | $121/35840$ |
| | $D$ | $521/20160$ | $41/1792$ | $109/21504$ |

### 4.7. Union of the two ranges

*Proof of Theorem 3.1.* For $s<48$ the finite bridge and the direct calculation at $(2,7)$ give reserve $g_f/s$. Since $a\le j-1<2s$, every factor of $C_j(g_f/s)$ is positive and at most the corresponding factor of $C_j(\bar g/s)$. For $s\ge48$ the window prices cover $u\le49/50$ and the atlas covers $49/50\le u\le1$. Section 4.1 handles the boundary degrees and zero intensity. This proves Theorem 3.1. ∎

## 5. The degree-two witness and the upper bound

The witness network has eight blocks, numbered $0,\dots,7$. Its shared rows, written $(a,b)$ when the row requests blocks $a$ and $b$ and the selected edge lies in block $a$, are

$$
(0,1), (0,2), (1,0), (1,3), (2,4), (2,5), (3,6), (3,7).
$$

Blocks $0$ and $1$ share two rows, and otherwise the blocks form a tree. Each leaf block $4,5,6,7$ has two further private selected rows. Every block then has two selected outgoing rows and one incoming row, and the sixteen selected edges form a matching (Figure 2).

> **Figure 2.** The witness of Theorem 3.2. An arrow $a\to b$ is a shared row that requests blocks $a$ and $b$ and has its selected edge in block $a$. Labels give the load $w$ on that edge. Leaf blocks carry two private selected edges of load $97/29$. The loads sum to $2212/29$. Schematic.

*(TikZ source: `01_manuscript/figures/fig2.tex`.)*

Let $M_V$ be the $16\times16$ *deficit matrix* of $V_1$ on the selected edges. Its entries are $(M_V)_{ee}=1$ and $(M_V)_{ef}=1-\mathbb P(e,f\in V_1)/(p_ep_f)$ for $e\ne f$, where $p_e=p_f=2/9$ is the marginal (5) at $h=1$. The entries follow from (6).

The load $w$ of Figure 2 takes the values $208/29$ twice (the two reverse edges between blocks $0$ and $1$), $198/29$ twice (the edges into the branching blocks $2$ and $3$), $156/29$ four times (the edges into the leaves) and $97/29$ on the eight private edges. It satisfies $M_Vw=\mathbf 1$ and

$$
\sum_ew_e=\frac{2212}{29}=8\cdot\frac{553}{58}.
$$

Take the activities proportional to $w$. The uniform edge marginals give $\Lambda^2-2J_2^{V_1}=\Lambda^2\,w^{\mathsf T}M_Vw/(\sum_ew_e)^2=\Lambda^2/\sum_ew_e$. Consequently $2J_2^{V_1}(w)=\Lambda^2(1-29/2212)$, a degree-two deficit of exactly $29/2212=(58/553)/8$. This is the equality case of Proposition 3.3. The inequality of that proposition on all networks reduces, after compression to compatible supports, to local quadratic forms, and is certified by $45$ local completions of squares.

*Proof of Theorem 3.2.* The lower bound is Theorem 3.1. For the upper bound, fix the witness network and enlarge the bank by isolated auxiliary vertices, through odd $d\to\infty$. The exact avoidance factors of the bank in $R_1$ tend to $1$, so the marginal, the intensity and the normalized degree-two coefficient of $R_1$ with load $w$ converge to those of $V_1$. If $g$ is a common reserve constant, then $2J_2^{R_1}(w)\le\Lambda_{R_1}(w)^2(1-g/8)$ for every admissible $d$, and in the limit $1-29/2212\le1-g/8$. Hence $g\le8\cdot29/2212=58/553$.  ∎

The witness gives no information about whether a higher degree lowers the upper bound.

## 6. Two shared banks

The way we split the activity among edge types can improve the reserve. To see this, consider a separate model in which each row has one private column and access to two banks of shared columns. Under a positivity condition we can compute the sharp uniform reserve and quantify the gain from splitting the activity.

Take $s$ rows, one private column per row, and two disjoint banks of $d\ge s$ columns each. Row $i$ is the center of a star block joining its private column to both banks. Independently for each row choose a type in $\{0,1,2\}$ with fixed probabilities $p_{i,0},p_{i,1},p_{i,2}$. For each bank choose a uniform injection of the $s$ rows into its $d$ columns, independently of the other bank and of the types. A row of type $0$ uses its private column. A row of type $b\in\{1,2\}$ uses the column assigned to it by bank $b$. The output is a matching with marginal $p_{i,0}$ on the private edge and $p_{i,b}/d$ on each edge to bank $b$. The type probabilities are part of the law and are fixed before the activities.

For $s=1$ the output is exactly one edge, so $\mathbb E\prod_{e\in M}(1+zw_e)=1+z\Lambda$ and $J_j=0$ for $j\ge2$. The rank is one and no reserve constraint arises (this includes $s=d=1$). Assume from now on $2\le s\le d$. Every matching uses at most $s$ rows, so $J_j=0$ for $j>s$.

Fix activities $w\ge0$ with $\Lambda>0$ and let $\alpha_b$ be the share of $\Lambda$ carried by edges of type $b$. For a compatible list of edges that uses $k_1$ and $k_2$ columns of the two banks, the joint probability divided by the product of the marginals is

$$
D(k_1,k_2)=R_d(k_1)R_d(k_2),\qquad R_d(k)=\frac{d^k}{(d)_k},
$$

since after fixing some columns the remaining injection is uniform on the free columns. With $p_e$ the marginal of edge $e$, draw $j$ edges independently with probabilities $p_ew_e/\Lambda$, and let $m_{\boldsymbol k}$ be the probability of obtaining distinct rows, compatible columns and type counts $\boldsymbol k=(k_0,k_1,k_2)$. Then

$$
\frac{j!J_j}{\Lambda^j}=\sum_{\boldsymbol k}D(k_1,k_2) m_{\boldsymbol k},\qquad \sum_{\boldsymbol k}m_{\boldsymbol k}\le C_j(1/s),\qquad 0\le m_{\boldsymbol k}\le\binom{j}{k_0,k_1,k_2}\prod_{b=0}^2\alpha_b^{k_b}C_{k_b}(1/s),\tag{10}
$$

by Maclaurin's inequality for the normalized row masses [15], applied globally and within each type.

**Theorem 6.1** (two banks).
Let $2\le s\le d$ and $\gamma_0=(d-s)/(s(d-1))$.

1. The law has reserve $\gamma_0$ for all activities. If all rows have positive probability of using one common bank, $\gamma_0$ is the largest uniform reserve.
2. Allocating the budget $C_j(1/s)$ greedily to the states of largest $D$, up to their ceilings in (10), attains the exact maximum of the linear relaxation, with dual certificate $\zeta C_j(1/s)+\sum_{\boldsymbol k}(D-\zeta)_+b_{\boldsymbol k}$, where $\zeta$ is the factor of the last state used and $b_{\boldsymbol k}$ the ceiling.
3. For $2\le j\le s$,

$$
\frac{j!J_j}{\Lambda^j}\le C_j(1/s)R_d(j)\Bigl[1-\frac{j-1}d\bigl(1-\alpha_1^j-\alpha_2^j\bigr)\Bigr].
$$
4. If $\alpha_1<1$ and $\alpha_2<1$, the gain is strict in every degree $2\le j\le s$, and the mixture of activities has the common reserve

$$
\gamma_0+\min_{2\le j\le s}\frac{(j-1)(1-\alpha_1^j-\alpha_2^j)/d}{\sum_{a=1}^{j-1}a/(1-a\gamma_0)} .
$$
<!-- end -->

*Proof sketch.* The largest factor $D$ is $R_d(j)$, attained when all $j$ columns lie in one bank. Since $R_d(k+1)/R_d(k)=d/(d-k)$ increases with $k$, moving a column from the smaller bank count to the larger one cannot decrease the product. Among states using both banks the bound is $R_d(j-1)R_d(1)=R_d(j-1)$. If a private column is used, at most $j-1$ columns come from the banks, giving the same bound. By (10) the two extreme states carry total mass at most $C_j(1/s)(\alpha_1^j+\alpha_2^j)$. This gives part 3.

Part 1 follows factor by factor from $(1-a/s)/(1-a/d)=1-a(d-s)/(s(d-a))$, and optimality from $s$ edges of the common bank with equal marginal weight on distinct rows and columns, which give exactly $1-\gamma_0$ in degree two. For part 4, raising $\gamma_0$ by $\theta$ costs the product at most a relative $\theta\sum_{a=1}^{j-1}a/(1-a\gamma_0)$, by $\prod(1-v_a)\ge1-\sum v_a$.

For part 2, fill the states in decreasing order of $D$ until the budget is exhausted. At the last factor $\zeta$, the states with $D>\zeta$ are full and those with $D<\zeta$ are empty. Thus the greedy allocation attains the displayed dual bound.  ∎

With the activity split equally among the private type and the two banks, the exact greedy allocation and its dual give the reserves of Table 3, written as $g=s\gamma$. The adaptive values are guarantees of the relaxation for this mixture of activity.

**Table 3.** Uniform and adaptive reserves with two banks, $\alpha_0=\alpha_1=\alpha_2=1/3$.

| $s$ | $d$ | Optimal uniform $s\gamma_0$ | Certified adaptive $s\gamma$ | Limiting degree |
|---|---|---|---|---|
| $16$ | $32$ | $16/31\approx0.516129$ | $34393/40000=0.859825$ | $8$ |
| $48$ | $96$ | $48/95\approx0.505263$ | $425919/500000=0.851838$ | $22$ |

## 7. Consequences

Throughout this section $M$ is one of the laws $R_h$, $Q_\lambda$ of Theorem 3.1 on a network of $s$ blocks with physical rank $r$, and $\gamma=\bar g/s$.

### 7.1. Overload of a fixed edge set

**Corollary 7.1**.
Fix $F\subseteq E$ before sampling and put $X_F=|M\cap F|$ and $\Lambda_F=\sum_{e\in F}\mathbb P(e\in M)$. For every integer $k\ge1$ and every $1\le j\le\min(k,r)$,

$$
\mathbb P(X_F\ge k)\le\min\Bigl\{1, \frac{\Lambda_F^j C_j(\gamma)}{(k)_j}\Bigr\},\qquad (k)_j=k(k-1)\cdots(k-j+1).
$$

If $k>r$, the probability is zero. <!-- end -->

*Proof.* Both $J_j(\mathbf 1_F)$ and $\mathbb E\binom{X_F}{j}$ sum the inclusion probabilities of the $j$-subsets of $F$. On $\{X_F\ge k\}$ the binomial coefficient is at least $\binom kj$. Markov's inequality, as in the binomial-moment method of [21], and Theorem 3.1 give the bound.  ∎

The bound uses the true marginals and allows minimization over $j$. For a finite family of fixed resources, the sum of the individual bounds controls the overload of any of them, without independence between resources.

*Example.* Take $48$ blocks in a cycle. Block $i$ has a private row $y_i$, the shared rows $v_{i-1},v_i$ (indices modulo $48$), and columns $c_i^0,c_i^1$. Row $v_i$ requests blocks $i$ and $i+1$. The $96$ rows and $96$ columns fill a bank of $192$ vertices, so $d=191$. Fix $F=\{y_ic_i^0:0\le i<48\}$, one edge per block.

We want to certify that the probability of at least $26$ hits is at most $2\cdot10^{-4}$. For rescue at $\lambda=1$ the marginal is $384425/1732752$ and $\Lambda_F=384425/36099\approx10.649$. All three profiles in Table 4 (Section 7.3) give their best bound at $j=16$, but only the reserve of Theorem 3.1 meets this budget. Figure 3 shows the bounds near the minimum.

> **Figure 3.** Bounds $\Lambda_F^jC_j(\gamma)/(26)_j$ for the $48$-block cycle, $d=191$, rescue at $\lambda=1$. The vertical scale is logarithmic. The three curves attain their minima at $j=16$. The horizontal line marks the budget $2\cdot10^{-4}$.

| $j$ | Poisson comparison | reserve $1/(91s)$ | reserve $\bar g/s$ |
|---|---|---|---|
| 10 | 9.7312e-04 | 9.6314e-04 | 8.9244e-04 |
| 11 | 6.4768e-04 | 6.3957e-04 | 5.8263e-04 |
| 12 | 4.5982e-04 | 4.5292e-04 | 4.0494e-04 |
| 13 | 3.4976e-04 | 3.4357e-04 | 3.0095e-04 |
| 14 | 2.8652e-04 | 2.8060e-04 | 2.4040e-04 |
| 15 | 2.5426e-04 | 2.4822e-04 | 2.0763e-04 |
| 16 | 2.4615e-04 | 2.3948e-04 | 1.9525e-04 |
| 17 | 2.6213e-04 | 2.5409e-04 | 2.0156e-04 |
| 18 | 3.1017e-04 | 2.9948e-04 | 2.3075e-04 |
| 19 | 4.1288e-04 | 3.9701e-04 | 2.9659e-04 |
| 20 | 6.2812e-04 | 6.0134e-04 | 4.3482e-04 |
| 21 | 1.1148e-03 | 1.0624e-03 | 7.4224e-04 |
| 22 | 2.3744e-03 | 2.2519e-03 | 1.5174e-03 |

*(Data of the figure, degrees 10–22. The PDF shows them on a log scale, from `01_manuscript/figures/fig3.tex`.)*

### 7.2. Composition over stages

In stage $i$ fix an admissible network of $s_i\ge1$ blocks and a resource $F_i$ before sampling. Let $M_i$ be the marked output, $X_i=|M_i\cap F_i|$, $\mu_i=\sum_{e\in F_i}\mathbb P(e\in M_i)$ and $q_i=s_i/\bar g$. Theorem 3.1 gives $\mathbb E\binom{X_i}{j}\le\mu_i^jC_j(1/q_i)/j!$ up to the physical rank, and $X_i\le2s_i$.

For polynomials in $z$ write $P\preceq Q$ when every coefficient of $P$ is at most the corresponding coefficient of $Q$.

**Proposition 7.2** (composition).
Let $s_i$ and $\mu_i$ be deterministic.

1. If the $X_i$ are independent, $N_i=\lceil q_i\rceil$, $N=\sum_iN_i$, and $\mu=\sum_i\mu_i$, then

$$
\mathbb E\binom{\sum_iX_i}{j}\le\binom Nj\Bigl(\frac\mu N\Bigr)^j=\frac{\mu^j}{j!}C_j(1/N)\qquad(0\le j\le N).
$$

The same holds for dependent stages if, conditionally on every earlier history of positive probability, each $X_i$ has the profile above with the same deterministic $s_i$, $\mu_i$, and cap $2s_i$.
2. (Predictable budget.) Suppose $N_i\in\mathbb N$ is chosen before stage $i$ from the history, $\mathbb E[(1+z)^{X_i}\mid\mathcal F_{i-1}]\preceq(1+\rho z)^{N_i}$ for a fixed $\rho\ge0$, and the remaining integer budgets $\beta_i$, determined by the history up to stage $i$, satisfy $0\le\beta_i\le\beta_{i-1}-N_i$ with $\beta_0$ deterministic. Then $\mathbb E[(1+z)^{\sum_{i\le m}X_i}]\preceq(1+\rho z)^{\beta_0}$.
3. (Common rate.) Under the hypotheses of part 1 (independent stages, or the conditional version stated there), if $\mu_i/q_i=\rho$ for all $i$, then for every $j\ge1$ with $j-1\le\min_iq_i$,

$$
\mathbb E\binom{\sum_iX_i}{j}\le\rho^j\binom{\sum_iq_i}{j}=\frac{(\sum_i\mu_i)^j}{j!} C_j\Bigl(\frac{\bar g}{\sum_is_i}\Bigr).
$$
<!-- end -->

*Proof sketch.* Since $2s_i<q_i\le N_i$, all relevant factors are nonnegative and $\mathbb E[(1+z)^{X_i}]\preceq(1+\mu_iz/N_i)^{N_i}$. Multiplying the conditional inequality by $(1+z)^{X_1+\dots+X_{i-1}}$, which has nonnegative coefficients and is determined by the history, and iterating, bounds the load polynomial by the product of the stage majorants. Its coefficients are elementary symmetric sums of $N$ nonnegative numbers with sum $\mu$, maximized when all entries equal $\mu/N$. Indeed, among maximizers choose one of least sum of squares. Averaging two unequal entries keeps their sum, raises their product and does not decrease the symmetric sum.

For part 2, work backward. The budget after stage $i$ permits the factor $(1+\rho z)^{\beta_i}$. Multiplication by the conditional bound for the stage costs at most $N_i$ further powers, and $\beta_i+N_i\le\beta_{i-1}$.

Part 3 replaces $N_i$ by the real capacity $q_i$, using the generalized binomial coefficients, which are nonnegative under the degree condition, and the generalized Vandermonde identity obtained from $\prod_i(1+z)^{q_i}=(1+z)^{\sum_iq_i}$.  ∎

Markov's inequality then divides each bound by $\binom kj$ for the event $\sum_iX_i\ge k$, and the event is impossible when $k$ exceeds the sum of the ranks of the resources.

*Example.* Run two independent rescues at $\lambda=1$ on copies of the $48$-block cycle, each with $\mu_i=384425/36099$. For the event $X_1+X_2\ge52$, all $52$ degrees are admissible for the common rate. Both compositions in Table 4 certify the budget $7\cdot10^{-8}$. The reserve $1/(91s)$ does not.

### 7.3. Weighted loads

**Proposition 7.3**.
Fix costs $c_e\ge0$ before sampling and let $W=\sum_{e\in M}c_e$. For $t\ge0$ let $\Lambda(t)=\sum_e\mathbb P(e\in M)(e^{tc_e}-1)$. For every $b\in\mathbb R$ and $t\ge0$,

$$
\mathbb P(W\ge b)\le\min\Bigl\{1, e^{-tb}\sum_{j=0}^r\frac{\Lambda(t)^j}{j!}C_j(\gamma)\Bigr\}.
$$

With $N=\lceil s/\bar g\rceil$ one may also use the majorant $e^{-tb}(1+\Lambda(t)/N)^N$. If $\Lambda(t)>0$, the sum is strictly smaller than $e^{\Lambda(t)}$. <!-- end -->

*Proof.* With $w_e(t)=e^{tc_e}-1\ge0$ one has $e^{tW}=\prod_{e\in M}(1+w_e(t))$ pointwise. Taking expectations and bounding each $J_j(w(t))$ by Theorem 3.1 gives the sum. Markov's inequality applied to $e^{tW}$ gives the tail, as in [17]. The majorant with $N$ follows from the coefficient comparison of Proposition 7.2 at $z=1$.  ∎

*Example.* In the same rescue experiment, assign cost $1$ to $24$ of the resource edges, cost $2$ to the other $24$, and cost $0$ elsewhere. Write $X$ and $Y$ for the respective numbers of hits on the two sets of positive cost. Thus $W=X+2Y$. With $u=e^t=7/4$ we get $\Lambda(t)=45\Lambda_F/32$, and the resource has rank at most $48$. For $W\ge42$ the reserve bound is below $0.000160249<9/50000$.

For the same costs let $F(u)=u^{-42}\exp(x(u))$, where $x(u)=\Lambda_F(u+u^2-2)/2$. The derivative of $\log F$ has the sign of $\Lambda_F u(2u+1)-84$, which increases strictly for $u\ge1$. Thus the best Poisson exponential bound is
$$
F(u_*),\qquad u_*=\frac{\sqrt{1+672/\Lambda_F}-1}{4},\qquad
0.000197756<F(u_*)<0.000197757.
$$
For a rational check take $l=1.75161511328$ and $h=1.75161511329$. Substitution in the derivative test gives $l<u_*<h$. With $S(x)=\sum_{k=0}^{80}x^k/k!$, bound $F(u_*)$ below by $S(x(l))/h^{42}$ and above by
$$
l^{-42}\left(S(x(h))+\frac{x(h)^{81}}{81!(1-x(h)/82)}\right).
$$
The remainder follows by a geometric series. These bounds give the displayed interval, which lies above the budget $9/50000$.

*Using a single coefficient.* We can do better by choosing activities for the two sets before applying Theorem 3.1. Give the edges of cost $1$ activity $25$, the edges of cost $2$ activity $69$, and all other edges activity zero. The costs still define the event. The activities determine the statistic
$$
H(x,y)=[z^{16}](1+25z)^x(1+69z)^y
=\sum_{i=0}^{16}\binom xi\binom y{16-i}25^i69^{16-i}.
$$
On $X+2Y\ge42$ we have $Y\ge9$, since $X\le24$. For $9\le Y\le21$ the pair $(X,Y)$ dominates $(42-2Y,Y)$ coordinatewise. For $Y>21$ it dominates $(0,21)$. The coefficient is nondecreasing in both coordinates. Substitution in the finite sum gives
$$
\min_{9\le y\le21} H(42-2y,y)=H(0,21)=\binom{21}{16}69^{16}.
$$
Here $y$ ranges over the integers. Each group contributes $\Lambda_F/2$ before weighting, so the intensity for these activities is $47\Lambda_F$. The expectation of $H(X,Y)$ is exactly the sixteenth inclusion coefficient. Markov's inequality and Theorem 3.1 therefore give
$$
\mathbb P(W\ge42)\le
\frac{(47\Lambda_F)^{16}C_{16}(\bar g/48)}
     {16!\binom{21}{16}69^{16}}
<0.000109462.
$$
This choice of activities lowers the bound at $u=7/4$ by about $31.7\%$. The calculation gives one feasible choice of activities and degree.

*Combining two coefficients.* A single coefficient has to be large at every point on the boundary of the event. We can instead add two nonnegative statistics and bound the sum from below. This allows one statistic to compensate for small values of the other.

**Proposition 7.4**.
Consider the rescue law at $\lambda=1$ on any admissible network with $48$ blocks and $192$ bank vertices. Fix disjoint sets $F_1,F_2$ of $24$ edges each before sampling. If $X=|M\cap F_1|$ and $Y=|M\cap F_2|$, then

$$
\mathbb P(X+2Y\ge42)<\frac{99537}{10^9}<10^{-4}.
$$

<!-- end -->

*Proof.* For activities $a,b\ge0$ on $F_1,F_2$, respectively, and zero elsewhere, put

$$
H_j(a,b;x,y)=[z^j](1+az)^x(1+bz)^y
=\sum_{i=0}^j\binom xi\binom y{j-i}a^ib^{j-i}.
$$

Disjointness gives this product on each outcome. Each edge has marginal $p=384425/1732752$, so the intensity is $24p(a+b)$. By Theorem 3.1, for $1\le j\le96$,

$$
\mathbb E H_j(a,b;X,Y)\le U_j(a,b)
:=\frac{[24p(a+b)]^j}{j!}C_j(\bar g/48).
$$

Take $T(x,y)=23H_{15}(8,27;x,y)+H_{16}(11,29;x,y)$. Both summands are nonnegative and nondecreasing in each count. If $x+2y\ge42$ and $0\le x,y\le24$, put $k=\min(y,21)$. Then $9\le k\le21$ and $(x,y)$ dominates $(42-2k,k)$ coordinatewise. Evaluating the two finite sums at these thirteen integer pairs gives

$$
D:=\min_{9\le k\le21}T(42-2k,k)=T(10,16)=8467462375634925211258866055.
$$

Thus $D\mathbf 1_{\{X+2Y\ge42\}}\le T(X,Y)$. Taking expectations gives

$$
\mathbb P(X+2Y\ge42)
\le\frac{23U_{15}(8,27)+U_{16}(11,29)}{D}
<\frac{99537}{10^9}.
$$

Both statistics use the same sample. Linearity of expectation suffices.  ∎

For the example above, the two-coefficient bound is about $9.07\%$ smaller than the single-coefficient bound. The event and the output law are the same in both calculations.

**Table 4.** Tail bounds on the $48$-block cycle for $d=191$, $\lambda=1$, and $\Lambda_F=384425/36099$. The Poisson minimum lies in the indicated open interval. All other bounds are rounded outward. The last two rows use the same costs with different activities.

| Event and budget | Information used | Degree | Bound |
|---|---|---|---|
| $X_F\ge26$, budget $2\cdot10^{-4}$ | Poisson comparison | $j=16$ | $0.000246154190$ |
|  | reserve $1/(91s)$ | $j=16$ | $0.000239475963$ |
|  | reserve $\bar g/s$ | $j=16$ | $\mathbf{0.000195248083}$ |
| $X_1+X_2\ge52$, budget $7\cdot10^{-8}$ | reserve $1/(91s)$ | $j=31$ | $>9.063413\cdot10^{-8}$ |
|  | integer capacities $N_1=N_2=524$ | $j=32$ | $<6.010737\cdot10^{-8}$ |
|  | common rate | $j=32$ | $<\mathbf{6.005924\cdot10^{-8}}$ |
| $W\ge42$, budget $9/50000$ | Poisson minimum | — | $(0.000197756,0.000197757)$ |
|  | reserve $\bar g/s$, $u=7/4$ | — | $<\mathbf{0.000160249}$ |
|  | activities $25,69$ | $j=16$ | $<\mathbf{0.000109462}$ |
|  | Proposition 7.4 | $15,16$ | $<\mathbf{0.000099537}$ |

The last two rows also apply to any admissible network of the same size and any two disjoint sets of $24$ edges each. The cycle supplies a concrete instance.

## 8. Formalization and reproducibility

Theorem 3.1 quantifies over the network as well as the activity. In Lean the edge, block, row, and bank vertex types are finite and may belong to any universe. The incidence data specify the three rows and two columns of each block. An embedding identifies the physical vertices with distinct bank vertices. Each conclusion uses the intensity of the output law at the chosen time. The two bounds in Theorem 3.2 hold in every universe, by lifting the eight-block witness.

The source proof of Theorem 3.1 combines the finite bridge with the cover of Section 4.5. It checks the rational inequalities by kernel reduction. The quadrature and transport estimates explain how to find certificates. To verify a record, Lean checks its endpoint and Bernstein inequalities directly. The proof for $(2,7)$ in this argument uses the inclusion bounds at $g_f/2$. The separate proof of Theorem 4.2 uses the exact bank identity and the pair probabilities of Table 2.

**Separate reference computations.** The following counts describe a different partition. They are not inputs to the Lean proof and cannot be added to the counts in Sections 4.5 and 4.6.

The separate reference computation uses $1938$ records, with $1375$ constant transports, $33$ affine transports, $509$ profiles computed directly at the target, and $21$ profiles with price jumps. An independent rational checker covers $1254$ density cells. Certo Math 0.40.0 [3] covers $3544$ terminal boxes and checks $2{,}027{,}127$ polynomial leaves.

The reference checker covers $2209$ rays and $80$ residual triples $(s,d,j)$. Nine triples need a total of $23$ rescue intervals and the corresponding redirection checks. The checker squares the ratio $K_j^\ast(H_\lambda b_\lambda/p_Q)^jU_j/C_j(g_f/s)$ to remove the square root in $H_\lambda$. The largest residual squared ratio is below $0.9999969$, at $(4,13,2)$. The margins are about $3.2\cdot10^{-6}$ for the square and $1.6\cdot10^{-6}$ for the ratio itself. Both margins refer to this comparison at $g_f$. In this computation all three comparators are needed only for $s\le6$.

The source proofs use Lean 4 [13], version `v4.35.0-rc3`, and Mathlib [11] at revision `c55e6e786f49471c72fbddbec5415808896aec1e`. The definition of the inclusion mass for a uniform perfect matching comes from the formal companion of [22], registered as `PALOMAR-2026-12-11-000022`. The uniform comparison without the atlas gives the reference reserve $1/(91s)$ used in Tables 1 and 4.

The [Lean development](https://github.com/jtraverso/poisson-reserves-stability/tree/10d06090f97a1b0be074efcdfdd79296c249807c) combines the [finite range](https://github.com/jtraverso/poisson-reserves-stability/tree/6578df31134bc28c590dac5005ec844aa86a47ed) and the [atlas range](https://github.com/jtraverso/poisson-reserves-stability/tree/6a7faa7a5dce06d611a1282211250f5751ab0a2b) as in Section 4.7. The proof of Theorem 3.1 uses both ranges in a single argument. The [registered two-block result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000013) concerns Theorem 4.2.

The [build and audit](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52134293688) compared the fully printed types of all $23$ target declarations with their specifications. The axiom audit covered $120$ distinct declarations in the solution, including the proofs of both coefficient bounds in Table 4. Each depends on at most the three standard Lean axioms listed in Appendix A. The weighted proofs start from the rescue law and its exact marginals. Separate rational calculations check the finite sums and final inequalities.

## 9. Further questions

We know that $\bar g\le g^\ast\le58/553$. A higher-degree witness or a smaller degree-two deficit at a finite bank could lower the upper bound. On the other side, the reference atlas leaves the least room near $x=0$ and $t\approx0.46$, where the integrated prices and the reserve determine the margin.

Can we improve on $\bar g$ for sufficiently large banks? The charge in (8) is of order $d^{-2}$, but Section 5 still gives the limiting ceiling $58/553$. An upper bound for a fixed bank would require a separate argument.

It also remains open whether the split between private and shared rows in a $K_{3,2}$ network yields a larger reserve, as the split between types does in Theorem 6.1.

## Appendix A. Correspondence with the Lean development

The names in Table 5 are relative to `PoissonReserve.Paper1` except that `R019` and `R020` are relative to `PoissonReserve`. The source proof `paper1_main2` is the proof used by the package entry point `paper1_main`. For Theorem 4.2 the reserve bounds are universe-polymorphic. The greatest-element statement uses the concrete witness in `Type 0`.

The proof entry point `PoissonReserveSolution` imports the main theorem and the results on the bank limit, the linear relaxation, the adaptive bound, the numerical examples, and both weighted bounds. The axiom audit covers $120$ distinct declarations, including the $23$ whose fully printed types were checked against their specifications. Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` occur.

**Table 5.** Selected declarations in the Lean source. The declaration index accompanying the formal companion lists the individual axiom checks. The helper for (7) is in the source but was not a separate audit target.

| Result | Content | Lean declarations |
|---|---|---|
| 2.1, 2.2 | Exact marginals | `R019.markedRedirection_marginal_exact`, `R019.markedPath_marginal_nat` |
| §2.4 | Marginal ceiling | `R020.markedArchitecture_poisson_optimum_91` |
| 3.1 | Universal reserve | `paper1_main2` |
| 3.2 | Universal interval | `WitnessP8Univ.optimal_common_constant_interval_univ` |
| 3.3 | Degree two | `Gamma2.physical_gamma2`, `Gamma2.gamma2_optimal` |
| §4.2 | Transfer | `rescue_from_auxiliary`, `redirection_from_auxiliary` |
| (7) | Gate comparison | `markedPath_gate_aware_comparison` |
| (8) | Bank charge | `gateAwareCost_bound` |
| 4.1 | Contraction | `contraction_principle`, `uniform_contraction` |
| §4.5 | Warm window | `WarmMerge2.warm_obligation2`, `SectionFour.warmTreeUsedRecords` |
| §4.6 | Finite bridge | `RayCert.finiteBridge`, `SectionFour.finiteBridgeRows_interval_count` |
| 4.2 | Optimal reserve | `rescue27_exact_reserve`, `redirection27_exact_reserve`, `twoBlockOptimalReserve_isGreatest` |
| §5 | Witness and limit | `WitnessP8.aux_degree_two_exact`, `WitnessP8.witness_normalized_tendsto` |
| 6.1 | Two banks | `TwoBanks.twoBank_uniform_optimal`, `TwoBanks.twoBank_adaptive_reserve`, `LP.lp_exact` |
| 7.1 | Overload | `FactorialReserve.overload` |
| 7.2 | Composition | `composed_binomial_moment`, `futureLoad_adaptive_budget`, `composed_common_rate_moment` |
| 7.3 | Weighted loads | `FactorialReserve.weighted_load`, `FactorialReserve.weighted_load_lt_poisson` |
| §7.3 | Single coefficient | `weighted_example_r3` |
| 7.4 | Two coefficients | `WeightedPair.eventBound`, `WeightedPair.combine`, `weighted_example_pair` |
| §7 | Cycle | `exists_network_48_192`, `cycle_overload`, `cycle_composition`, `cycle_weighted` |
| B.2, B.3 | Input law | `R019.markedJoint_factorization`, `R019.inputLaw_inclusion_formula`, `R019.markedJoint_conditional_independence` |
| B.4 | One edge | `R019.markedInput_formula4_given_P` |
| B.5 | Bank comparison | `R019.marked_bank_requirement_density_domination` |
| (B.4) | Exact mass | `marked_bank_exact`, `physicalRequirement_exact_mass` |

## Appendix B. Construction of the prescribed input

Throughout, $\mathfrak M(V)$ denotes the set of perfect matchings of $V$, $|V|=d+1$, and the bank $T$ is uniform on $\mathfrak M(V)$. For $r\le(d+1)/2$ put

$$
\pi_r(d)=\prod_{u=0}^{r-1}(d-2u)^{-1},\qquad A_k(D)=\sum_{\ell=0}^{k}(-1)^\ell\binom k\ell\pi_\ell(D).
$$

If $f_1,\dots,f_r$ are pairwise disjoint pairs of $V$, then $\mathbb P(f_1,\dots,f_r\in T)=\pi_r(d)$. Conditionally on this event, $T$ minus these pairs is a uniform perfect matching of the remaining $d+1-2r$ vertices, so for $k$ further disjoint pairs $g_1,\dots,g_k$,

$$
\mathbb P\bigl(f_1,\dots,f_r\in T,\ g_1,\dots,g_k\notin T\bigr)=\pi_r(d)\,A_k(d-2r)\tag{B.1}
$$

by inclusion–exclusion. In particular $\mathbb P(e\in T)=1/d$ and $\mathbb P(e,e'\in T)=1/(d(d-2))$ for disjoint pairs $e,e'$.

### B.1. The joint law of $(T,P)$

Write $\xi=(U,Z,G)$ for the auxiliary variables of Section 2.2. Here $U=(U_i)_i$ are independent uniform injections $U_i:C_i\to D_i$, $Z(v)$ is the category of the row $v$, and $G=(G_i)_i$ are the gates, all independent, with product law $w(\xi)$. The *owners* of block $i$ are

$$
R_i(\xi)=\{v\in U_i(C_i):\ Z(v)=i,\ G_i=1\},
$$

so $|R_i|\le2$, every row has at most one owner, and $N_0(\xi)=\{U_i(c)c:\ U_i(c)\in R_i(\xi)\}$. Let $\tau_i$ be the transposition of the two columns of $C_i$. Replacing $U_i$ by $U_i\circ\tau_i$ does not change the image $U_i(C_i)$, hence does not change $R_i$. It only reverses the assignment of the owned rows to the columns.

**Definition B.1** (prescribed input). Draw $\xi\sim w$ and, independently, $T$ uniform on $\mathfrak M(V)$. Given $(\xi,T)$, choose independently for each block an orientation $\varepsilon_i\in\{\mathrm{id},\tau_i\}$, uniformly among those for which $U_i\circ\varepsilon_i$ contains every edge of $T\cap(R_i\times C_i)$. Put $\xi'=(U\circ\varepsilon,Z,G)$ and

$$
P=N_0(\xi'),\qquad M_0=\bigcup_i T\cap(R_i\times C_i).
$$

<!-- end -->

At least one orientation is admissible. The edges of $T$ in $R_i\times C_i$ form a matching between at most two owned rows and the two columns, and $U_i$ or $U_i\circ\tau_i$ realizes it. If $R_i\ne\varnothing$ there are two admissible orientations when $T\cap(R_i\times C_i)=\varnothing$ and one otherwise. If $R_i=\varnothing$, both orientations are admissible. Equivalently, $P\cap(R_i\times C_i)$ is a uniform completion of $T\cap(R_i\times C_i)$ to an injection of $R_i$ into $C_i$. Thus the owners are independent of the bank, and the completion is uniform among the assignments consistent with the bank. Owners are preserved, $R_i(\xi')=R_i(\xi)$, and every admissible orientation gives

$$
P\cap T=M_0 .\tag{B.2}
$$

Indeed, an edge of $P\cap T$ lies in the rectangle $R_i\times C_i$ of its owner, and conversely the completion keeps every edge of $T\cap(R_i\times C_i)$.

For a matching $P$ obtained in this way, write $R_i$ for the rows covered by $P_i=P\cap E_i$ and define, for $T\in\mathfrak M(V)$,

$$
\kappa_i(T;P)=\begin{cases}2,&P_i\cap T\ne\varnothing,\\0,&T\cap(R_i\times C_i)\not\subseteq P_i,\\1,&\text{otherwise}.\end{cases}
$$

The first two cases are exclusive. If $P_i=\varnothing$ then $\kappa_i\equiv1$.

**Lemma B.2** (joint density). The pair $(\xi',T)$ has law

$$
\mathbb P(\xi'=x,\ T=t)=w(x)\,|\mathfrak M(V)|^{-1}\prod_i\kappa_i\bigl(t;N_0(x)\bigr).
$$

<!-- end -->

*Proof.* The map $(\xi,\varepsilon)\mapsto(\xi\circ\varepsilon,\varepsilon)$ is an involution and $w(\xi\circ\varepsilon)=w(\xi)$, because $U_i$ is uniform. Fix $(x,t)$. Each $\varepsilon$ has exactly one preimage $\xi=x\circ\varepsilon$, with the same owners and images as $x$. The admissible set at block $i$ is therefore the same for $\xi$ and for $x$, and $\varepsilon_i$ is chosen with probability $\mathbf 1\{\text{admissible}\}/a_i$, where $a_i\in\{1,2\}$ is the number of admissible orientations. Summing over the $2^s$ vectors $\varepsilon$ gives $w(x)|\mathfrak M(V)|^{-1}\prod_i 2\,\mathbf 1\{x_i\text{ admissible}\}/a_i$. By the case analysis above, $2\,\mathbf 1\{\cdot\}/a_i=\kappa_i(t;N_0(x))$. ∎

**Lemma B.3** (marginals and conditional structure).
(a) $\xi'$ has law $w$, and $T$ is uniform.
(b) $P$ has the inclusion probabilities (3).
(c) Conditionally on $P$, the variables $\xi'$ and $T$ are independent. The conditional law of $\xi'$ is the posterior $w(x)\mathbf 1\{N_0(x)=P\}/\mathbb P(N_0=P)$ of Section 2.2, and the conditional law of $T$ is $|\mathfrak M(V)|^{-1}\prod_i\kappa_i(\cdot;P)$.

<!-- end -->

*Proof.* (a) The law of $T$ is unchanged by the completion step, so it is uniform. For $\xi'$, it suffices that $\mathbb E\prod_{i\in S}\kappa_i(T;P)=1$ for uniform $T$, a fixed $P$ and every set $S$ of blocks. The relabeling $T\mapsto\tau_iT$ preserves the uniform law, leaves $\kappa_j$ unchanged for $j\ne i$, and satisfies $\kappa_i(T)+\kappa_i(\tau_iT)=2$. Averaging over the pair $\{T,\tau_iT\}$ removes the factor $\kappa_i$, and induction on $|S|$ finishes.

(b) By (a), $P=N_0(\xi')$ with $\xi'\sim w$, which is the representation of Section 2.2. Formula (3) follows from the computation given there.

(c) In Lemma B.2 the factor $\prod_i\kappa_i$ depends on $x$ only through $N_0(x)=P$, so the joint density factorizes as $[w(x)\mathbf 1\{N_0(x)=P\}]\cdot[\prod_i\kappa_i(t;P)]$ on the event $\{N_0(\xi')=P\}$. ∎

Part (c) shows that the observed-input construction of Section 2.2 gives the same joint law as Definition B.1. Given $(T,P)$, we draw the auxiliaries from the posterior, without consulting $T$. More precisely, if $L(t,p)$ is the law of $(T,P)$ and $K_p$ the posterior kernel, then $L(t,p)K_p(x)$ is the law of $(T,P,\xi')$. The rescue and redirection uniforms are drawn independently of $(T,P,\xi')$. Hence every event built from $(P,\xi')$ and these uniforms is conditionally independent of $T$ given $P$.

We can write the posterior explicitly. With $\phi_v=1-\tfrac12\sum_i\mathbf 1\{G_i=1,\ v\in U_i(C_i)\}$ for a row $v$ free in $P$, and $\phi_v=\tfrac12\mathbf 1\{G_i=1,\ vc\in U_i\}$ if $vc\in P_i$, one has $\mathbb P((U_i,G_i)_i\mid P)\propto\prod_iw_i(U_i,G_i)\prod_v\phi_v$, after which the categories are drawn independently row by row.

The marginal law of $P$ in (3) also follows directly from the owners. The pair $(U_i(C_i),G_i)$ induces four equiprobable states per block, corresponding to a closed gate or one of the three omitted rows with an open gate. Hence the probability that every row $v$ of a set $A$ is owned by a prescribed requested block $i(v)$ is $4^{-|A|}$, provided no block is prescribed three rows, and zero otherwise. Given the owners, the column assignments are uniform and independent over blocks, which contributes $\prod_i(2)_{k_i}^{-1}$.

### B.2. Conditional bank inclusion of one edge

**Lemma B.4** (formula (4)). Let $e=uc$ be a physical edge of block $i$ whose endpoints are free in $P$. Then $|P_i|\le1$, and

$$
\mathbb P(e\in T\mid P,\xi')=\mathbb P(e\in T\mid P)=\frac1d\Bigl(1+\frac{\mathbf 1_{\{|P_i|=1\}}}{d-2}\Bigr).
$$

<!-- end -->

*Proof.* Lemma B.3(c) gives the first equality and expresses the probability as $\mathbb P(e\in T\mid P)=\mathbb E[\mathbf 1\{e\in T\}\prod_j\kappa_j(T;P)]$ for uniform $T$. For $j\ne i$ the relabeling $\tau_j$ fixes $u$ and $c$, so the pairing argument of Lemma B.3(a) removes $\kappa_j$. If $P_i=\varnothing$, then $\kappa_i\equiv1$, and the probability is $\mathbb P(e\in T)=1/d$. If $P_i=\{wc'\}$ with $w\ne u$ and $C_i=\{c,c'\}$, then on $\{e\in T\}$ the row $w$ cannot be matched to $c$. Hence $\kappa_i=1+\mathbf 1\{wc'\in T\}$, and the probability is $\mathbb P(e\in T)+\mathbb P(e,wc'\in T)=1/d+1/(d(d-2))$ by (B.1). ∎

Consequently, for any extension $N\supseteq P$ generated from $(P,\xi')$ and independent uniforms, the safe repair $N\setminus(T\setminus P)$ loses exactly $[\mathbb P(e\in N)-\mathbb P(e\in P)]/d+\mathbb P(e\in N\setminus P,\ |P_i|=1)/(d(d-2))$ at each edge $e$ of block $i$. Proposition 2.1 uses Lemma B.4 in this form.

### B.3. The joint property used by the comparison (7)

Fix the auxiliaries $\xi'$ and a matching $S\subseteq E$ realized by the injections. In an inclusion $S\subseteq Q_\lambda$, each edge of $S$ is retained ($\in P$), an *ordinary* requirement, or a *rescue target*. An ordinary requirement is an edge of the injections that must avoid the bank. A rescue target is an edge whose row's other injection edge $f$, its *trigger*, must belong to the bank. Let $O$ be the set of ordinary requirements and $F$ the set of triggers. These sets are determined by $\xi'$, the gates included, and have the following pathwise properties.

1. The $|F|+|O|\le|S|$ pairs in $F\cup O$ are pairwise vertex-disjoint.
2. The source block of every trigger has $R_i=\varnothing$. Indeed, a trigger is the edge selected by the row's category in a block whose gate $G_i$ was closed.
3. The column of an ordinary requirement is not covered by $P$, and its row is not owned.

**Lemma B.5** (conditional bank bound). Under 1–3, with $r=|F|$ and $k=|O|$,

$$
\mathbb P\bigl(F\subseteq T,\ O\cap T=\varnothing\ \bigm|\ P,\xi'\bigr)\le\pi_r(d)\,A_k(d-2r).\tag{B.3}
$$

If moreover $d+1=2n$, $2\le j\le n$ and $|S|\le j$, then $A_k(d-2r)\le q^k$ with $q=1-a$ as in Section 4.2. Hence the left side is at most $\pi_r(d)q^k$. <!-- end -->

*Proof.* By Lemma B.3(c), the left side is $\mathbb E[\mathbf 1_{\mathcal A}\prod_i\kappa_i(T;P)]$ for uniform $T$, where $\mathcal A=\{F\subseteq T,\ O\cap T=\varnothing\}$. We remove the factors one block at a time, treating the remaining product as a nonnegative weight. If $R_i=\varnothing$, then $\kappa_i\equiv1$. If $R_i\ne\varnothing$ and no ordinary requirement has its column in $C_i$, then $\tau_i$ fixes every endpoint of $F\cup O$, by 2 and because rows are not columns. Hence $\tau_i$ preserves $\mathcal A$ and the other factors, and the pairing argument removes $\kappa_i$ with equality.

Otherwise some $g=xc\in O$ has $c\in C_i$. By 3, $c$ is free, so $R_i=\{y\}$ with $P_i=\{yc'\}$. By 1, $g$ is the only requirement with a column in $C_i$. Let $W$ be the indicator of the remaining requirements times the remaining factors. $W$ is $\tau_i$-invariant and nonnegative, and

$$
\mathbb E[W\kappa_i\mathbf 1\{g\notin T\}]=\mathbb E[W]-\mathbb E[W\kappa_i\mathbf 1\{g\in T\}]\le\mathbb E[W\mathbf 1\{g\notin T\}].
$$

Here $\mathbb E[W\kappa_i]=\mathbb E[W]$ by pairing, and $\kappa_i=1+\mathbf 1\{yc'\in T\}\ge1$ on $\{g\in T\}$, as in Lemma B.4. After all blocks, the left side is at most $\mathbb P(\mathcal A)$ under the uniform bank, which is $\pi_r(d)A_k(d-2r)$ by (B.1).

For completeness, insert two new vertices into a uniform matching on $d-1$ vertices. Of the $d$ equally likely choices, one pairs the newcomers and the others split an old edge in either orientation. Deleting the newcomers inverts this construction. Avoidance of $t$ old disjoint pairs persists, and newly successful outcomes split the unique forbidden edge present. For $1\le t\le j-1$ this gives
$$
A_t(d)-A_t(d-2)=\frac{2t}{d(d-2)}A_{t-1}(d-4),\qquad
A_t(d-2)\ge\frac{d-3}{d-2}A_{t-1}(d-4).
$$
The second inequality follows by avoiding $t-1$ pairs and subtracting the cases containing the last pair, using the same monotonicity with two fewer vertices. Thus $A_t(d)\le(1+2t/(d(d-3)))A_t(d-2)$, also for $t=0$. Consequently
$$
A_{t+1}(d)=A_t(d)-A_t(d-2)/d\le(1-a)A_t(d).
$$
Iterating and using monotonicity gives $A_k(d-2r)\le A_k(d)\le q^k$. ∎

To obtain (7), condition on $P$ and the auxiliaries. The rescue uniforms contribute $\lambda$ for each trigger and the private clocks contribute their affine factors. Lemma B.5 bounds the bank contribution by $\pi_{|F|}(d)q^{|O|}$. By Lemma B.3(a) we may now average over $\xi'$ with its product law $w$. Each gate is an independent Bernoulli variable of parameter $3/4$. The row factor for a possible rescue is $x_e+\lambda z\,y_e$, where $y_e=1-G_{h(e)}$ and $h(e)$ is the block whose closed gate creates the trigger. A gate occurs in at most two factors. Replacing $z^r$ by $\pi_r(d)$ and using the tilted gate bound of Section 4.2 gives $K_j^\ast(\lambda)$. The norm bound and the average over injections give (7).

### B.4. Exact conditional bank mass

For Theorem 4.2 we retain the term dropped in the proof of Lemma B.5. Let $O_b$ consist of the ordinary requirements whose block contains one edge of $P$, and put $b=|O_b|$. With the same notation as in (B.3),
$$
\begin{aligned}
&\mathbb P(F\subseteq T,\ O\cap T=\varnothing\mid P,\xi')\\
&\quad=\sum_{U\subseteq O_b}(-1)^{|U|}\pi_{r+2|U|}(d)
 A_{k-|U|}(d-2r-4|U|)\\
&\quad=\pi_r(d)A_{k,b}(d-2r), 
\end{aligned}\tag{B.4}
$$
where $A_{k,b}(D)=\sum_\ell[z^\ell](1-z)^{k-b}(1-z-z^2)^b\pi_\ell(D)$.

Indeed, for $g=xc\in O_b$ write $P_i=\{yc'\}$. On $\{g\in T\}$ the density factor is exactly $1+\mathbf 1\{yc'\in T\}$. Pairing as in Lemma B.5 gives
$$
\mathbb E[W\kappa_i\mathbf 1\{g\notin T\}]
=\mathbb E[W\mathbf 1\{g\notin T\}]
-\mathbb E[W\mathbf 1\{g,yc'\in T\}].
$$
Choosing the second term for the requirements in $U$ forces two additional bank edges per choice. The remaining $k-|U|$ requirements must avoid the bank. Equation (B.1) gives the first sum in (B.4). Expanding by inclusion–exclusion gives the factor $1-z$ for an ordinary requirement in an empty block and $1-z-z^2$ for one in an occupied block. When $b=0$, (B.3) holds with equality.

### Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

### Use of artificial intelligence and computational tools

Certo Math 0.40.0 [3] checked the sign conditions in the reference computations. Certo Math 0.41.0 [3] checked the finite inequalities in the last two rows of Table 4. Lean 4 checked the proofs from the rescue law to both probability bounds. The accompanying Python programs use rational arithmetic to reproduce Figure 3 and check the two-block reserve. ChatGPT/Codex (OpenAI) and Claude (Anthropic) assisted with developing and checking the arguments, preparing the certificates, formalizing the results in Lean, and preparing the manuscript. ChatGPT/Codex also assisted with the weighted examples, the Spanish translation, and the editorial review. The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.

### Data and code availability

The [Lean sources and comparison statements](https://github.com/jtraverso/poisson-reserves-stability/tree/paper1-lean-r3-20261227) are available under the tag `paper1-lean-r3-20261227`. The companion includes the declaration index, the axiom report, the figure sources, the integer values used in Proposition 7.4, and the programs for Theorem 4.2 and Section 7. The proof of Theorem 4.2 is independent of the Python certificate.

## References

[1] J. Borcea, P. Brändén, and T. M. Liggett. Negative dependence and the geometry of polynomials. *Journal of the American Mathematical Society* **22**(2) (2009), 521–567. [DOI](https://doi.org/10.1090/S0894-0347-08-00618-8).

[2] P. Brändén and J. Huh. Lorentzian polynomials. *Annals of Mathematics* **192**(3) (2020), 821–891. [DOI](https://doi.org/10.4007/annals.2020.192.3.4).

[3] J. P. Traverso. *Certo Math*. PyPI, versions [0.40.0](https://pypi.org/project/certo-math/0.40.0/) and [0.41.0](https://pypi.org/project/certo-math/0.41.0/).

[4] C. Chekuri, J. Vondrák, and R. Zenklusen. Dependent randomized rounding via exchange properties of combinatorial structures. *Proceedings of FOCS 2010*, 575–584. [DOI](https://doi.org/10.1109/FOCS.2010.60).

[5] C. Chekuri, J. Vondrák, and R. Zenklusen. Submodular function maximization via the multilinear relaxation and contention resolution schemes. *SIAM Journal on Computing* **43**(6) (2014), 1831–1879. [DOI](https://doi.org/10.1137/110839655).

[6] R. Gandhi, S. Khuller, S. Parthasarathy, and A. Srinivasan. Dependent rounding and its applications to approximation algorithms. *Journal of the ACM* **53**(3) (2006), 324–360. [DOI](https://doi.org/10.1145/1147954.1147956).

[7] D. G. Harris. Dependent rounding with strong negative-correlation, and scheduling on unrelated machines to minimize completion time. *ACM Transactions on Algorithms* **22**(2) (2026), 1–24. Published online December 8, 2025. [DOI](https://doi.org/10.1145/3774415).

[8] O. J. Heilmann and E. H. Lieb. Theory of monomer-dimer systems. *Communications in Mathematical Physics* **25**(3) (1972), 190–232. [DOI](https://doi.org/10.1007/BF01877590).

[9] J. Kahn and P. M. Kayll. On the stochastic independence properties of hard-core distributions. *Combinatorica* **17**(3) (1997), 369–391. [DOI](https://doi.org/10.1007/BF01215919).

[10] T. M. Liggett. Ultra logconcave sequences and negative dependence. *Journal of Combinatorial Theory, Series A* **79**(2) (1997), 315–325. [DOI](https://doi.org/10.1006/jcta.1997.2790).

[11] The mathlib Community. The Lean mathematical library. *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381. [DOI](https://doi.org/10.1145/3372885.3373824).

[12] T. S. Motzkin and E. G. Straus. Maxima for graphs and a new proof of a theorem of Turán. *Canadian Journal of Mathematics* **17** (1965), 533–540. [DOI](https://doi.org/10.4153/CJM-1965-053-6).

[13] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. *Automated Deduction – CADE 28*, Lecture Notes in Computer Science **12699** (2021), 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).

[14] J. Naor, A. Srinivasan, and D. Wajc. Online dependent rounding schemes for bipartite matchings, with applications. *Proceedings of the 2025 Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, 3116–3154. [DOI](https://doi.org/10.1137/1.9781611978322.100).

[15] V. Nikiforov. An extension of Maclaurin's inequalities. [arXiv:math/0608199](https://arxiv.org/abs/math/0608199), revised 2013.

[16] P. Nuti and J. Vondrák. Towards an optimal contention resolution scheme for matchings. *Mathematical Programming* **210**(1–2) (2025), 761–792. [DOI](https://doi.org/10.1007/s10107-024-02178-w).

[17] A. Panconesi and A. Srinivasan. Randomized distributed edge coloring via an extension of the Chernoff–Hoeffding bounds. *SIAM Journal on Computing* **26**(2) (1997), 350–368. [DOI](https://doi.org/10.1137/S0097539793250767).

[18] R. Pemantle and Y. Peres. Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures. *Combinatorics, Probability and Computing* **23**(1) (2014), 140–160. [DOI](https://doi.org/10.1017/S0963548313000345).

[19] J. Pitman. Probabilistic bounds on the coefficients of polynomials with only real zeros. *Journal of Combinatorial Theory, Series A* **77**(2) (1997), 279–303. [DOI](https://doi.org/10.1006/jcta.1997.2747).

[20] T. Pollner, A. Saberi, and A. Wikum. Optimal rounding for two-stage bipartite matching. *Proceedings of the 2026 Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, 5886–5913. [DOI](https://doi.org/10.1137/1.9781611978971.209).

[21] J. P. Schmidt, A. Siegel, and A. Srinivasan. Chernoff–Hoeffding bounds for applications with limited independence. *SIAM Journal on Discrete Mathematics* **8**(2) (1995), 223–250. [DOI](https://doi.org/10.1137/S089548019223872X).

[22] J. P. Traverso Gianini. *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0, December 7, 2026; formal companion revised December 12, 2026. [DOI: 10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502).
