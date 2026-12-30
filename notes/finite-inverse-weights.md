# Finite inverse weights and peak certificates for Collatz

Research note, 2026-12-30 UTC. The results below concern the shortcut map $T$ and the odd-to-odd map $U$. The final criterion is conditional. The separate internal Lean project was replayed and audited through `PeakWitness` and `BitBound`. This note gives mathematical proofs and does not include that project's Lean sources or its imported predecessor-density library.

## The least inverse weight

Let $O=\{u>0:\gcd(u,6)=1\}$, $Uz=(3z+1)/2^{v_2(3z+1)}$, and $b_z=3z/(3z+1)$. Write $x\to u$ for a forward visit under $U$, including clock zero. For roots in $O$ this agrees with reachability under $T$. All sums below are over distinct vertices. Set
$$
p_0(u)=1/u,\qquad p_{n+1}(u)=\max\left(\frac1u,\sum_{\substack{z\in O,\ z\le n+1\\Uz=u}}b_zp_n(z)\right),\qquad s(u)=\sup_n p_n(u).
$$
Then $s$ is finite everywhere and is the pointwise least nonnegative solution to
$$
s(u)\ge1/u,\qquad s(u)\ge\sum_{z\in V}b_zs(z)
$$
for every finite set $V\subseteq\{z\in O:Uz=u\}$. The sequence $p_n$ is increasing by induction. Thus finite subsets pass to the limit, and comparison with any solution holds by induction in $n$.

There is a common constant $C_0$ such that every finite reachability antichain $F\subset O$ satisfies $\sum_{z\in F}1/z\le C_0$. This reciprocal bound already follows from Valbuena's uniform lower bound $c/u$ for the lower density of the predecessor set of each fixed root $u$, since the sets of predecessors of incomparable roots are disjoint. The internal Lean proof uses a common bounded finite measure constructed using bounded seeds and the predecessor-density development of Lech Mazur. We credit both sources. [Valbuena, fixed source revision](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/blob/9ccf356cb887f6862feb6d40215995dc133e0254/paper/tao-basin-densities.tex), [Mazur, formalization](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/).

For a nonperiodic root, expanding the recursion down to its chosen terminal vertices gives $p_n(u)\le\sum_{z\in F}1/z$ for an antichain $F$ of predecessors of $u$. Dropping factors $b_z\le1$ gives the inequality. If two chosen terminal vertices lie in different incoming branches, neither can reach the other. Otherwise the orbit could visit two distinct immediate predecessors of the same root, forcing a positive return to that root. The same proof applies recursively. For an antichain of nonperiodic roots, the resulting antichains of terminals can be joined, so their total $s$-weight is at most $C_0$. At a periodic root, separate its unique incoming edge on the cycle. The sum from off-cycle children is at most $C_0$ by the nonperiodic antichain bound. If $\beta$ is the largest $b_z$ on this finite cycle, the maximum of $p_{n+1}$ on the cycle is at most $\max(1,C_0)+\beta\max p_n$ there. Since $\beta<1$, this also gives finiteness at periodic roots.

## Finitely many roots generate each high nonperiodic layer

For every $0<d\le5/21$ there is a finite antichain $E_d\subseteq\{s>d\}$ of nonperiodic roots, with $d|E_d|\le C_0$, such that a nonperiodic $u\in O$ has $s(u)>d$ exactly when some $x\in E_d$ reaches $u$. A nonperiodic point may later enter a cycle.

First, for any $\varepsilon>0$, every nonperiodic $u$ without a source $x<N$ in $O$ has $s(u)\le\varepsilon$ for some $N$ common to all such $u$. Put $\delta=\varepsilon/2$ and take an antichain $E$ within $\delta$ of the supremum of reciprocal sums over finite antichains with all individual reciprocals at most $\delta$. This supremum is finite by $C_0$. Choose $N>\max(E\cup\{1/\delta\})$. The terminal antichain $F$ for $p_n(u)$ consists of sources $x\ge N$. No member of $E$ can reach a member of $F$. If some $f\in F$ reaches $e\in E$, then $u$ reaches $e$ by comparing the two visits on the orbit of $f$. There can be at most one such $e$, and it weighs at most $\delta$. Replacing it by all of $F$ bounds the sum on $F$ by $2\delta$. Take the supremum over $n$.

The inequality
$$
(3z+1)s(Uz)\ge3zs(z)+5/21
$$
gives strict forward propagation of $s>d$. Indeed, the other actual predecessors of $u=Uz$ with valuation above $e=v_2(3z+1)$ contribute at least $5/21$ after multiplication by $3z+1$. Their valuations are the positive $f$ for which $2^fu\bmod9$ is $4$ or $7$. The two eligible classes modulo six are separated alternately by gaps two and four. Even in the smaller case, the other predecessors with $f>e$ contribute at least $3(2^{-4}+2^{-6})/(1-2^{-6})=5/21$, using $s(w)\ge1/w$. Now apply the small-source bound with $\varepsilon=d$, take the first high nonperiodic point along each of the finitely many source orbits, and keep a minimal subcover. It is an antichain by forward propagation, and its $s$-weight is at most $C_0$. This argument gives no effective stopping test for finding the entire antichain.

## High points have a finite peak witness

Define $r(u)=u\bmod3$, $q_n(u)=p_n(u)-r(u)/(32u)$, $Q(u)=s(u)-r(u)/(32u)$, and $D(u)=q_{27u+5}(u)$. A turn is a point $v$ with $Uv\le v$ and some $z\le v$ in $O$ satisfying $Uz=v$. Call $v$ visible from $u$ if $v\ge u$, $v=u$ or $v$ is a turn, and $U^t v=u$ for some $0\le t<v$ whose input vertices are all at most $v$.

For every fixed $0<d\le5/21$, for all sufficiently large $u\in O$,
$$
Q(u)>d\quad\Longleftrightarrow\quad \exists v\ \text{visible from }u,\ D(v)>d .
$$
In particular, $s(u)\to0$ if and only if $D(u)\to0$. A maximum on any periodic orbit has $D>5/21$.

For the local estimate, write $u=Uz$ and $e=v_2(3z+1)$. A second predecessor $w$ and auxiliary integer $g$ are given by the following table.

| Condition | $w$ | $g$ |
| --- | --- | --- |
| $e\le4$, $r(z)=1$ | $4z+1$ | $24$ |
| $e\le2$, $r(z)=2$ | $16z+5$ | $6$ |
| $3\le e\le4$, $r(z)=2$ | $(z-1)/4$ | $384$ |
| $e\ge5$ | $(2^fu-1)/3$ | $6\cdot2^e$ |

In the last row take $f=2,1,2,3,4,1$ for $u\bmod9=1,2,4,5,7,8$, respectively. In every row $w\in O$, $Uw=u$, $w\ne z$, $w\le16z+5$, $8+2^e r(u)\le3r(z)+g$, and $g(3w+1)\le96(3z+1)$. These inequalities follow by substitution and the two possible residues of $z$ modulo three. Keeping the two incoming terms gives
$$
(3z+1)q_{n+1}(Uz)\ge3zq_n(z)+1/4\qquad(n+1\ge16z+5).
$$
The limit also holds for $Q$. Along a segment with all inputs at most $H$, the positive part of the deficit below $1/4$ contracts by at least the factor $(1+1/(3H))^{-1}$ at each step. By Bernoulli's inequality and $(4/3)^{11}>21$, if its endpoint $y$ has $q_{27H+5}(y)\le5/21$, the segment has length less than $11H$ and $q_{27H+5}(y)\ge q_{16H+5}(x)$ at its start $x$. For a segment of length at least $11H$, apply the contraction to the last $11H$ steps to obtain the contradiction. For a shorter segment, use monotonicity in the layer.

The limit inequality proves the forward transmission from a visible witness to $u$. For the converse at a nonperiodic $u$, use the small-source bound with $\varepsilon=d$ and consider the first $Q>d$ on each of the finitely many eligible source orbits. For each such first point choose a finite layer at which it already exceeds $d$. For $u$ beyond all these points and layers, take the maximum $v$ on the segment from its first high point to $u$. If $D(v)\le d$, the bounded segment estimate with $H=v$ contradicts the finite witness at the first point. If $v>u$, this maximum has both an incoming and an outgoing edge within the height bound and is a turn. The segment from $v$ to first $u$ has fewer than $v$ steps. For periodic $u$, start at a cycle maximum and iterate at least $11v$ steps ending there. This gives $D(v)>5/21$, and that maximum is visible from $u$. Taking the witness equivalence on tails gives the claimed equivalence of the two limits.

## Exact integer computation and the remaining upper bounds

The recursion can be evaluated without rational arithmetic. With $A_n(u)=4^n u p_n(u)$, one has
$$
A_0(u)=1,\qquad A_{n+1}(u)=\max\left(4^{n+1},\sum_{\substack{z\in O,\ z\le n+1\\Uz=u}}\frac{12u A_n(z)}{3z+1}\right),\qquad A_n(u)\le8^n .
$$
Every displayed summand is an integer. More generally, $2^k\mid A_n(u)$ whenever $2^k\le u$ and $k\le2n$. For an incoming valuation $e$, $2^{e+k}\le3z+1\le4z$. In the induction at layer $n+1$, if $e+k>2$ then $2^{e+k-2}\le z\le n+1$, which gives $e+k-2\le n$. Apply the induction hypothesis at $z$ and then multiply by $12$ before dividing by $2^e$. The case $e+k\le2$ follows from $4\mid12$. Each contribution coefficient is $3/2^e$, and actual predecessor valuations are at least two apart, so their sum is at most $2$. This gives the bit bound.

**Conditional implication.** It would suffice to establish both of the following.

1. There is $M$ such that every $u\in O$ below $M$ reaches $1$, and $D(v)\le5/21$ for every turn $v\ge M$.
2. For every $\varepsilon>0$ there are arbitrarily large integers $N$ such that $D(u)<\varepsilon$ for every $N\le u<3N/2$ with an actual incoming edge from some $z<N$.

For any start $x\in O$, choose such $N>x$ and $\varepsilon\le\min(15/(16x),5/21)$. The first exit to $u\ge N$ must have $u<3N/2$. The bounded segment estimate with $H=u$ would force $D(u)\ge15/(16x)$, a contradiction. The resulting bounded orbit enters a cycle whose maximum is a turn and has $D>5/21$, so it lies below $M$ and reaches $1$. Every positive shortcut orbit enters $O$. Both uniform upper bounds remain open. For example the existence of a finite certificate at each fixed $u$ supplies no uniform bound as the root moves.

## Summability of losses over the entire graph

The finite measures behind the antichain argument also give
$$
\sum_{u\in O}\frac{s(u)}{3u+1}
\ \le\ 928+C_0+\frac{928}{3}\,8C_0
$$
for a common constant $C_0$ chosen large enough. This is the verified conclusion of the project's internal module `DeptB.CycleCost`.

For a finite nonperiodic set $S$ and a common shortcut clock $j$, a single source can reach at most $|T^j(S)|+j$ members of $S$. Two visited members with identical images at time $j$ force that image to be periodic. The visited members having reached a cycle within $j$ steps lie in the last $j$ positions before the source's first cycle visit. Fix recursion depth $n$ and choose one finite measure of total mass at most $C_0$ whose predecessor mass is at least $1/u$ for each root $u\in O$ at most $\max(S\cup\{n\})$. For example, the simultaneous lower-density bounds on this finite list give such a measure by a common sufficiently large cutoff and a uniform weight on the source interval. Terminal leaves for $p_n(u)$ have disjoint predecessor sets inside the predecessor set of $u$. Their reciprocals are covered by that measure, which therefore covers $p_n(u)$. Summing over sources using the multiplicity bound and passing to the limit proves $\sum_{u\in S}s(u)\le C_0(|T^j(S)|+j)$.

The exact parity moment on $[0,2^m)$ is $\sum_{x<2^m}(3/2)^{o_m(x)}=(5/2)^m$. It follows by the two-to-one extension of parity words. For $m=5d$, starts with $o_m(x)\le3d$ have $T^m(x)<2\cdot27^d$ by the affine formula, while there are at most $29^d$ starts above that odd count since $(5/2)^5<29(3/2)^3$. In particular the full image has at most $3\cdot29^d$ elements. The resulting nonperiodic $s$-mass below $32^d$ is at most $8C_0\cdot29^d$. There are at most $3\cdot29^d$ periodic points below $32^d$, since $T^m$ is injective on periodic points. Dividing the estimates on slabs $[32^k,32^{k+1})$ by $32^k$ and summing gives $\sum_{u\ \mathrm{periodic}}1/u\le928$ and $\sum_{u\in O\ \mathrm{nonperiodic}}s(u)/u\le(928/3)\,8C_0$.

On any finite set of complete $U$-cycles, sum $p_n\le p_{n+1}$ and use the defining recursion with the maximum bounded by the sum of its arguments. Enlarging the cyclic terms to include any omitted cycle edges only weakens the resulting bound. Move those cyclic terms to the left, leaving $(1-b_u)p_n(u)$ per cyclic vertex. The nonperiodic incoming vertices form an antichain because their next odd vertex is already on a cycle. They contribute at most $C_0$ in total, and the $1/u$ terms contribute at most $928$. Taking $n\to\infty$ and enlarging the finite set of cycles gives the periodic part of the loss bound. Add the nonperiodic estimate. The weighted sum is compatible with a spatially sparse forward orbit whose weights stay above a positive constant.

For prior work on fixed-root inverse cut weights and stronger asymptotic interval compression, see [Collatz rStation working paper 321](https://rstation.ai/problems/collatz/papers/321) and [rStation working paper 28, v3](https://rstation.ai/problems/collatz/papers/28).
