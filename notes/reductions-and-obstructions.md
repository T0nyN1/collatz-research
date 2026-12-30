# Collatz reductions, exact clock restrictions, and a stability obstruction

Research note, 2026-12-30 UTC. Use the shortcut map $T$, its iterates $F_i=T^i$, and the odd-input count $o_i(x)$ over clocks $0,\ldots,i-1$. Write $a\sim b$ when $F_i(a)=F_j(b)$ for some independently chosen $i,j\ge0$.

## A meeting criterion for eventual repetition

**Equivalent reformulation, with a public Lean proof.** Every positive orbit repeats if and only if for every $x>0$ there exist $a,i,j\ge0$ such that
$$
F_i(x)=F_j(a),\qquad \frac{3^{o_j(a)}}{2^j}>\frac{3^{o_i(x)}}{2^i}.
$$
The meeting forces $a>0$. The witness is allowed to use $a=x$. Together with exclusion of nontrivial positive cycles, the criterion is equivalent to the Collatz conjecture. A repeated segment contributes a multiplier strictly below one, so the earlier visit at the same start can defeat the longer prefix. For the converse, the formal argument selects a maximal relative multiplier in the component of a hypothetical nonrepeating orbit. [Statement and proof](../lean/paper2_cycle_spans/Coverage/RayRoot.lean), [selection lemma](../lean/paper2_cycle_spans/Coverage/SelectRay.lean).

The standard decomposition into cycle exclusion and eventual repetition is classical. The content recorded here is the strict relative multiplier criterion. Existence of its witness for all positive starts remains open.

## Clock cuts for a hypothetical least counterexample

Suppose $x$ is the least positive start whose orbit never reaches $1$. Let $H(v)=(9v+2,v)$. Call an unordered pair a *contact at time* $t$ if one end is in the class of $x$ under $\sim$ and the other reaches $1$ at time $t$. The $H$-contacts exist, and their minimum time is denoted by $L$. [Lean construction of the minimum](../lean/paper2_cycle_spans/Coverage/MeterSeed.lean).

- **An actual adjacent entrance.** The least counterexample must have $x\equiv3\pmod4$. Then $F_1(2x)=x$ and $F_3(2x-1)=(3x-1)/4$ lies strictly between zero and $x$. Thus $(2x-1,2x)$ is an adjacent contact at time $3+t$, where $t$ is a real hitting time from $(3x-1)/4$ to $1$. The congruence follows from oddness and $F_2(x)\ge x$ by minimality. The expression for $F_3(2x-1)$ is direct.
- **Strict clock restrictions.** Let $(b-1,b)$, $b\ge2$, be an adjacent contact at time $t$. If $12\nmid b$, then $t\ge L$. If also $b-1$ is even, $t\ge L+3$. Equality $t=L$ in the $12\nmid b$ case requires $b\equiv4\pmod{12}$. The class $b\equiv6\pmod{12}$ has $t\ge L+1$. [Lean proof](../lean/paper2_cycle_spans/Coverage/BorderTwelve.lean), [class six modulo twelve](../lean/paper2_cycle_spans/Coverage/BorderSix.lean).
- **A reduction for a hypothetical shorter contact.** If some adjacent contact has $t<L$, then at the earliest adjacent contact time $J\le t$ a pair can be chosen as $(2^s d-1,2^s d)$ with $s\ge2$, $d\equiv3\pmod6$, and $3^s d-1\equiv2\pmod4$. Further, $d\not\equiv23\pmod{32}$, $3^s d\not\equiv43\pmod{256}$, and if $s=2$ then $2^{263}\nmid d+1$. [Lean proof](../lean/paper2_cycle_spans/Coverage/RecutStop.lean), [earliest-contact definition](../lean/paper2_cycle_spans/Coverage/RecutStart.lean).
- **An actual lexicographic minimum.** For each fixed $\delta\in\{0,1,2\}$, minimize $(o_t(g)+\delta\,\mathbf 1_{g\ne v},t,v)$ over actual $H$-contacts with good end $g$. There is a minimizer with $4\mid v$ or $v\bmod16\in\{1,5,13\}$. The internal Lean declarations are `Coverage.Direct.OddMin` and `Coverage.Direct.odd_summary`. The time coordinate here belongs to this odd-price minimum. $L$ above minimizes time alone.

The adjacent entrance supplies a finite time. Establishing $J<L$ for every hypothetical $x$ and exhausting the residual parameters in any shorter contact are open steps. For a direct well-founded descent, the missing input is a transfer valid in every residual class: it must preserve an actual contact, including the hitting time of its good end and its separate meeting clocks, and strictly decrease a rank of that witness. A transformation preserving only the high end gives no such transfer. Related published starting points are [Angeltveit, §2](https://arxiv.org/html/2602.10466v1#S2) and [rStation working paper 450, v1](https://rstation.ai/problems/collatz/papers/450/v1).

## A single exceptional site can sustain positive variance

**Obstruction.** Given $M$, there are an odd $a>M$ and a Boolean function $f$ on positive integers with $f(1)=0$, $f(n)=0$ for $1\le n\le M$, and $f(2n)=f(n)$ for all $n$. The exception set of $f(Tn)=f(n)$ is exactly $\{a\}$. There is a constant $c>0$ for which the variance of $f$ on $[1,N]$ is at least $c$ for all sufficiently large $N$.

Take the infinite family $a_j=(2^{4+6j}-1)/3$, $j\ge0$. Its members are odd, exceed $1$, and are relatively prime to three since $2^{4+6j}\equiv7\pmod9$. Their orbits enter the powers of two in one step, so any orbit can visit at most one member. Choose $a>M$ outside the finitely many members visited by starts at most $M$ or by $1$, and set $f(n)=\mathbf 1_{\{\exists i\ge0:F_i(n)=a\}}$. Removing the first step preserves the indicator except at $a$. Doubling preserves it since the new first value is even. The predecessor sets of $a$ and another family member are disjoint and each has positive lower density by Mazur's predecessor-density theorem. Hence the proportion $p_N$ where $f=1$ and the proportion $1-p_N$ each stay above some positive constant. Their product is the variance. The seed construction and deduction are verified in the internal Lean module `DeptA.Moments`. [Mazur's predecessor-density formalization](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/).

As another consequence of the density theorem, a real label preserved by $T$ with $f(x)\ne f(1)$ has a uniform positive quadratic discrepancy $\frac1N\sum_{n=1}^N(f(n)-b)^2$ for all real $b$ and sufficiently large $N$. Apply density to the predecessors of an odd unit on the orbit of $x$ and to the predecessors of $1$, then use $(f(x)-b)^2+(f(1)-b)^2\ge(f(x)-f(1))^2/2$. This follows from the known density input. The one-site example shows that arbitrary finite pinning together with one late exception is insufficient for a uniform conclusion of small variance. It lives entirely in the basin of $1$ wherever $f=1$.

## A finite counting condition that would suffice

For integers $d\ge1,t\ge0$ set $X=d2^t$. Let $R(X,t)$ consist of $1\le n\le X$ satisfying both conditions.

1. There is no $r\le X$ with $F_r(n)=1$ and $F_i(n)\le X$ for every $0\le i\le r$.
2. $F_i(n)\le X$ for every $0\le i\le t$.

**Conditional implication.** If for every $d_0,K$ there are $d\ge\max(1,d_0)$ and $t$ with $2^t\ge K$ and $d|R(X,t)|<2\cdot2^t$, then every positive orbit reaches $1$. This is the implication in the internal Lean declaration `DeptA.Peak.corrected_suffices`.

For the counting bound, take uniformly distributed $n$ in $[0,2^t)$. Its first $t$ shortcut parities are independent fair bits. Indeed each parity word of length $j$ identifies one residue class modulo $2^j$, and adding $2^j$ changes the next parity because the affine slope of that prefix is $3^{o_j}/2^j$. Thus $G_j=3^{o_j(n)}/2^j$ is a positive martingale. The affine expansion gives $F_j(n)\le G_j(n+2^j)$ by bounding its normalized offsets by $\sum_{i=0}^{j-1}2^i$. Therefore a prefix that exceeds $X$ by time $t$ must have $G_j>d/2$ for some $j\le t$. The finite martingale maximal bound, obtained by stopping at the first crossing, gives at most $2\cdot2^t/d$ such starts.

If a counterexample exists, its orbit contains an odd unit $a$ whose predecessors have lower density bounded below. Choose $c>0$ and $K$ so their count in $[0,2^t)$ is at least $c2^t$ when $2^t\ge K$. Such starts cannot satisfy the bounded hitting condition, so each belongs to the residual or the counted escaping prefix set. For all sufficiently large $d$ this forces $d|R(X,t)|\ge(dc-2)2^t\ge2\cdot 2^t$. This contradicts the proposed finite counting condition. A single successful test at a fixed pair $(d,t)$ does not supply the required quantifiers. The counting condition itself remains open.
