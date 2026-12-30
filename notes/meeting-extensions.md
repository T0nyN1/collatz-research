# Further results on bounded-cost Collatz meetings

December 2026. We use the shortcut map $T$, write $F_i=T^i$, and count odd inputs $o_i$ over $[0,i)$. See the [first note](odd-prefix-meetings.md) for the pure odd-prefix cutoff and an example of an exact first meeting. The two clocks in each meeting below are independent.

## 1. A finite test for an arbitrary reference prefix

Fix $0<a<y$, a prefix length $s\ge0$ and an extra odd-step budget $K\ge0$. Set $p=o_s(y)$ and $\ell=s-p$. A meeting of $a$ somewhere in the prefix, with excess odd count at most $K$, exists if and only if there is an incoming time

$$
t<p+2K+2\ell,\qquad F_t(a)=F_s(y),\qquad o_t(a)\le p+K.
$$

Here the excess at a meeting $F_i(y)=F_u(a)$ means $o_u(a)-o_i(y)$, which can be negative. Thus the test preserves the set of individual smaller starts. The bound can grow with the reference prefix length. The [pure odd-prefix theorem](odd-prefix-meetings.md) gives a stronger cutoff for its special case.

**Proof.** Extend both prefixes from the meeting to reference time $s$. The excess stays the same. Write $q=o_t(a)$ and $E=t-q$ for the resulting incoming odd and even counts. The shifted value $n+1$ is multiplied by $3/2$ on an odd step. On a positive even step its multiplier lies in $[1/2,2/3]$. The two paths to the endpoint therefore give

$$
(3/2)^p2^{-\ell}(y+1)
\le F_s(y)+1 = F_t(a)+1
\le (3/2)^{q-E}(a+1).
$$

Since $a<y$ and $2\le(3/2)^2$, we obtain $p-2\ell<q-E$, hence $t<2q-p+2\ell\le p+2K+2\ell$. The converse takes the meeting at reference time $s$. This is the statement of the project Lean declaration `Descent.Anchor.span_bound`.

## 2. An infinite family with two exact minima

For every integer $u\ge0$, let

$$
Y=6382+19683u,\qquad a_*=5311+16384u .
$$

Then $F_{14}(a_*)=Y$ and $o_{14}(a_*)=9$. For all $0<a<Y$ and every $t\ge0$ with $F_t(a)=Y$, **both** $t\ge14$ and $o_t(a)\ge9$ hold. The same path attains both minima. This is the statement of `Descent.C2.affine_best`.

**Proof using a finite inverse certificate.** For the upper bounds, take the 14-step orbit of 5311. Shifting its input by $2^{14}u$ preserves the first 14 parities and shifts the endpoint by $3^9u$.

For the lower bounds use the inverse tree of $B+Qu$ with $B=6382$ and $Q=19683$. Each node is affine, say $b+cu$. At internal nodes, verify $3\mid c$. Then an odd predecessor exists uniformly across the family precisely when $b\equiv2\pmod 3$. Its coefficients are $((2b-1)/3,2c/3)$. The even predecessor is $(2b,2c)$. Enumerate **all** such nodes through depth 13. The certificate checks $b\ge B$ and $c\ge Q$ at every node, so no smaller start occurs at time at most 13.

On each depth-13 leaf, let $f=8$ minus the number of odd inverse steps on the path to that leaf. The certificate checks $f\ge0$ and the two inequalities

$$
2^f(b+1)\ge3^f(B+1),\qquad 2^f c\ge3^f Q .
$$

From any $a<Y$, any forward segment using at most $f$ odd steps ends at a value $v$ with $v+1\le(3/2)^f(a+1)<(3/2)^f(Y+1)$. It cannot meet that leaf. This excludes a path using at most eight odd inputs even when its total length exceeds 13. The verifier checks 256 affine nodes, including 69 leaves, and the path of 5311. [Run the exact integer verifier](../supplement/odd_prefix/extended.py).

## 3. A residue obstruction and a mixed-prefix reduction

The following are checked statements from the project's internal Lean development. They narrow the search in precisely the stated regimes.

- **Residue obstruction.** If the first $d$ inputs from $y$ are odd and $y$ is 0 or 1 modulo $3^p$, then every meeting $F_t(a)=F_i(y)$ with $0<a<y$ and $0\le i\le d$ satisfies $o_t(a)>i+p$. This is `Descent.Anchor.whole_toll`. The obstruction allows all incoming clocks and $d=0$. Lower bounds on extra odd departures for other endpoint families appear in [Ternary depth and source costs in Collatz inverse certificates](https://rstation.ai/problems/collatz/papers/65) and [Which smaller sources can visit a long Collatz rise?](https://rstation.ai/problems/collatz/papers/230).
- **Mixed-prefix reduction.** Write $y+1=2^{D+\ell}c$ with $c>0$, $s=D+\ell+L$, and $o_s(y)=D+L$. Assume $3K+6\ell\le D+3$. Put $Z=3^Dc$, $Y=F_s(y)$, $y_h=2^{D+h}c-1$ and $B_h=3^hZ-1$. For each $0<a<y$, an affordable meeting in the prefix exists if and only if for some $0\le h\le L$,
  $$
  (F_L(B_h),\,h+o_L(B_h))=(Y,L),
  \qquad
  \exists t:\ F_t(a)=F_D(y_h)\ \land\ o_t(a)\le D+K .
  $$
  This is `Descent.Anchor.alias_same`. It reduces the problem to at most $L+1$ pure-odd-prefix tests. The prior paper 230, §2, also reduces a long initial rise followed by a tail to compatible crests, using a different cut and parameter bound. Treat the overlap as prior work when citing this variant. [Prior crest reduction](https://rstation.ai/problems/collatz/papers/230#S2)

The exact tests decide what happens under a specified finite budget. A guaranteed successful budget for every hypothetical least counterexample remains an open step. The scripts and proof above cover sections 1–2. The internal Lean source and dependency tree for section 3 are outside this snapshot.
