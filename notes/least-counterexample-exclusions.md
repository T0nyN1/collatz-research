# Residue exclusions for minimal contacts of a hypothetical least Collatz counterexample

Research note, 2026-12-30 UTC. Use the shortcut map $T(2u)=u$, $T(2u+1)=3u+2$, its iterates $F_i=T^i$ with $F_0$ the identity, and the odd-input count $o_i(y)$ over clocks $0,\ldots,i-1$. Write $a\sim b$ when $F_i(a)=F_j(b)$ for some independently chosen $i,j\ge0$. Throughout, $x$ is a hypothetical least positive integer whose orbit never reaches $1$. A kernel-checked finite computation ([`LowCheck`](../lean/paper2_cycle_spans/Coverage/LowCheck.lean)) shows that every start below $196608$ reaches $1$, so $x\ge196608$.

This note continues the clock cuts in [Reductions and obstructions](reductions-and-obstructions.md). Two kinds of contact are used.

- An *$H$-contact* is a triple $(v,g,t)$ with $F_t(g)=1$ and either $9v+2\sim x$ and $g=v$, or $v\sim x$ and $g=9v+2$. For an integer $\delta\ge0$ its price is $p_\delta(v,g,t)=o_t(g)+\delta\,\mathbf 1_{g\ne v}$. An *OddMin* for $\delta$ is an $H$-contact minimizing $(p_\delta,t,v)$ lexicographically among all $H$-contacts. One exists for every $\delta$.
- An *adjacent contact* is a triple $(b,g,t)$ with $F_t(g)=1$ and either $b\sim x$ and $g=b-1$, or $b-1\sim x$ and $g=b$. A *minimum adjacent contact* minimizes $(o_t(g),t,b)$ lexicographically among all adjacent contacts.

In both cases $t$ is any time with $F_t(g)=1$. The end $g$ is the good end and the other end is the bad end.

**Verification.** The four results are Lean-checked in the internal project. That project passed a fresh kernel replay, and its per-declaration axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`. Its Lean sources are not in this repository. The import closure of the modules involved does not contain the [formalization of Mazur's predecessor-density theorem](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), and none of the results is conditional on it.

All four arguments use one exchange principle. Suppose each end of a contact meets the corresponding end of a candidate pair, with separate clocks, at a value above $2$. The candidate's bad end then lies in the class of $x$. Its good end reaches $1$ along the common tail: after its first visit to $1$ a good orbit takes only the values $1$ and $2$, so a meeting value above $2$ occurs before the hitting time. If the candidate's good arm uses fewer odd inputs, or the same number and fewer clocks, minimality fails.

## 1. A residue class excluded at every weight

Status: Lean-checked in the internal project.

**Statement.** For every $\delta\ge0$, every OddMin $(v,g,t)$ for $\delta$ satisfies $v\not\equiv385\pmod{512}$. The internal Lean declaration is `CDescent.Center.center_ban`.

**Proof idea.** Write $v=385+512k$, $q=61+81k$, $y=27q-1$ and $z=3q+1$. If $F_i(a)=c$ and $o_i(a)=p$, then $F_i(a+2^im)=c+3^pm$ with the same odd count. This reduces the table below to base computations at $k=0$.

| Parameter $w$ | Clock | Values at $9w+2$ and $w$ | Odd inputs |
| --- | --- | --- | --- |
| $v$ | $9$ | $3y+2,\ z$ | $6,\ 5$ |
| $48v+16$ | $13$ | $y,\ z$ | $4,\ 4$ |
| $3v+1$ | $9$ | $9y+8,\ z$ | $6,\ 4$ |

Either alternative low end meets $v$ at $z>2$ with one odd input fewer. For the high ends, let $r\ge0$ be the least time with $E=F_r(y)$ even. All three high arms stay odd for the next $r$ clocks and arrive at $3E+2$, $E$ and $9E+8$. If $E\equiv2\pmod4$, the arms from $9v+2$ and $9(48v+16)+2$ meet two clocks later at $(3E+2)/4$. The second arm uses one more odd input there, so it saves one net. If $E\equiv0\pmod4$, the arms from $9v+2$ and $9(3v+1)+2$ meet two clocks later at $(9E+8)/4$, and the second uses one odd input fewer. In each case one alternative pair saves an odd input on both arms. Orientation is kept, so the price drops by one whichever end is good and for every $\delta$.

**What remains.** For $\delta\le2$ the summary in [Reductions and obstructions](reductions-and-obstructions.md) gives an OddMin with $4\mid v$ or $v\bmod16\in\{1,5,13\}$. With this exclusion, some OddMin has $4\mid v$, or $v\bmod16\in\{5,13\}$, or $v\equiv1\pmod{16}$ and $v\not\equiv385\pmod{512}$. None of these classes is excluded.

## 2. A phase-penalized minimum with parameter divisible by four

Status: Lean-checked in the internal project.

**Statement.** For $\delta\ge0$ rank $H$-contacts by $\Phi_\delta(v,g,t)=(p_\delta(v,g,t),\ 2t+11\cdot\mathbf 1_{4\nmid v},\ v)$ lexicographically, and call a minimizer a PhaseMin. A PhaseMin exists for every $\delta$.

1. If $\delta\le2$, every PhaseMin has $4\mid v$.
2. For any $\delta$, let $(v,g,t)$ be a PhaseMin and $(w,y,j)$ an OddMin. Then $p_\delta(v,g,t)=p_\delta(w,y,j)$ and $j\le t\le j+5$. If $4\mid w$, then $t=j$ and $v=w$.
3. Let $\delta\le2$ and let a PhaseMin $(w,y,t)$ have $w\equiv40\pmod{64}$. Write $w=32v+8$. Some OddMin has parameter $v$ and time $t-5$, and $v\bmod16\in\{1,5,13\}$. Hence $w\bmod512\in\{40,168,424\}$ and $w\not\equiv12328\pmod{16384}$.

The internal Lean declarations are `CDescent.Phase.phase_four`, `CDescent.Phase.phase_window`, `CDescent.Phase.phase_project` (the OddMin in part 3) and `CDescent.Phase.phase_center` (the congruences in part 3).

**Proof idea.** For odd $v$ put $w=32v+8$. Then $F_1(v)=F_6(w)$ and $F_1(9v+2)=F_6(9w+2)$, with one odd input on each side of each equation. The base cases are $F_1(1)=F_6(40)=2$ and $F_1(11)=F_6(362)=17$. The lifting rule of Section 1 adds the same amount to both sides when $v=1+2k$. So every $H$-contact with odd $v$ yields the $H$-contact $(w,y',t+5)$ with the same orientation and price, and its middle coordinate is $2t+10<2t+11$. A PhaseMin with $4\nmid v$ already carries the maximal penalty $11$. Every competitor of equal price then has time at least $t$, with equality only for a parameter at least $v$ that is also not divisible by four. So such a PhaseMin is an OddMin. The internal lemmas `Coverage.Direct.odd_two` and `Coverage.Direct.odd_ten` exclude $v\equiv2\pmod4$ for every OddMin with $\delta\le2$, and the shift excludes odd $v$. Part 2 compares the two minimality conditions, using that the penalty is $0$ or $11$. For part 3, reverse the shift. The common value one step after $v$ or $9v+2$ is above $2$, so cutting five clocks gives an $H$-contact for $v$ at time $t-5$ with the same price. Part 2 and the forward shift show that it is an OddMin, so the summary in [Reductions and obstructions](reductions-and-obstructions.md) applies to its parameter. The last congruence is Section 1 transported through $w=32v+8$.

**What remains.** No strict descent is known from a PhaseMin with $4\mid v$. The penalty moves odd parameters to multiples of four. It does not remove the residual classes of Section 1.

## 3. From $H$-contacts to adjacent contacts

Status: Lean-checked in the internal project.

**Statement.** Let $(v,g,t)$ be an $H$-contact.

1. There is an adjacent contact with upper end $8v+1$, time $t+3$ and good-end odd count $p_2(v,g,t)$. Its good end is $8v$ if $g=v$ and $8v+1$ if $g=9v+2$.
2. If $v$ is odd, there is an adjacent contact with upper end $6v+2$, time $t+1$ and good-end odd count $p_2(v,g,t)-1$. Its good end is $6v+2$ if $g=v$ and $6v+1$ if $g=9v+2$.

Hence a minimum adjacent contact exists, and its odd count is at most the price of an OddMin for $\delta=2$. If a minimum adjacent contact $(b,g,t)$ has $b=8v+1$, then some OddMin for $\delta=2$ has parameter $v$, time $t-3$ and price $o_t(g)$, and $4\mid v$. The internal Lean declarations are `Descent.Near.embed`, `Descent.Near.odd_swap`, `Descent.Near.seed`, `Descent.Near.project` and `Descent.Near.odd_block`.

**Proof idea.** Part 1 uses $F_3(8v+1)=9v+2$ with two odd inputs and $F_3(8v)=v$ with none. The two extra odd inputs on the $H$-side match the weight $\delta=2$. Part 2 uses $F_1(6v+1)=9v+2$ with one odd input, and $F_2(6v+2)=F_1(v)$ with no odd input on the left and one on the right. When $v$ is the good end, $F_1(v)>2$. In both orientations the good end saves one odd input. For the last statement, cutting three clocks from $8v+1$ and $8v$ gives an $H$-contact of price $o_t(g)$. An $H$-contact with a smaller key would give, by part 1, an adjacent contact with a smaller key. The class $v\equiv2\pmod4$ is excluded by the OddMin lemmas cited in Section 2, and odd $v$ by part 2.

**What remains.** The comparison between the two minima is an inequality. Which gap between the adjacent odd count and the $\delta=2$ price occurs is not determined.

## 4. Shape of a minimum adjacent contact without assuming $J<L$

Status: Lean-checked in the internal project.

**Statement.** Every minimum adjacent contact $(b,g,t)$ has $b\ge196608$ and satisfies one of the following.

- $b\equiv1\pmod{32}$.
- $b=2^sd$ with $s\ge2$, $d$ odd and $3^sd\equiv3\pmod4$.

In the second case the inputs of $b-1$ at clocks $0,\ldots,s-1$ are odd, and its least even iterate $F_s(b-1)=3^sd-1$ is $\equiv2\pmod4$. The internal Lean declarations are `Descent.Near.large` (the bound $b\ge196608$), `Descent.Near.shape`, `Descent.Near.split24` and `Descent.Near.fold`.

**Proof idea.** Each excluded case yields a cheaper adjacent contact with the same orientation, or forces $b\sim b-1$.

- $b=4n+2$. Then $F_2(b)=3n+2$ and $F_2(b-1)=3n+1$, each after one odd input. The pair $(3n+1,3n+2)$ saves one odd input on both arms.
- $b=4n+3$. Then $F_2(b)=F_1(6n+5)$ and $F_2(b-1)=F_1(6n+4)$, with odd counts $2,1$ and $1,0$. The pair $(6n+4,6n+5)$ saves one odd input on both arms.
- $b\equiv5\pmod8$. Then $F_3(b)=F_3(b-1)$, so $b\sim b-1$ and $x$ would reach $1$.
- $b\equiv1\pmod8$. Section 3 gives $b=8v+1$ with $4\mid v$.
- $4\mid b$ and $3^sd\equiv1\pmod4$. Then $F_{s+2}(b-1)=F_{s+1}(b/2-1)=(3^sd-1)/4>2$ with $s$ odd inputs on each side, and $F_1(b)=b/2$ with none. The pair $(b/2-1,b/2)$ keeps the odd count on both arms and saves one clock.

**What remains.** Neither class is excluded. The reduction under $J<L$ in the earlier note gives further restrictions on the earliest adjacent contact, such as $d\equiv3\pmod6$. That is a different minimum, and those restrictions do not transfer to this one.

## Prior work

The parity-word lifting $F_i(a+2^im)=F_i(a)+3^{o_i(a)}m$ used throughout is classical. Related published starting points for restrictions on a least counterexample are [Angeltveit, §2](https://arxiv.org/html/2602.10466v1#S2) and [rStation working paper 450, v1](https://rstation.ai/problems/collatz/papers/450/v1), as cited in [Reductions and obstructions](reductions-and-obstructions.md). A dedicated literature comparison for the four results above has not been made.

## Scope

None of these results proves the Collatz conjecture. They restrict actual contacts of a hypothetical least start whose orbit never reaches $1$, which would come from a nontrivial cycle or a divergent orbit. The residual cases are an OddMin for $\delta\le2$ with $4\mid v$, $v\bmod16\in\{5,13\}$, or $v\equiv1\pmod{16}$ and $v\not\equiv385\pmod{512}$; a PhaseMin for $\delta\le2$ with $4\mid v$; and a minimum adjacent contact with $b=8v+1$ and $4\mid v$, or with $b=2^sd$, $s\ge2$, $d$ odd and $3^sd\equiv3\pmod4$. A proof by descent would need, in every residual class, a transfer to another actual contact with a strictly smaller key. Such a transfer has to keep a good end with a genuine hitting time and both meeting clocks.
