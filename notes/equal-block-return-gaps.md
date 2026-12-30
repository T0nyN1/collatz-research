# Return gaps for equal-length, equal-weight Collatz blocks

Research note, 2026-12-30 UTC. The lemma and finite experiments were recorded locally on 2026-12-13. This note states the local integer argument, a counterexample to dropping its hypothesis, and a uniform height bound for a word family.

Write $|w|$ for word length, $\mathrm{wt}(w)$ for odd-input count, and
$$
B(w)=\sum_{\substack{0\le i<|w|\\ w_i=1}}2^i3^{\,|\{h>i:w_h=1\}|}.
$$
The empty word has $B=0$. If $w$ is the actual parity word at $y$, then $2^{|w|}T^{|w|}(y)=3^{\mathrm{wt}(w)}y+B(w)$.

## An exact local bound

Fix $p,r\ge1$, $b,f\ge0$, and $b+f\le p$. Suppose the $r+2$ centers $y_i=T^{b+ip}(n)$ of a positive orbit have a common $b$-bit word $U$ just before each center and a common $f$-bit word $V$ just after each center, where the bit at the center belongs to $V$. Then the $r+1$ complete block words between centers are $w_i=Vm_iU$ with $m_i$ of length $p-b-f$. Suppose each $w_i$ has odd-input count $q$. Define
$$
P=2^p,\quad Q=3^q,\quad d=Q-P,\quad M=2^f3^{\mathrm{wt}(U)},\quad a_i=B(m_i).
$$
Take forward differences $\Delta v_i=v_{i+1}-v_i$, and put $c_j=\Delta^j a_0$ for $1\le j\le r$, $z_j=\Delta^j y_0/M$ for $1\le j\le r+1$. Then $z_j$ are integers and $Pz_{j+1}=d z_j+c_j$. In particular, if $y_1\ne y_0$ and every $c_j$ either vanishes or is indivisible by $d$, all $z_j$ are nonzero and $|y_1-y_0|\ge ML_1$, where
$$
L_{r+1}=1,\qquad L_j=\max\left(1,\left\lceil (P L_{j+1}-|c_j|)/|d|\right\rceil\right).
$$
Here $d\ne0$ since $p\ge1$.

The common outgoing word determines one residue class modulo $2^f$ by successive parity lifting. The common incoming word determines one class modulo $3^{\mathrm{wt}(U)}$ by reducing the affine formula for that word and inverting $2^b$. Hence each $y_i$ is in the same class modulo $M$. Concatenation of the three word pieces gives $B(w_i)=B_*+M a_i$ with constant $B_*$. Differencing the affine formula gives the recurrence. A first vanishing $z_{j+1}$ would require $c_j=-d z_j$, a nonzero multiple of $d$. The reverse triangle inequality and integrality then give the bound backwards from $j=r+1$.

For a fixed complete word one can replace the divisibility hypothesis by an exact check. With $H_j=\sum_{i=1}^j d^{j-i}P^{i-1}c_i$,
$$
P^jz_{j+1}=d^jz_1+H_j.
$$
Thus each order gives at most one forbidden value $z_1=-H_j/d^j$ for enforcing nonvanishing. All orders must be checked. Since $d$ is odd, one also obtains $z_1\equiv -H_r(d^r)^{-1}\pmod{P^r}$ and can directly bound the least nonzero absolute value in that class.

## A uniform height bound across varying words

Write $s=p-b-f$ and $k=q-\mathrm{wt}(U)-\mathrm{wt}(V)$. The possible middle offsets lie between $3^k-2^k$ and $2^{s-k}(3^k-2^k)$, by locating the $k$ odd positions as early or as late as possible. Let $E=(2^{s-k}-1)(3^k-2^k)$. Then $|c_j|\le2^{j-1}E$, by the positive and negative sums of the binomial coefficients in a forward difference. If $2^{r-1}E<|d|$, the hypotheses on all $c_j$ follow uniformly. Replacing $|c_j|$ by $2^{j-1}E$ in the backwards bound gives a shared lower bound on the gaps.

In particular there are infinitely many pairs $p,q$ and equal-weight families of realized words with $\exp(\Theta(p^2))$ different middle-word combinations, for which all combinations with some two distinct middle words have
$$
|y_1-y_0|\ge M(p/32)^{\lfloor p/8\rfloor}.
$$
To see this, choose infinitely many rational approximants $u/v$ to $\lambda=\log_2 3$ with $|v\lambda-u|<1/v$, and take $p=2u$, $q=2v$. Then eventually $|d|/P\le16/p$ and the factorization of $3^{2v}-2^{2u}$ yields $|d|\ge2^{p/2}$. Choose $s=\lfloor p/4\rfloor$, $k=\lfloor s/2\rfloor$, $r=\lfloor p/8\rfloor$, and any fixed boundaries of total length $p-s$ and weight $q-k$, feasible since $(q-k)/p\to1/\lambda-1/8\in(0,3/4)$. The error bound $2^{r-1}E\le2^{p(2+\lambda)/8}$ is eventually smaller than $|d|$ and $P/2$. Thus every backwards step multiplies the lower bound by at least $P/(2|d|)\ge p/32$. Different middle words guarantee $y_1\ne y_0$ by determinism. Each full binary word is realizable by successive parity lifting, and the number of middle combinations is $\binom{s}{k}^{r+1}$. The inequality $T(y)+1\le(3/2)(y+1)$ then gives $\log(n+1)\ge (p\log p)/8-O(p)$ for windows starting at clock zero. If the window starts at clock $h$, the height bound for the original start loses $h\log(3/2)$.

## An explicit failure and the extent of the experiment

At $n=129$, use $p=8,q=5,r=1$, $U=1,V=0$. The centers are $(194,188,182)$ and $M=6$. The middle words are $101011,011110$, giving $a_0=143$, $a_1=130$, $c_1=d=-13$, and $z_1=-1$. Thus $z_2=0$ by exact cancellation. Dropping the divisibility condition would incorrectly predict a gap of at least $114$ in a case with gap $6$.

Two implementations checked all positive starts through $10^6$ over six $(p,q)$ choices and four difference orders. The main scan had 27,483 eligible windows, zero violations of the lemma, and 25 violations of the strengthening that drops the divisibility condition. The counts concern windows, so one start can contribute more than once. These counts are finite evidence. The proof is the integer recurrence and nonvanishing argument above. No result forces a window from these families in a hypothetical counterexample orbit. Related parity-word geometry and cycle applications are discussed in [rStation working paper 114](https://rstation.ai/problems/collatz/papers/114) and [rStation working paper 259](https://rstation.ai/problems/collatz/papers/259). The full scope of prior work on this finite difference bound remains under review.
