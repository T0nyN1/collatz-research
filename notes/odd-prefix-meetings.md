# Bounded-cost meetings along a Collatz odd prefix

December 2026

Let $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Write $F_i=T^i$ with $F_0$ the identity. Write $o_t(a)$ for the number of odd inputs at times $0,\ldots,t-1$ starting from $a$. The two orbits in a meeting have independent clocks.

## One cut suffices at a fixed odd-step budget

Let $y>0$ and suppose its first $d$ inputs are odd, where $d=0$ is allowed. Given $K\ge 0$, put

$$
j=\min\!\left(d,\left\lfloor\frac{\max(0,3K-6)}2\right\rfloor\right).
$$

For **each** $0<a<y$, the following are equivalent.

1. For some $0\le i\le d$ and some $t\ge 0$, $F_t(a)=F_i(y)$ and $o_t(a)\le i+K$.
2. For some $t\ge 0$, $F_t(a)=F_d(y)$ and $o_t(a)\le d+K$.
3. For some $0\le u<j+2K$, $F_u(a)=F_j(y)$ and $o_u(a)\le j+K$.

In particular, a finite inverse search at a **single** point determines all starts below $y$ that can meet anywhere in the prefix within the odd-step budget. Its maximum search depth depends only on $d$ and $K$. The number of inverse paths can still grow with the depth. For $y=31$ and $d=5$, the search finds no start at $K=1$ and finds $a=27$ at $K=2$, with $F_3(27)=F_0(31)=31$.

### Proof

Extending the prefix of the incoming orbit along the common tail gives 1 $\Rightarrow$ 2, adding $d-i$ odd inputs. Each of 2 and 3 implies 1. We prove 1 $\Rightarrow$ 3.

For a meeting as in 1, put $q=o_t(a)$ and $k=q-i$. Under one odd step the shifted height $n+1$ grows by a factor $3/2$. Under a positive even step it grows by a factor at most $2/3$. Since $a+1<y+1$ and $F_i(y)+1=(y+1)(3/2)^i$, we have

$$
(y+1)(3/2)^i\le (a+1)(3/2)^{2q-t} < (y+1)(3/2)^{2q-t}.
$$

Thus $t<i+2k$. Also $q\le t$, so $k>0$. When the two most recent inputs are both odd, injectivity of the odd branch allows us to cancel the last step from both clocks. The difference $k$ is unchanged. Continue until the reference clock is zero or the last step on the incoming orbit is even. Reuse $i,t$ for the resulting clocks. When $i=0$, we already have $i\le j$.

Suppose $i>0$. The last incoming step is then even, so its input is $2F_i(y)$. In the first $t-1$ steps, choose a suffix containing exactly $i$ odd inputs. Write its length as $s=i+e-1$ with $e\ge1$, and its starting clock as $v=t-1-s$. Let $A=F_v(a)$. Then $o_v(a)=k$. Define $b=(y+1)/2^i$ and $D=2^e(y+1)-A$. The general inequality

$$
3^i(A+1)\le 2^s(F_s(A)+1)
   =2^s(2\cdot3^i b-1)
$$

shows $D>0$. Consider the map $G(D)=D/2$ for even $D$ and $G(D)=(3D-1)/2$ for odd $D$. Initially $A+D=2^s(2b)$. For the next $s$ steps the two states have the same parity because their sum remains divisible by the corresponding remaining power of two. At each matched step the sum is divided by 2 on even steps and multiplied by $3/2$ on odd steps. It follows that

$$
F_s(A)+G^s(D)=2\cdot3^i b,\qquad G^s(D)=2.
$$

The $G$-orbit has $i$ odd steps. It stays at least 2 because 0 and 1 are fixed under $G$. At each odd input, which is at least 3, its growth factor is at least $4/3$. Consequently,

$$
D\,4^i\le 2^e\,3^i,\qquad 2\le D\le 2^e.
$$

In particular $A\ge 2^e y$. The first $v$ incoming steps give $2^k(A+1)\le 3^k(a+1)$, since the even steps do not increase the shifted height. Hence $2^{k+e}<3^k$. Combining this with the bound on $D$ gives $2^{2i+k+1}<3^{i+k}$. Raising to the fifth power and using $3^5<2^8$ yields $2i+5<3k$. Since the original budget gives $k\le K$, we obtain $i\le j$.

Now extend both paths along their common tail for $j-i$ steps. The new incoming clock is less than $j+2k\le j+2K$, and the new odd count is $j+k\le j+K$. The start remains $a$, as required.

## An exact meeting boundary at 524287

Put $M=524287$. For every start $0<a<M$ and all incoming times $t\ge0$, there is no meeting $F_t(a)=F_i(M)$ with $0\le i\le20$. A meeting at time 21 of the reference orbit is

$$
F_{43}(459759)=F_{21}(524287)=871696100.
$$

The value $F_{20}(M)$ is 581130733. Any meeting at or before reference time 20 can be extended to a visit to this value. To show that no start below $M$ visits it, consider a hypothetical visit with the smallest time among all starts below $M$. A step staying below $M$ would give a shorter visit. Otherwise its first step crosses $M$. That step must be odd and has the form $2b+1\mapsto3b+2$, with $174762\le b<262143$.

For each of these 87,381 crossing starts, the supplied certificate checks by exact integer iteration that the orbit returns below $M$ within 170 further steps without visiting 581130733. A visit after the return would again give a shorter one from below $M$. This excludes all incoming times. The positive meeting is checked by direct iteration.

## Reproduction and scope

Run the [reference checker](../supplement/odd_prefix/check.py) with Python 3. It reproduces the boundary certificate and compares finite inverse search against a forward search for each smaller start on 3,584 small inputs. It takes no external data. The proofs above establish the quantifiers beyond those finite tests. The corresponding Lean declarations used in the project are `Descent.Anchor.burn_bound` and `Descent.Anchor.protect_nine`. This note ships with a Python checker and a mathematical proof. The public Lean projects elsewhere in this repository cover the two earlier preprints.

## Prior work

The shifted-height estimates and the analysis of visitors to a long odd run have close precedents. Paper 230 uses these estimates and signed inverse branches to constrain visitors to a prescribed post-rise site. The first statement above concerns the entire odd prefix and preserves the feasible set separately for each smaller source at one explicit cut. Paper 178 studies the same earliest-meeting convention, with unrestricted incoming time, through density estimates and explicit families. The second result gives an exact boundary for one specified integer and a finite certificate whose exclusion covers every incoming time. Angeltveit's preprint uses path merging and inverse tests in a finite verification algorithm. [Which smaller sources can visit a long Collatz rise?](https://rstation.ai/problems/collatz/papers/230) · [The first meeting with a smaller Collatz orbit](https://rstation.ai/problems/collatz/papers/178) · [An improved algorithm for checking the Collatz Conjecture, §2](https://arxiv.org/html/2602.10466v1#S2)

These results concern finite prefixes and their incoming orbits. The existence of a smaller source on an arbitrary trajectory remains open.
