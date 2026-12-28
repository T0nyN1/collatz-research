# Depth-11 weight-table certificate: specification

Internal audit, 2026-12-28. This document is self-contained: an independent checker can be
written from it alone. It does not refer to any program.

## 1. Notation

- `M = 3^11 = 177147`, `N = 3^12 = 531441`.
- The table is a function `w : {0, 1, ..., M-1} -> Z_{>=0}`. For any integer `y >= 0` write
  `w_y := w(y mod M)`.
- `[P]` is 1 if the statement P holds and 0 otherwise.

## 2. File format

File name: `weight_table_mod177147.txt`.

- Plain ASCII, no byte-order mark, no carriage returns.
- Exactly `M = 177147` lines. Every line, including the last, ends with a single line feed
  (byte 0x0A). There is nothing after the last line feed.
- Line number `i` (counting from 0, `0 <= i <= 177146`) consists of: the decimal
  representation of `i`, one space (byte 0x20), the decimal representation of `w(i)`.
  Decimal representations have no sign and no leading zeros (zero is written `0`).
  No other characters occur.
- Size 2,398,612 bytes. SHA-256:
  `bc36367e33047a10f9c32bdc3de4d1df1c4753ecbdc2f5ef55eebcedccf3ca7e`.

A checker should reject any file that deviates from this format.

## 3. Constants

All constants are exact integers or exact rationals.

| symbol | value | meaning |
|---|---|---|
| `s0` | `21/25` (= 0.84) | base exponent |
| `D` | `10^6` | common denominator |
| `A` | `558643` | `A/D` is a lower bound for `2^(-s0)` |
| `B` | `1405777` | `B/D` is a lower bound for `(3/2)^(s0)` |
| `R` | `1000484` | `R/D` is the certified growth factor |
| `W` | `2^32` | strict upper bound for the entries |
| `s*` | `4203/5000` (= 0.8406) | declared exponent; `s* - s0 = 3/5000` |

## 4. Conditions

The certificate is valid if and only if all of the following hold. Every comparison is
between integers and must be evaluated exactly (arbitrary-precision integers; no floating
point). With entries below `2^32` every product and sum in C4 is below `2^63`.

- **C1 (zero pattern).** For every `0 <= y < M`: `w(y) = 0` if and only if `y ≡ 0 (mod 3)`.
- **C2 (bound).** For every `0 <= y < M`: `w(y) < W = 2^32`.
- **C3 (rounding constants).**
  - `A^25 * 2^21 <= 10^150` (equivalently `A/D <= 2^(-21/25)`), and
  - `B^25 * 2^21 <= 3^21 * 10^150` (equivalently `B/D <= (3/2)^(21/25)`).
- **C4 (main inequality).** For every integer `y` with `0 <= y < N = 3^12`:

  ```
  R * w_y  <=  A * w_{2y}  +  [y ≡ 2 (mod 3)] * B * w_{(2y-1)/3}
  ```

  Here `w_y = w(y mod M)`, `w_{2y} = w((2y) mod M)`, and, when `y ≡ 2 (mod 3)`, the integer
  `x = (2y-1)/3` satisfies `0 < x < 2M` and `w_{(2y-1)/3} = w(x mod M)`. When `y` is not
  `≡ 2 (mod 3)` the second term is absent (it is not evaluated).
- **C5 (growth and exponent).**
  - `R > D` (growth factor greater than 1), and
  - `R^5000 > 2^3 * D^5000` (equivalently `R/D > 2^(s* - s0) = 2^(3/5000)`).

### Why the range `0 <= y < 3^12` suffices

C4 is meant to hold for every integer `y >= 0`. Both sides depend only on `y mod 3^12`:
`w_y` and `w_{2y}` depend on `y mod 3^11`; the indicator depends on `y mod 3`; and if
`y ≡ y' (mod 3^12)` with `y ≡ 2 (mod 3)`, then `(2y-1)/3 - (2y'-1)/3 = 2(y-y')/3` is divisible
by `3^11`. So C4 on `0 <= y < 3^12` implies C4 for all `y >= 0`.

Equivalently, for each residue `r` mod `M` the three integers `y = r, r + M, r + 2M` give the
three "lifts" `x = (2r-1)/3 + 2i*3^10`, `i = 0, 1, 2` (when `r ≡ 2 mod 3`), so C4 says
`R * w(r) <= A * w(2r mod M) + [r ≡ 2 (mod 3)] * B * min_i w(x_i mod M)`.

## 5. Reference values (for comparison; not part of the definition)

- C1, C2, C4: 0 violations. C3 and C5: true.
- Largest entry `4294967295 = 2^32 - 1` (attained only at `y = 54674`); smallest nonzero entry
  `24635553`.
- `w(1) = 159028093`, `w(2) = 284806544`, `w(177146) = 3174371271`.
- Tightest case of C4: `y ≡ 57670 (mod M)`, i.e. `y = 57670, 234817, 411964`. Here
  `y ≡ 1 (mod 3)`, `2y mod M = 115340`, `w(57670) = 27961274`, `w(115340) = 50076395`, and
  `A * 50076395 - R * 27961274 = 20275369 > 0`. The ratio
  `A*w_{2y} / (D*w_y) = 5594965506397/5592254800000 ≈ 1.000484725123` is the minimum over
  all `y` of `(right side)/(D * w_y)`; it is the exact growth factor of the table.
- `R` is the largest integer satisfying C4: with `R + 1 = 1000485` in its place, C4 fails for
  275,564 values of `y` in `[0, N)`.
- `A` and `B` are the largest integers satisfying C3 (`A + 1` and `B + 1` fail).
- The largest integer `m` with `R^10000 > 2^m * D^10000` is `m = 6`.

## 6. Mathematical meaning

The certificate is the depth-11 analogue of the depth-8 table in Appendix A of the report
(Lemmas A.1-A.3, Proposition A.4), with `T(2n) = n`, `T(2n+1) = 3n+2` on `N = {0,1,2,...}`.

**Claim.** If C1-C5 hold, then every function `F : N -> R` with `F(T(n)) = F(n)` for all
`n` and `sum_{n>=0} |F(n)| (n+1)^(-s*) < infinity` satisfies `F(n) = 0` for all `n >= 1`.

**Proof outline.**

1. (C3) For all `y >= 0`: `A/D <= 2^(-s0) <= ((y+1)/(2y+1))^(s0)` and `B/D <= (3/2)^(s0)`.
2. Put `v(y) = w_y |F(y)| (y+1)^(-s0)` and `Q(n) = sum_{y<n} v(y)`. Since `F(2y) = F(y)`, and,
   for `y = 3m+2`, `x = (2y-1)/3 = 2m+1` has `T(x) = y` and `x + 1 = (2/3)(y+1)`,
   multiplying C4 (valid for all `y >= 0`) by `|F(y)| (y+1)^(-s0) / D` and using step 1 and
   `w >= 0` gives `(R/D) v(y) <= v(2y) + [y ≡ 2 (mod 3)] v((2y-1)/3)`.
   Summing over `y < n` (the indices `2y` are distinct and even, the indices `2m+1` distinct
   and odd, all below `2n`) gives `Q(2n) >= (R/D) Q(n)`.
3. (C2) For `y < n`: `v(y) <= W n^(s*-s0) |F(y)| (y+1)^(-s*)`, so
   `Q(n) <= W n^(s*-s0) ||F||`, where `||F|| = sum_n |F(n)|(n+1)^(-s*)`.
4. If `F(n0) != 0` for some `n0 >= 1`, iterate `T` from `n0` until the first value `u` not
   divisible by 3. It exists and is `>= 1`: `T` maps positive integers to positive integers;
   an even multiple of 3 is halved; an odd `n = 2m+1` goes to `3m+2 ≡ 2 (mod 3)` (the
   report's Lemma 2.2(c), "Basic facts"). Since `F` is `T`-invariant, `F(u) = F(n0) != 0` and,
   by C1, `w_u > 0`, so `Q(u+1) > 0`. Steps 2-3 give
   `(R/D)^j Q(u+1) <= Q(2^j (u+1)) <= W (u+1)^(s*-s0) 2^(j(s*-s0)) ||F||` for all `j`,
   which is impossible by C5 (`R/D > 2^(s*-s0)`).

For every `s <= s*` the same conclusion follows, because `(n+1)^(-s*) <= (n+1)^(-s)`.
Only the direction "`w(y) > 0` when `3` does not divide `y`" of C1 is used in step 4; the
other direction is forced by C4 and `R > A`, and is checked for completeness.

## 7. Suggested negative controls

A checker should report failure for each of these modified inputs:

- increase the entry `w(57670)` by 0.1% (rounded up): C4 fails (three values of `y`);
- set `w(1) = 0`: C1 fails; set `w(3) = 1`: C1 fails;
- set `w(2) = 2^32`: C2 fails;
- use `R + 1`, `A + 1` or `B + 1` in place of `R`, `A`, `B`: C4, resp. C3, fails;
- change the index on one line, or remove the final line feed: format check fails.
