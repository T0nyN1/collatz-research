import Mathlib.Tactic
namespace Coverage.Sep

noncomputable def P (x : ℝ) : ℝ := 8*(x-2)^3*(3-x)^5*(x-4)^2/x^5

set_option maxHeartbeats 1200000 in
private theorem patch0 (x : ℝ) (ha : 8 ≤ 4*x) (hb : 4*x ≤ 9) :
    P x ≤ 1/576 := by
  have hx : 0 < x := by linarith
  have h1 : 0 ≤ 4*x-8 := by linarith
  have h2 : 0 ≤ 9-4*x := by linarith
  have h : 0 ≤ 1048576*(x^5-(4608)*(x-2)^3*(3-x)^5*(x-4)^2) := by
    rw [show 1048576*(x^5-(4608)*(x-2)^3*(3-x)^5*(x-4)^2) =
      33554432 * (4*x-8)^0 * (9-4*x)^10 +
      356515840 * (4*x-8)^1 * (9-4*x)^9 +
      1703936000 * (4*x-8)^2 * (9-4*x)^8 +
      4522115072 * (4*x-8)^3 * (9-4*x)^7 +
      7298523136 * (4*x-8)^4 * (9-4*x)^6 +
      7494026240 * (4*x-8)^5 * (9-4*x)^5 +
      4965626880 * (4*x-8)^6 * (9-4*x)^4 +
      2097653760 * (4*x-8)^7 * (9-4*x)^3 +
      542951424 * (4*x-8)^8 * (9-4*x)^2 +
      79875072 * (4*x-8)^9 * (9-4*x)^1 +
      5598720 * (4*x-8)^10 * (9-4*x)^0 by ring]
    positivity
  unfold P
  field_simp
  linarith only [h]

set_option maxHeartbeats 1200000 in
private theorem patch1 (x : ℝ) (ha : 27 ≤ 12*x) (hb : 12*x ≤ 28) :
    P x ≤ 1/576 := by
  have hx : 0 < x := by linarith
  have h1 : 0 ≤ 12*x-27 := by linarith
  have h2 : 0 ≤ 28-12*x := by linarith
  have h : 0 ≤ 61917364224*(x^5-(4608)*(x-2)^3*(3-x)^5*(x-4)^2) := by
    rw [show 61917364224*(x^5-(4608)*(x-2)^3*(3-x)^5*(x-4)^2) =
      330598817280 * (12*x-27)^0 * (28-12*x)^10 +
      2835803188224 * (12*x-27)^1 * (28-12*x)^9 +
      11144037169152 * (12*x-27)^2 * (28-12*x)^8 +
      26827753900032 * (12*x-27)^3 * (28-12*x)^7 +
      44507170206720 * (12*x-27)^4 * (28-12*x)^6 +
      53726190769152 * (12*x-27)^5 * (28-12*x)^5 +
      47798687305728 * (12*x-27)^6 * (28-12*x)^4 +
      30635168661504 * (12*x-27)^7 * (28-12*x)^3 +
      13329506893824 * (12*x-27)^8 * (28-12*x)^2 +
      3502103592960 * (12*x-27)^9 * (28-12*x)^1 +
      417019723776 * (12*x-27)^10 * (28-12*x)^0 by ring]
    positivity
  unfold P
  field_simp
  linarith only [h]

set_option maxHeartbeats 1200000 in
private theorem patch2 (x : ℝ) (ha : 7 ≤ 3*x) (hb : 3*x ≤ 9) :
    P x ≤ 1/576 := by
  have hx : 0 < x := by linarith
  have h1 : 0 ≤ 3*x-7 := by linarith
  have h2 : 0 ≤ 9-3*x := by linarith
  have h : 0 ≤ 60466176*(x^5-(4608)*(x-2)^3*(3-x)^5*(x-4)^2) := by
    rw [show 60466176*(x^5-(4608)*(x-2)^3*(3-x)^5*(x-4)^2) =
      397701 * (3*x-7)^0 * (9-3*x)^10 +
      9074160 * (3*x-7)^1 * (9-3*x)^9 +
      98955351 * (3*x-7)^2 * (9-3*x)^8 +
      496839744 * (3*x-7)^3 * (9-3*x)^7 +
      1292637042 * (3*x-7)^4 * (9-3*x)^6 +
      1936029600 * (3*x-7)^5 * (9-3*x)^5 +
      1861596270 * (3*x-7)^6 * (9-3*x)^4 +
      1203024960 * (3*x-7)^7 * (9-3*x)^3 +
      509297625 * (3*x-7)^8 * (9-3*x)^2 +
      127545840 * (3*x-7)^9 * (9-3*x)^1 +
      14348907 * (3*x-7)^10 * (9-3*x)^0 by ring]
    positivity
  unfold P
  field_simp
  linarith only [h]

set_option maxHeartbeats 1200000 in
private theorem patch3 (x : ℝ) (ha : 12 ≤ 4*x) (hb : 4*x ≤ 15) :
    -P x ≤ 1/576 := by
  have hx : 0 < x := by linarith
  have h1 : 0 ≤ 4*x-12 := by linarith
  have h2 : 0 ≤ 15-4*x := by linarith
  have h : 0 ≤ 61917364224*(x^5-(-4608)*(x-2)^3*(3-x)^5*(x-4)^2) := by
    rw [show 61917364224*(x^5-(-4608)*(x-2)^3*(3-x)^5*(x-4)^2) =
      254803968 * (4*x-12)^0 * (15-4*x)^10 +
      2866544640 * (4*x-12)^1 * (15-4*x)^9 +
      14491975680 * (4*x-12)^2 * (15-4*x)^8 +
      43356487680 * (4*x-12)^3 * (15-4*x)^7 +
      85005987840 * (4*x-12)^4 * (15-4*x)^6 +
      112979930112 * (4*x-12)^5 * (15-4*x)^5 +
      99664432128 * (4*x-12)^6 * (15-4*x)^4 +
      54128424960 * (4*x-12)^7 * (15-4*x)^3 +
      16515975168 * (4*x-12)^8 * (15-4*x)^2 +
      3267412992 * (4*x-12)^9 * (15-4*x)^1 +
      393527808 * (4*x-12)^10 * (15-4*x)^0 by ring]
    positivity
  unfold P
  field_simp
  linarith only [h]

set_option maxHeartbeats 1200000 in
private theorem patch4 (x : ℝ) (ha : 15 ≤ 4*x) (hb : 4*x ≤ 16) :
    -P x ≤ 1/576 := by
  have hx : 0 < x := by linarith
  have h1 : 0 ≤ 4*x-15 := by linarith
  have h2 : 0 ≤ 16-4*x := by linarith
  have h : 0 ≤ 1048576*(x^5-(-4608)*(x-2)^3*(3-x)^5*(x-4)^2) := by
    rw [show 1048576*(x^5-(-4608)*(x-2)^3*(3-x)^5*(x-4)^2) =
      393527808 * (4*x-15)^0 * (16-4*x)^10 +
      4157899776 * (4*x-15)^1 * (16-4*x)^9 +
      20247681024 * (4*x-15)^2 * (16-4*x)^8 +
      59801720832 * (4*x-15)^3 * (16-4*x)^7 +
      118193433600 * (4*x-15)^4 * (16-4*x)^6 +
      162306423808 * (4*x-15)^5 * (16-4*x)^5 +
      155535884288 * (4*x-15)^6 * (16-4*x)^4 +
      101700861952 * (4*x-15)^7 * (16-4*x)^3 +
      42924507136 * (4*x-15)^8 * (16-4*x)^2 +
      10401873920 * (4*x-15)^9 * (16-4*x)^1 +
      1073741824 * (4*x-15)^10 * (16-4*x)^0 by ring]
    positivity
  unfold P
  field_simp
  linarith only [h]


theorem peak {x : ℝ} (ha : 2 ≤ x) (hb : x ≤ 4) : |P x| ≤ 1/576 := by
  rcases le_total x 3 with hc|hc
  · have hp : 0 ≤ P x := by
      have h1 : 0 ≤ x-2 := by linarith
      have h2 : 0 ≤ 3-x := by linarith
      unfold P;positivity
    rw [abs_of_nonneg hp]
    by_cases hu : 4*x ≤ 9
    · exact patch0 x (by linarith) hu
    by_cases hv : 12*x ≤ 28
    · exact patch1 x (by linarith) hv
    exact patch2 x (by linarith) (by linarith)
  · have hp : P x ≤ 0 := by
      have h1 : 0 ≤ x-2 := by linarith
      have h2 : 0 ≤ x-3 := by linarith
      have h : 0 ≤ 8*(x-2)^3*(x-3)^5*(x-4)^2/x^5 := by positivity
      rw [show P x= -(8*(x-2)^3*(x-3)^5*(x-4)^2/x^5) by unfold P;ring]
      exact neg_nonpos.mpr h
    rw [abs_of_nonpos hp]
    by_cases hu : 4*x ≤ 15
    · exact patch3 x (by linarith) hu
    exact patch4 x (by linarith) (by linarith)
end Coverage.Sep
