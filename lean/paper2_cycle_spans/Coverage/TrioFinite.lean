import Coverage.SidLarge

namespace Coverage.RayAttack.Large
open Coverage.Direct Coverage.Shade Finset Real
set_option autoImplicit false
noncomputable section

/-- Integer part of each summand, indexed from 1 through N. -/
def low (S d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => low S d n + S / ((n+1)*d^(n+1))

theorem floor_term (S d i : ℕ) (hd : 0<d) :
    ((S/((i+1)*d^(i+1)):ℕ):ℝ) ≤ (S:ℝ)*((1/(d:ℝ))^(i+1)/(i+1)) ∧
    (S:ℝ)*((1/(d:ℝ))^(i+1)/(i+1)) ≤ ((S/((i+1)*d^(i+1)):ℕ):ℝ)+1 := by
  let D := (i+1)*d^(i+1)
  have hD : 0<D := by unfold D;positivity
  have hR : 0<(D:ℝ) := by exact_mod_cast hD
  have he : (S:ℝ)*((1/(d:ℝ))^(i+1)/(i+1))=(S:ℝ)/(D:ℝ) := by
    unfold D
    rw [one_div_pow]
    push_cast
    field_simp
  rw [he,le_div_iff₀ hR,div_le_iff₀ hR]
  change (((S/D:ℕ):ℝ)*D ≤ (S:ℝ)) ∧ (S:ℝ) ≤ (((S/D:ℕ):ℝ)+1)*D
  constructor
  · exact_mod_cast Nat.div_mul_le_self S D
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ S hD).le

theorem floor_sum {S d : ℕ} (hd : 0<d) (N : ℕ) :
    (low S d N:ℝ) ≤ S*(∑ i ∈ range N, (1/(d:ℝ))^(i+1)/(i+1)) ∧
    (S:ℝ)*(∑ i ∈ range N, (1/(d:ℝ))^(i+1)/(i+1)) ≤ (low S d N:ℝ)+N := by
  induction N with
  | zero => simp [low]
  | succ n ih =>
    rw [low,Nat.cast_add,sum_range_succ,mul_add,Nat.cast_succ]
    obtain ⟨ha,hb⟩ := floor_term S d n hd
    exact ⟨add_le_add ih.1 ha, (add_le_add ih.2 hb).trans_eq (by ring)⟩

def Near (S L N : ℕ) (w : ℝ) := (L:ℝ) ≤ S*w+1 ∧ (S:ℝ)*w ≤ (L:ℝ)+N+1

/-- The omitted terms cost at most one further unit at scale S. -/
theorem log_window {S d N : ℕ} (hd : 2≤d) (hs : S≤d^N) :
    Near S (low S d N) N (-log (1-1/(d:ℝ))) := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  have hp : (0:ℝ)<d := by linarith
  have hq : (0:ℝ)<1/(d:ℝ) := by positivity
  have hx : |(1:ℝ)/d|<1 := by
    rw [abs_of_pos hq,div_lt_iff₀ hp];linarith
  have ha := Real.abs_log_sub_add_sum_range_le hx N
  rw [abs_of_pos hq] at ha hx
  have hu : (S:ℝ)*((1/(d:ℝ))^(N+1)/(1-1/d)) ≤ 1 := by
    have hh : 0<(1:ℝ)-1/d := by linarith
    calc
      _ ≤ (d:ℝ)^N*((1/(d:ℝ))^(N+1)/(1-1/d)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ = 1/((d:ℝ)-1) := by
        rw [one_div_pow,pow_succ]
        have hm : 0<(d:ℝ)-1 := by linarith
        field_simp
      _ ≤ 1 := by rw [div_le_iff₀ (by linarith : 0<(d:ℝ)-1)];linarith
  have hv := (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) S)).trans hu
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S),←abs_mul,abs_le] at hv
  obtain ⟨h₁,h₂⟩ := floor_sum (S:=S) (show 0<d by omega) N
  unfold Near
  constructor
  · linarith only [h₁,hv.2]
  · linarith only [h₂,hv.1]

def scale : ℕ := 10^1120
def low2 : ℕ := low scale 2 3800
def low3 : ℕ := low scale 3 2500

theorem windows :
    Near scale low2 3800 (log 2) ∧ Near scale low3 2500 (log 3-log 2) := by
  have h₂ := log_window (S:=scale) (d:=2) (N:=3800) (by decide) (by decide +kernel)
  have h₃ := log_window (S:=scale) (d:=3) (N:=2500) (by decide) (by decide +kernel)
  rw [show (1:ℝ)-1/(↑(2:ℕ))=1/2 by norm_num,log_div (by norm_num) (by norm_num),log_one,zero_sub,neg_neg] at h₂
  rw [show (1:ℝ)-1/(↑(3:ℕ))=2/3 by norm_num,log_div (by norm_num) (by norm_num),neg_sub] at h₃
  exact ⟨h₂,h₃⟩


/-- Bound both signs by integer inequalities before substituting the
large numerals for the endpoints of the logarithm windows. -/
theorem delta_bound {S A B a b C Q R : ℕ}
    (hs : 0<S) (h₂ : Near S A a (log 2)) (h₃ : Near S B b (log 3-log 2))
    (hp : C*(R*(A+a+1)+Q) ≤ S+C*Q*B)
    (hn : C*(Q*(B+b+1)+R) ≤ S+C*R*A) :
    (C:ℝ)*|Sep.delta (Q+R) Q|≤1 := by
  have hp' : (C:ℝ)*(R*((A:ℝ)+a+1)+Q) ≤ S+(C:ℝ)*Q*B := by exact_mod_cast hp
  have hn' : (C:ℝ)*(Q*((B:ℝ)+b+1)+R) ≤ S+(C:ℝ)*R*A := by exact_mod_cast hn
  have hq : 0≤(C:ℝ)*Q := by positivity
  have hr : 0≤(C:ℝ)*R := by positivity
  have hs' : 0<(S:ℝ) := by exact_mod_cast hs
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) C),←abs_mul,abs_le,Sep.delta,Nat.cast_add]
  constructor
  · apply le_of_mul_le_mul_left _ hs'
    linarith only [hn',mul_le_mul_of_nonneg_left h₂.1 hr,mul_le_mul_of_nonneg_left h₃.2 hq]
  · apply le_of_mul_le_mul_left _ hs'
    linarith only [hp',mul_le_mul_of_nonneg_left h₂.2 hr,mul_le_mul_of_nonneg_left h₃.1 hq]

/-- The comparison slope is (Q+R)/Q. The interval is [m,k]. -/
def Certificate (m k Q R : ℕ) : Prop :=
    Q.Coprime (Q+R) ∧ k<Q ∧ 3*Q*72000000<m^2 ∧
    3*Q*(R*(low2+3800+1)+Q) ≤ scale+3*Q*Q*low3 ∧
    3*Q*(Q*(low3+2500+1)+R) ≤ scale+3*Q*R*low2

theorem interval {m k Q R p q : ℕ} (c : Certificate m k Q R)
    (hh : 0<Sep.delta p q) (hu : (q:ℝ)^2*Sep.delta p q<72000000)
    (hp : 0<q) (hm : m≤q) : k<q := by
  obtain ⟨hc,hk,ht,hu₁,hu₂⟩ := c
  have he := delta_bound (by decide +kernel : 0<scale) windows.1 windows.2 hu₁ hu₂
  have hf := arc_det hc hk (by omega : 0<3*Q) (by omega) he
  have hd : (q:ℝ)^2*Sep.delta p q ≤ ((72000000:ℕ):ℝ) := by simpa using hu.le
  exact arc_barrier hf hp hm ht hh hd

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 5000

theorem cert1 : Certificate (10^27) (10^44)
    252466599014583305866715048411999465710443694
    147683493108136035548027489690873238034548403 := by
  unfold Certificate
  decide +kernel

theorem cert2 : Certificate (10^44) (10^78)
    12730012495035883615493327159911358958730856082256461511242534001418489062193159
    7446579943307755270206477100829379138800536462271671084752272339385329296309609 := by
  unfold Certificate
  decide +kernel

theorem cert3 : Certificate (10^78) (10^146)
    482658688000400869699878414422724776802861772538358268104853350808952994307778525406706235633159278256164848997606477337361381371859867479364641109
    282337233127506790125655788039136622537007588320138049028100895094784243183841933401995033411593335241245691313168098800152009623611252377815262486 := by
  unfold Certificate
  decide +kernel

theorem cert4 : Certificate (10^146) (10^282)
    4242991847555169823473514933033796993039114817709627676623167957355088739836694621288611084932372476799879263200616642880814235532201364887671564513138775915261402465816266471479145295937469306217017111724360681577135179837175681785651226300874716681310279424769124748152714838338533
    2481991121685350826585857075806264266828231976119111143865700410033410237775877455670543322829789127322138874282146087572607170879365215549962552688214497295673472003272186733647114031861044039028919499629112072804903214261485633544411374695707616405970125625532494643436908916462921 := by
  unfold Certificate
  decide +kernel

theorem cert5 : Certificate (10^282) (10^540)
    5581476663335505862930478587366021167634972585982474540660047205200061573139335665738022656358256514651238171142649733550352658455552909397155754172966496756856497332825320641775689370252809769708283536275690858410185013001785892562100315188059864029825083119499529823056168053163799756070597560436668386031594927651393822865095536041477630924792577759695931940064442308070654601603432932231713161413448689628238562282029440009028433746220316752403301263406789606648362641206274188507611009165560970438422289422640966841084077253613714150943
    3264954546701512245748659537367384573223242746878128263825173619161868833876534469290886329242183928281938301822639061945424685215735294694924125437025582178433962395174979355839521856440432343840481194809527115243432505852512158702892418211554140513373472208607694294342643717765676689970920277313021153497764457485041672649766172482302216944051370017377636733423924070503242542008243567366497932300467006563450650426077608407970318828826070442041753872943277057614823668040597731378900539198874216053920548607715866851646088797603154305913 := by
  unfold Certificate
  decide +kernel

/-- The five intervals overlap at powers of ten. -/
theorem trio_finite {p q : ℕ} (hh : 0 < Sep.delta p q)
    (hu : (q:ℝ)^2*Sep.delta p q < 72000000) (ht : q ≤ 10^540) : q ≤ 10^27 := by
  by_contra! h₀
  have hp : 0<q := lt_of_le_of_lt (Nat.zero_le _) h₀
  have h1 := interval cert1 hh hu hp h₀.le
  have h2 := interval cert2 hh hu hp h1.le
  have h3 := interval cert3 hh hu hp h2.le
  have h4 := interval cert4 hh hu hp h3.le
  have h5 := interval cert5 hh hu hp h4.le
  exact ht.not_gt h5

end
end Coverage.RayAttack.Large
