import Coverage.FirstFork
import Coverage.Shift

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- The two companion values are read at the same elapsed time as the main value. -/
inductive PeakPort where
  | low
  | high
  | gate

def PeakPort.left : PeakPort → ℕ → ℕ
  | .low,y => y-5
  | .high,y => 9*y+44
  | .gate,y => 3*y+2

def PeakPort.right : PeakPort → ℕ → ℕ
  | .low,y => y-2
  | .high,y => 27*y+134
  | .gate,y => y-1

def PeakPort.slopeL : PeakPort → ℕ
  | .low => 1
  | .high => 9
  | .gate => 3

def PeakPort.slopeR : PeakPort → ℕ
  | .low => 1
  | .high => 27
  | .gate => 1

def PeakPort.view (p : PeakPort) (y a b : ℕ) : Prop :=
  (a=p.left y ∧ b=p.right y) ∨ (a=p.right y ∧ b=p.left y)

theorem PeakPort.view_swap {p : PeakPort} {y a b : ℕ} (h : p.view y a b) :
    p.view y b a := by
  unfold PeakPort.view at *
  tauto

theorem PeakPort.lift (p : PeakPort) {y : ℕ} (hy : 5≤y) (d : ℕ) :
    p.left (y+d)=p.left y+p.slopeL*d ∧ p.right (y+d)=p.right y+p.slopeR*d := by
  cases p <;> simp only [left,right,slopeL,slopeR] <;> omega

/-- A finite certificate consists of the three base images and both slope equalities. -/
def PeakRow (p q : PeakPort) (t c : ℕ) : Prop :=
  0<t ∧ 5≤c ∧ 5≤F t c ∧
    ((F t (p.left c)=q.left (F t c) ∧ F t (p.right c)=q.right (F t c) ∧
      3^odds t (p.left c)*p.slopeL=q.slopeL*3^odds t c ∧
      3^odds t (p.right c)*p.slopeR=q.slopeR*3^odds t c) ∨
     (F t (p.left c)=q.right (F t c) ∧ F t (p.right c)=q.left (F t c) ∧
      3^odds t (p.left c)*p.slopeL=q.slopeR*3^odds t c ∧
      3^odds t (p.right c)*p.slopeR=q.slopeL*3^odds t c))

instance (p q : PeakPort) (t c : ℕ) : Decidable (PeakRow p q t c) := by
  unfold PeakRow
  infer_instance

theorem PeakRow.lift {p q : PeakPort} {t c y : ℕ} (h : PeakRow p q t c)
    (u : ℕ) (hy : y=c+2^t*u) :
    5≤F t y ∧ q.view (F t y) (F t (p.left y)) (F t (p.right y)) := by
  obtain ⟨_,hc,hf,he⟩ := h
  have ev (v w : ℕ) : F t (v+2^t*w)=F t v+3^odds t v*w := (Coverage.shift t v w).2.2
  obtain ⟨ha,hb⟩ := p.lift hc (2^t*u)
  obtain ⟨ha',hb'⟩ := q.lift hf (3^odds t c*u)
  rw [hy,ha,hb,ev,mul_left_comm p.slopeL,mul_left_comm p.slopeR,ev,ev,
    ←mul_assoc (3^odds t (p.left c)),←mul_assoc (3^odds t (p.right c))]
  refine ⟨by omega,?_⟩
  unfold PeakPort.view
  rw [ha',hb']
  rcases he with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩
  · left
    rw [h₁,h₂,h₃,h₄,mul_assoc,mul_assoc]
    exact ⟨rfl,rfl⟩
  · right
    rw [h₁,h₂,h₃,h₄,mul_assoc,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem PeakRow.step {p q : PeakPort} {t c y a b : ℕ} (h : PeakRow p q t c)
    (u : ℕ) (hy : y=c+2^t*u) (hp : p.view y a b) :
    5≤F t y ∧ q.view (F t y) (F t a) (F t b) := by
  obtain ⟨hh,hq⟩ := h.lift u hy
  refine ⟨hh,?_⟩
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hq
  · exact PeakPort.view_swap hq

end
end Coverage.GcdAttack.Trio

