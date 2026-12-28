import Coverage.SpanUnit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def SpanCan (x t z : ℕ) (c : ℤ) : Prop :=
  ∀ y : ℕ, 0<y → (2:ℤ)^t*y=(z:ℤ)+c → AltVia x y

def SpanAtom (D e : ℕ) (c : ℤ) : Prop :=
  (c= -1 ∧ e≤3*D+1) ∨ (e≤2*D+1 ∧ (c= -5 ∨ c= -7 ∨ c= -10))

instance (D e : ℕ) (c : ℤ) : Decidable (SpanAtom D e c) := by
  unfold SpanAtom
  infer_instance

theorem span_basis_of (S : type_of% @span_seed) (A : type_of% @span_seven) (B : type_of% @span_ten) (U : type_of% @span_unit)
    {m D u e : ℕ} (s : SpanData m D u) {c : ℤ}
    (hc : SpanAtom D e c) : SpanCan (3*m) 0 (3^e*u) c := by
  intro y hy h
  rw [pow_zero,one_mul] at h
  rcases hc with ⟨rfl,hp⟩|⟨hp,h|h|h⟩
  · exact U s hy hp (by omega)
  · apply S (b:=1) (e:=e) s hy (Or.inl ⟨rfl,hp⟩)
    rw [one_mul]
    omega
  · exact A s hy hp (by omega)
  · exact B s hy hp (by omega)

theorem span_basis {m D u e : ℕ} (s : SpanData m D u) {c : ℤ}
    (hc : SpanAtom D e c) : SpanCan (3*m) 0 (3^e*u) c :=
  span_basis_of span_seed span_seven span_ten span_unit s hc

end
end Coverage.Direct
