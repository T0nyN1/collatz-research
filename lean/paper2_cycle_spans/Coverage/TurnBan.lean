import Coverage.TurnStop
import Coverage.TurnTable
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def TurnResidue (w : ℕ) : Prop :=
  w%16≠14 ∧
  w%32≠27 ∧
  w%64≠54 ∧
  w%128≠55 ∧
  w%128≠66 ∧
  w%128≠107 ∧
  w%256≠25 ∧
  w%256≠214 ∧
  w%256≠223 ∧
  w%256≠243 ∧
  w%512≠50 ∧
  w%512≠105 ∧
  w%512≠258 ∧
  w%512≠263 ∧
  w%512≠427 ∧
  w%512≠486 ∧
  w%512≠503

theorem turn_ban_cell (C : type_of% @turn_change) (R : type_of% @turn_row)
    {w n c p b : ℕ} (h : TurnOut w) (r : TurnCell n c p b) : w%2^n≠c := by
  intro he
  obtain ⟨_,_,n',c',p',b',k,s,hc,hw,_,_⟩ := C r he
  have hh := R hc k
  have hn := (h.avoid n').2
  rw [hw,hh.1,hh.2] at hn
  exact hn rfl

theorem turn_ban_of (B : type_of% @turn_table) (C : type_of% @turn_change) (R : type_of% @turn_row)
    {w : ℕ} (h : TurnOut w) : TurnResidue w := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16⟩ := B
  exact ⟨turn_ban_cell C R h r0,
    turn_ban_cell C R h r1,
    turn_ban_cell C R h r2,
    turn_ban_cell C R h r3,
    turn_ban_cell C R h r4,
    turn_ban_cell C R h r5,
    turn_ban_cell C R h r6,
    turn_ban_cell C R h r7,
    turn_ban_cell C R h r8,
    turn_ban_cell C R h r9,
    turn_ban_cell C R h r10,
    turn_ban_cell C R h r11,
    turn_ban_cell C R h r12,
    turn_ban_cell C R h r13,
    turn_ban_cell C R h r14,
    turn_ban_cell C R h r15,
    turn_ban_cell C R h r16⟩

theorem turn_ban {w : ℕ} (h : TurnOut w) : TurnResidue w :=
  turn_ban_of turn_table turn_change turn_row h

end
end Coverage.Direct
