import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1_H1_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
    79951 ≤ Nat.card H →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
    79951 ≤ Nat.card H →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H1_R1
