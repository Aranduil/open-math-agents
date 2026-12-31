import OMAReductions.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (306, 612] at m = 459.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_prouhet_tarry_escott (IsIdealSolution)

def H1 : Prop :=
  ∀ m : ℕ, 306 < m → m ≤ 459 → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

def H2 : Prop :=
  ∀ m : ℕ, 459 < m → m ≤ 612 → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 459
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1_H1_R1
