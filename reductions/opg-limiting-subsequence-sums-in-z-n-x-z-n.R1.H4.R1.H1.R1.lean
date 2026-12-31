import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H1 : Prop :=
  ∀ n t : ℕ, n ≤ 150 → ¬ n.Prime → 5 ≤ t → t + 3 ≤ n → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H2 : Prop :=
  ∀ n t : ℕ, 150 < n → n ≤ 300 → ¬ n.Prime → 5 ≤ t → t + 3 ≤ n → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1.H1 := by
  intro h1 h2 n t hhi
  by_cases h : n ≤ 150
  · exact h1 n t h
  · exact h2 n t (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1
