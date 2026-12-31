import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H2_R1_H1_R1_H1_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums special)

def H1 : Prop :=
  ∀ n t : ℕ, n ≤ 75 → 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      (∀ g : ZMod n × ZMod n,
        (∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) → g = 0) →
      n * (t + 1) ≤ (insert 0 (subseqSums a)).card

def H2 : Prop :=
  ∀ n t : ℕ, 75 < n → n ≤ 150 → 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      (∀ g : ZMod n × ZMod n,
        (∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) → g = 0) →
      n * (t + 1) ≤ (insert 0 (subseqSums a)).card

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 n t hhi
  by_cases h : n ≤ 75
  · exact h1 n t h
  · exact h2 n t (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H2_R1_H1_R1_H1_R1
