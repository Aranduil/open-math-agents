import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1216.
-/

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos1192 Finset Filter ComplexConjugate

def H1 : Prop :=
  ∀ r : ℕ, 608 < r → r ≤ 1216 → ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N

def H2 : Prop :=
  ∀ r : ℕ, 1216 < r → ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1216
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
