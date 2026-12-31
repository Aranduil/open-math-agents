import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at r = 456.
-/

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos1192 Finset Filter ComplexConjugate

def H1 : Prop :=
  ∀ r : ℕ, 304 < r → r ≤ 456 → ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N

def H2 : Prop :=
  ∀ r : ℕ, 456 < r → r ≤ 608 → ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 456
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
