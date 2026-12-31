import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1_H2_R1_H1_R1

open SimpleGraph
open OMA.S_opg_grahams_conjecture_on_tree_reconstruction

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 11 ≤ n →
    ∀ (T T' : SimpleGraph (Fin n)),
      T.IsTree → T'.IsTree →
      n - 1 ≤ lineSeq ⟨Fin n, T⟩ 2 →
      lineSeq ⟨Fin n, T⟩ 2 < (n - 1).choose 2 →
      (∀ k : ℕ, lineSeq ⟨Fin n, T⟩ k = lineSeq ⟨Fin n, T'⟩ k) →
      Nonempty (T ≃g T')

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 11 ≤ n →
    ∀ (T T' : SimpleGraph (Fin n)),
      T.IsTree → T'.IsTree →
      n - 1 ≤ lineSeq ⟨Fin n, T⟩ 2 →
      lineSeq ⟨Fin n, T⟩ 2 < (n - 1).choose 2 →
      (∀ k : ℕ, lineSeq ⟨Fin n, T⟩ k = lineSeq ⟨Fin n, T'⟩ k) →
      Nonempty (T ≃g T')

theorem main : H1 → H2 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1_H2_R1_H1_R1
