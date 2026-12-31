import OMAReductions.R_Erdos910_erdos_910_parts_i_R3_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2_H1_R1_H1_R1

open Set Cardinal TopologicalSpace Topology
open scoped Cardinal
open Function

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (Z : Set (EuclideanSpace ℝ (Fin n))), IsConnected Z → Z.Nontrivial →
    (∀ K ⊆ Z, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ p : Z, ∀ q : {x : Z // x ≠ p} → (ℕ → Bool), Continuous q →
      ∀ f : (ℕ → Bool) → (ℕ → Bool), Continuous f → Injective f → ¬ range f ⊆ range q) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial → Z ⊆ closure C) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial → 2 ^ #↥(Z \ C) ≤ 𝔠) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial →
      ∀ D ⊆ Z, IsConnected D → D.Nontrivial → ¬ Disjoint C D) →
    ∃ Y ⊆ Z, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ Z)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (Z : Set (EuclideanSpace ℝ (Fin n))), IsConnected Z → Z.Nontrivial →
    (∀ K ⊆ Z, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ p : Z, ∀ q : {x : Z // x ≠ p} → (ℕ → Bool), Continuous q →
      ∀ f : (ℕ → Bool) → (ℕ → Bool), Continuous f → Injective f → ¬ range f ⊆ range q) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial → Z ⊆ closure C) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial → 2 ^ #↥(Z \ C) ≤ 𝔠) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial →
      ∀ D ⊆ Z, IsConnected D → D.Nontrivial → ¬ Disjoint C D) →
    ∃ Y ⊆ Z, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ Z)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2_H1_R1_H1_R1
