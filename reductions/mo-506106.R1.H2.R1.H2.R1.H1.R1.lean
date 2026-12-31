import OMAReductions.R_mo_506106_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_506106_R1_H2_R1_H2_R1_H1_R1

open Set Topology OMA.S_mo_506106

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M],
    LocallyEuclidean n M → ∀ K : Set M, IsOpen K → IsClosed K → IsConnected K → ¬ IsCompact K →
    ∃ C : Set (Set M),
      (∀ x ∈ K, ∃ V ∈ 𝓝 x, {U : Set M | U ∈ C ∧ (U ∩ V).Nonempty}.Finite) ∧
      (∀ U ∈ C, IsOpen U ∧ U ⊆ K) ∧
      (∀ x ∈ K, ∃ U ∈ C, x ∈ U) ∧
      (∀ F : Finset (Set M), F.Nonempty → (∀ U ∈ F, U ∈ C) →
        (⋂₀ (F : Set (Set M))).Nonempty → Nonempty ((⋂₀ (F : Set (Set M))) ≃ₜ (Fin n → ℝ)))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M],
    LocallyEuclidean n M → ∀ K : Set M, IsOpen K → IsClosed K → IsConnected K → ¬ IsCompact K →
    ∃ C : Set (Set M),
      (∀ x ∈ K, ∃ V ∈ 𝓝 x, {U : Set M | U ∈ C ∧ (U ∩ V).Nonempty}.Finite) ∧
      (∀ U ∈ C, IsOpen U ∧ U ⊆ K) ∧
      (∀ x ∈ K, ∃ U ∈ C, x ∈ U) ∧
      (∀ F : Finset (Set M), F.Nonempty → (∀ U ∈ F, U ∈ C) →
        (⋂₀ (F : Set (Set M))).Nonempty → Nonempty ((⋂₀ (F : Set (Set M))) ≃ₜ (Fin n → ℝ)))

theorem main : H1 → H2 → OMA.R_mo_506106_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_506106_R1_H2_R1_H2_R1_H1_R1
