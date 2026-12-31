import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ∀ [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ y : Y,
        (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
        (∀ z : ℤ_[p], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) ∧
        Topology.IsEmbedding (fun z : ℤ_[p] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ∀ [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ y : Y,
        (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
        (∀ z : ℤ_[p], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) ∧
        Topology.IsEmbedding (fun z : ℤ_[p] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y))

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1_H2_R1_H1_R1
