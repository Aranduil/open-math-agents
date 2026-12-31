import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at m = 75.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 75 → ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
    S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)) →
    (S.card : ℝ) < (N : ℝ)^2 →
    (N : ℝ)^2 < S.card * log (N : ℝ)^6 →
    (¬ ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m,
      (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S) →
    ∃ M a b q : ℕ, 0 < M ∧ M < N ∧ 0 < q ∧
      log (N : ℝ)^6 ≤ 2 * log (M : ℝ)^6 ∧
      ∃ T : Finset (ℕ × ℕ),
        T ⊆ (Finset.Icc 1 (2*M)).product (Finset.Icc 1 (2*M)) ∧
        (∀ p ∈ T, (a+q*p.1,b+q*p.2) ∈ S) ∧
        2 * S.card * (M : ℝ)^2 ≤ T.card * (N : ℝ)^2

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
    S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)) →
    (S.card : ℝ) < (N : ℝ)^2 →
    (N : ℝ)^2 < S.card * log (N : ℝ)^6 →
    (¬ ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m,
      (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S) →
    ∃ M a b q : ℕ, 0 < M ∧ M < N ∧ 0 < q ∧
      log (N : ℝ)^6 ≤ 2 * log (M : ℝ)^6 ∧
      ∃ T : Finset (ℕ × ℕ),
        T ⊆ (Finset.Icc 1 (2*M)).product (Finset.Icc 1 (2*M)) ∧
        (∀ p ∈ T, (a+q*p.1,b+q*p.2) ∈ S) ∧
        2 * S.card * (M : ℝ)^2 ≤ T.card * (N : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 75
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
