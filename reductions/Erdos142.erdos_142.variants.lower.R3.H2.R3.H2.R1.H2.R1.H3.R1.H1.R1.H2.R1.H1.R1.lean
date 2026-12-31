import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Bisect H1 band (307, 614] at m = 460.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ m : ℕ, 307 < m → m ≤ 460 → ∃ k : ℕ, m ≤ k ∧
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ (1 + η))

def H2 : Prop :=
  ∀ m : ℕ, 460 < m → m ≤ 614 → ∃ k : ℕ, m ≤ k ∧
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ (1 + η))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 460
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
