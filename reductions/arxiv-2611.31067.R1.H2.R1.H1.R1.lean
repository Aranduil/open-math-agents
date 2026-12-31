import OMAReductions.R_arxiv_2611_31067_R1_H2_R1

/-!
Bisect H1 at L = 150.
-/

namespace OMA.R_arxiv_2611_31067_R1_H2_R1_H1_R1

open OMA.S_arxiv_2611_31067

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 150 → ∀ [NeZero L], 5 ≤ L → L % 3 = 2 → Even L →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

def H2 : Prop :=
  ∀ L : ℕ, 150 < L → L ≤ 300 → ∀ [NeZero L], 5 ≤ L → L % 3 = 2 → Even L →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

theorem main : H1 → H2 → OMA.R_arxiv_2611_31067_R1_H2_R1.H1 := by
  intro h1 h2 L hhi
  by_cases h : L ≤ 150
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2611_31067_R1_H2_R1_H1_R1
