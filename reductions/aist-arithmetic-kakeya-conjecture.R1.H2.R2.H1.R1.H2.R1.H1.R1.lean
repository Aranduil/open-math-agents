import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → ∃ slopes : Finset ℚ, (-1 : ℚ) ∉ slopes ∧
    ∀ G : Finset (ℤ × ℤ), (0, 0) ∈ G → 3 ≤ G.card →
      2 ≤ (G.image Prod.fst).card → 2 ≤ (G.image Prod.snd).card →
      (G.image Prod.fst).card ≤ (G.image Prod.snd).card →
      (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
          (1 + 1 / ((m + 1 : ℕ) : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → ∃ slopes : Finset ℚ, (-1 : ℚ) ∉ slopes ∧
    ∀ G : Finset (ℤ × ℤ), (0, 0) ∈ G → 3 ≤ G.card →
      2 ≤ (G.image Prod.fst).card → 2 ≤ (G.image Prod.snd).card →
      (G.image Prod.fst).card ≤ (G.image Prod.snd).card →
      (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
          (1 + 1 / ((m + 1 : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1
