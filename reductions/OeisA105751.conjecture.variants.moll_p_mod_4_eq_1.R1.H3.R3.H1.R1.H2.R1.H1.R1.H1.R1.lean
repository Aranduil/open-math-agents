import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 75 → p.Prime → p % 4 = 1 → ∀ n : ℕ, p ≤ n + 1 →
    ∀ u : ℤ, u ≠ 0 →
      OeisA105751.a n = (p : ℤ) ^ padicValNat p n.factorial * u →
      ¬ (p : ℤ)^((p.digits n).sum / (p - 1) + 2 * (Nat.log p (n + 1) + 1) + 1) ∣ u

def H2 : Prop :=
  ∀ p : ℕ, 75 < p → p ≤ 150 → p.Prime → p % 4 = 1 → ∀ n : ℕ, p ≤ n + 1 →
    ∀ u : ℤ, u ≠ 0 →
      OeisA105751.a n = (p : ℤ) ^ padicValNat p n.factorial * u →
      ¬ (p : ℤ)^((p.digits n).sum / (p - 1) + 2 * (Nat.log p (n + 1) + 1) + 1) ∣ u

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 75
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
