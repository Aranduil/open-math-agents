import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → OeisA105751.a n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 1 →
    n + 1 < p → ¬ (p : ℤ)^3 ∣ OeisA105751.a n

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → OeisA105751.a n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 1 →
    n + 1 < p → ¬ (p : ℤ)^3 ∣ OeisA105751.a n

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1
