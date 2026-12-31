import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1

/-!
Bisect H1 band (196, 496] at n = 346.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1_H1_R1

open LychrelNumbers

def H1 : Prop :=
  ∀ n : ℕ, 196 < n → n ≤ 346 → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 346 < n → n ≤ 496 → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 346
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1_H1_R1
