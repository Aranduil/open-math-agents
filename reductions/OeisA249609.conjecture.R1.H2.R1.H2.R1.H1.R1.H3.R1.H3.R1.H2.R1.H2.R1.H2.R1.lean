import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 693 ∈ ([10, 18, 30, 31, 37, 43, 64, 93, 97, 109, 110, 118, 121, 124, 125, 138, 160, 170, 187,
      188, 193, 198, 220, 240, 241, 249, 253, 261, 268, 270, 278, 293, 295, 299, 306,
      320, 324, 325, 328, 340, 387, 391, 397, 417, 418, 419, 424, 429, 439, 451, 471,
      484, 493, 499, 502, 509, 526, 551, 555, 559, 571, 580, 583, 586, 587, 607, 618,
      642, 648, 650, 673] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (25990745 + 30618000*n)),
      OeisA249609.isEvil ((2 ^ (25990745 + 30618000*n)).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 693 ∈ ([10, 18, 30, 31, 37, 43, 64, 93, 97, 109, 110, 118, 121, 124, 125, 138, 160, 170, 187,
      188, 193, 198, 220, 240, 241, 249, 253, 261, 268, 270, 278, 293, 295, 299, 306,
      320, 324, 325, 328, 340, 387, 391, 397, 417, 418, 419, 424, 429, 439, 451, 471,
      484, 493, 499, 502, 509, 526, 551, 555, 559, 571, 580, 583, 586, 587, 607, 618,
      642, 648, 650, 673] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (25990745 + 30618000*n)),
      OeisA249609.isEvil ((2 ^ (25990745 + 30618000*n)).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
