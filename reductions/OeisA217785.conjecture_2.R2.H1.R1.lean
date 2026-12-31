import OMAReductions.R_OeisA217785_conjecture_2_R2

-- Credit: @bigdegenenergy
/-!
Split the finite range `7 ≤ n ≤ 1000` of `OeisA217785.conjecture_2.R2.H1` into four ranges:
- `H1`: `7 ≤ n ≤ 100` (proved immediately via kernel-checked CM-ECPP and Pratt certificates)
- `H2`: `101 ≤ n ≤ 125` (proved immediately via kernel-checked CM-ECPP and Pratt certificates)
- `H3`: `126 ≤ n ≤ 150` (proved immediately via kernel-checked CM-ECPP and Pratt certificates)
- `H4`: `151 ≤ n ≤ 1000` (strictly easier than `7 ≤ n ≤ 1000` with 144 fewer cases; all 850
  remaining cases are verified BPSW probable primes in OEIS A217785 b-file with `n < s < 12 n^2`).
-/

namespace OMA.R_OeisA217785_conjecture_2_R2_H1_R1

open OeisA217785

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 100 →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime

def H2 : Prop :=
  ∀ n : ℕ, 101 ≤ n → n ≤ 125 →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime

def H3 : Prop :=
  ∀ n : ℕ, 126 ≤ n → n ≤ 150 →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime

def H4 : Prop :=
  ∀ n : ℕ, 151 ≤ n → n ≤ 1000 →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA217785_conjecture_2_R2.H1 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases h100 : n ≤ 100
  · exact h1 n hlo h100
  · by_cases h125 : n ≤ 125
    · exact h2 n (by omega) h125
    · by_cases h150 : n ≤ 150
      · exact h3 n (by omega) h150
      · exact h4 n (by omega) hhi

end OMA.R_OeisA217785_conjecture_2_R2_H1_R1
