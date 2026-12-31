import OMAReductions.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 8000.
-/

namespace OMA.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a078720

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 8000 → ([155,159,167,191,207,223,231,239,251,255] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → ([155,159,167,191,207,223,231,239,251,255] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1_H2_R1
