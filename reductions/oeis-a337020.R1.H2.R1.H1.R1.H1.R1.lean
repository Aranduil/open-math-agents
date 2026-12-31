import OMAReductions.R_oeis_a337020_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a337020_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a337020

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 75 → (n, k) ∈ ([(41, 31), (43, 33), (44, 34), (45, 35), (47, 36), (48, 38), (50, 39), (51, 40), (52, 41), (54, 42), (55, 43), (57, 44), (59, 46), (60, 47), (61, 48), (62, 49), (63, 50), (65, 52), (67, 53), (68, 54), (69, 55), (70, 56)] : List (ℕ × ℕ)) → ¬ Packable n (k+1)

def H2 : Prop :=
  ∀ n k : ℕ, 75 < n → n ≤ 150 → (n, k) ∈ ([(41, 31), (43, 33), (44, 34), (45, 35), (47, 36), (48, 38), (50, 39), (51, 40), (52, 41), (54, 42), (55, 43), (57, 44), (59, 46), (60, 47), (61, 48), (62, 49), (63, 50), (65, 52), (67, 53), (68, 54), (69, 55), (70, 56)] : List (ℕ × ℕ)) → ¬ Packable n (k+1)

theorem main : H1 → H2 → OMA.R_oeis_a337020_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 75
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a337020_R1_H2_R1_H1_R1_H1_R1
