import OMAReductions.R_oeis_a075469_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (308, 616] at n = 462.
-/

namespace OMA.R_oeis_a075469_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction Chebyshev

def H1 : Prop :=
  ∀ n : ℕ, 308 < n → n ≤ 462 → ∀ (N : ℕ) [NeZero N], N = 2 * n ^ n →
    -(N : ℝ)^2 / 4 ≤
      ∑ a ∈ (univ : Finset (ZMod N)).erase 0,
        ((ZMod.dft (fun x : ZMod N => (vonMangoldt x.val : ℂ)) a) ^ 2).re

def H2 : Prop :=
  ∀ n : ℕ, 462 < n → n ≤ 616 → ∀ (N : ℕ) [NeZero N], N = 2 * n ^ n →
    -(N : ℝ)^2 / 4 ≤
      ∑ a ∈ (univ : Finset (ZMod N)).erase 0,
        ((ZMod.dft (fun x : ZMod N => (vonMangoldt x.val : ℂ)) a) ^ 2).re

theorem main : H1 → H2 → OMA.R_oeis_a075469_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 462
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a075469_R1_H2_R1_H2_R1_H2_R1_H1_R1
