import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1_H1_R1

open Finset
open Finset
open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → Odd p → ∀ (j : ℕ), 1 < j → 2 * j < p → ∀ (a b : ℤ),
    (∑ l ∈ Finset.range (j + 1), if l % 2 = 0 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 1 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) +
      (∑ l ∈ Finset.range (j + 1), if l % 2 = 1 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 0 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) = 1 →
      False

open Finset

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → Odd p → ∀ (j : ℕ), 1 < j → 2 * j < p → ∀ (a b : ℤ),
    (∑ l ∈ Finset.range (j + 1), if l % 2 = 0 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 1 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) +
      (∑ l ∈ Finset.range (j + 1), if l % 2 = 1 then (j.choose l : ℤ) * 2 ^ (l / 2) else 0) *
        (∑ k ∈ Finset.range (p + 1),
          if k % 2 = 0 then (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) else 0) = 1 →
      False

open Finset

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1_H1_R1
