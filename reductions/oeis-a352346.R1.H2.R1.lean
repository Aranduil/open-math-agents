import OMAReductions.R_oeis_a352346_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_oeis_a352346_R1_H2_R1

open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset Filter
open scoped Classical Topology
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Finset
open OMA.S_oeis_a352346 Digit352

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ i : ℕ, 0 < i ∧ B < a061078 i ∧ ∀ m₀ : ℕ, ∃ m ≥ m₀,
    sInf {j : ℕ | 0 < j ∧ a061077 j ≡ a061078 i [MOD 2^(6*(m+1))]} ≤ 5*10^m

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ i : ℕ, 0 < i ∧ B < a061078 i ∧ ∀ m₀ : ℕ, ∃ m ≥ m₀,
    sInf {j : ℕ | 0 < j ∧ a061077 j ≡ a061078 i [MOD 2^(6*(m+1))]} ≤ 5*10^m

theorem main : H1 → H2 → OMA.R_oeis_a352346_R1.H2 := by
  intro h1 h2 B
  by_cases h : B ≤ 300
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352346_R1_H2_R1
