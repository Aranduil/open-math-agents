import OMAReductions.R_OeisA7406_conjecture_R1_H2_R3_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA7406_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset
open Finset
open scoped BigOperators
open Finset
open scoped BigOperators
open WolstCompleteBlock (block_expansion)
open Finset
open OMA.A7406Finite17000
open OMA.A7406Finite17000
open OMA.A7406Finite17000
open OMA.A7406Finite17000
open OMA.A7406Finite17000

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 17000 < p → ∀ t : ℕ, 0 < t →
    p^2 ∣ OeisA7406.a t → ¬ p^3 ∣ OeisA7406.a t →
    ∀ r : ℕ, r < p → ¬ p ∣ OeisA7406.a r → ¬ p^3 ∣ OeisA7406.a (t*p+r)

open OMA.A7406Finite17000

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 17000 < p → ∀ t : ℕ, 0 < t →
    p^2 ∣ OeisA7406.a t → ¬ p^3 ∣ OeisA7406.a t →
    ∀ r : ℕ, r < p → ¬ p ∣ OeisA7406.a r → ¬ p^3 ∣ OeisA7406.a (t*p+r)

open OMA.A7406Finite17000

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA7406_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1
