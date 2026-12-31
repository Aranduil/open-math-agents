import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H1_R1

open OeisA160324 Finset
open OeisA160324 Finset
open Finset
open Finset
open Finset
open OeisA160324

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3838<p → ∀ v<7*p^2, (∀ u<v, OeisA160324.a u<p) →
    p<OeisA160324.a v → ∃ n, v<n ∧ OeisA160324.a n=p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3838<p → ∀ v<7*p^2, (∀ u<v, OeisA160324.a u<p) →
    p<OeisA160324.a v → ∃ n, v<n ∧ OeisA160324.a n=p

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H1_R1
