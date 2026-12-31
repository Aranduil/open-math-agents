import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open OeisA160324 Finset
open OeisA160324 Finset
open Finset
open Finset
open Finset
open OeisA160324

def H1 : Prop :=
  ∀ p e : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → 2≤e → 3838<p^e → ∀ v<7*(p^e)^2,
    (∀ u<v, OeisA160324.a u<p^e) → p^e<OeisA160324.a v →
      ∃ n, v<n ∧ OeisA160324.a n=p^e

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p ≤ 300 → p.Prime → 2≤e → 3838<p^e → ∀ v<7*(p^e)^2,
    (∀ u<v, OeisA160324.a u<p^e) → p^e<OeisA160324.a v →
      ∃ n, v<n ∧ OeisA160324.a n=p^e

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p e hlo
  by_cases h : p ≤ 300
  · exact h1 p e hlo h
  · exact h2 p e (Nat.lt_of_not_ge h)

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
