import OMAReductions.R_oeis_a399721_R2
import Mathlib

-- Credit: @jdehorty (Justin Dehorty), with OpenAI Codex assistance.
-- Source: Geoffrey Caveney, OEIS A399721. Parent reduction by @wesleyfei1, #173163.
-- Number Rosette: https://doi.org/10.5281/zenodo.24490947
-- Both moves double the label modulo five. A return off the center must
-- traverse a whole number of four-step turns. This restricts the shift count.
namespace OMA.R_oeis_a399721_R2_H2_R1
open OMA.S_oeis_a399721

def H1 : Prop :=
  ∀ x p : ℕ, (∀ i : ℕ, 20000 < step^[i] x) → 0 < p → step^[p] x = x →
    let s := Nat.count (fun i => 0 ∉ indices (step^[i] x) ∧
      ¬ (1 ∈ indices (step^[i] x) ∧ 3 ∈ indices (step^[i] x))) p
    2089*s < 1233*p ∧
      (if x%5=0 then 2744*p < 4649*s ∧ 6738 ≤ p
       else 1511*p < 2560*s ∧ 10916 ≤ p ∧ p%4=0)

def H2 : Prop :=
  ∀ x p : ℕ, (∀ i : ℕ, 20000 < step^[i] x) → 0 < p →
    (let s := Nat.count (fun i => 0 ∉ indices (step^[i] x) ∧
      ¬ (1 ∈ indices (step^[i] x) ∧ 3 ∈ indices (step^[i] x))) p
    2089*s < 1233*p ∧
      (if x%5=0 then 2744*p < 4649*s ∧ 6738 ≤ p
       else 1511*p < 2560*s ∧ 10916 ≤ p ∧ p%4=0)) → step^[p] x ≠ x

def H3 : Prop :=
  ∀ x : ℕ, (∀ i : ℕ, 20000 < step^[i] x) →
    ¬ Function.Injective (fun i : ℕ => step^[i] x)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a399721_R2.H2 := by
  intro bounds cycles repeats n _ high
  exfalso
  have distinct (i j : ℕ) (lt : i < j) (eq : step^[i] n = step^[j] n) : False := by
    have h : ∀ k : ℕ, 20000 < step^[k] (step^[i] n) := by
      intro k
      rw [← Function.iterate_add_apply]
      exact high _
    have ret : step^[j-i] (step^[i] n) = step^[i] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, eq]
    exact cycles _ _ h (Nat.sub_pos_of_lt lt) (bounds _ _ h (Nat.sub_pos_of_lt lt) ret) ret
  apply repeats n high
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct i j h eq).elim
  · exact h
  · exact (distinct j i h eq.symm).elim

end OMA.R_oeis_a399721_R2_H2_R1
