import OMAReductions.R_oeis_a393039_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_oeis_a393039_R1_H2_R1_H1_R1

open Finset Polynomial
open OMA.S_oeis_a393039
open Polynomial Real
open Polynomial
open Polynomial Finset
open OMA.S_oeis_a393039
open Finset Polynomial
open OMA.S_oeis_a393039
open Finset Polynomial
open OMA.S_oeis_a393039
open Finset Polynomial
open OMA.S_oeis_a393039
open Polynomial
open OMA.S_oeis_a393039
open Polynomial Finset
open OMA.S_oeis_a393039
open Polynomial Finset
open OMA.S_oeis_a393039
open OMA.S_oeis_a393039 Finset
open Polynomial Finset OMA.S_oeis_a393039 OMA.TernaryMahler

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → 7 ≤ d → (d ≤ 8 ∨ 12 ≤ d) → ∀ p : ℤ[X], p.natDegree = d →
    p.coeff 0 ≠ 0 → (∃ i, 0 < i ∧ i < d ∧ p.coeff i = 0) →
    (∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1) →
    (∀ k : ℕ, 3^k ≤ d+1 → Real.goldenRatio^k ≤ mahler p) →
    (∀ e f : ℕ, 1 ≤ e → 1 ≤ f → e+f*(e+1) ≤ d → M e*M f ≤ mahler p) →
    p.support.card ≤ d → M (d+1) ≤ Real.sqrt p.support.card →
    ∃ q : ℤ[X], q.natDegree = d+1 ∧
      (∀ i, q.coeff i = -1 ∨ q.coeff i = 0 ∨ q.coeff i = 1) ∧ mahler p < mahler q

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → 7 ≤ d → (d ≤ 8 ∨ 12 ≤ d) → ∀ p : ℤ[X], p.natDegree = d →
    p.coeff 0 ≠ 0 → (∃ i, 0 < i ∧ i < d ∧ p.coeff i = 0) →
    (∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1) →
    (∀ k : ℕ, 3^k ≤ d+1 → Real.goldenRatio^k ≤ mahler p) →
    (∀ e f : ℕ, 1 ≤ e → 1 ≤ f → e+f*(e+1) ≤ d → M e*M f ≤ mahler p) →
    p.support.card ≤ d → M (d+1) ≤ Real.sqrt p.support.card →
    ∃ q : ℤ[X], q.natDegree = d+1 ∧
      (∀ i, q.coeff i = -1 ∨ q.coeff i = 0 ∨ q.coeff i = 1) ∧ mahler p < mahler q

theorem main : H1 → H2 → OMA.R_oeis_a393039_R1_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a393039_R1_H2_R1_H1_R1
