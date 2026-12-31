import OMAReductions.R_oeis_a397445_R1_H1_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H2_R1

open scoped BigOperators
open Finset Equiv Matrix MvPolynomial
open scoped BigOperators
open Finset
open OMA.S_oeis_a397445 (krawtchouk)
open Polynomial in
open scoped BigOperators
open Finset Matrix MvPolynomial
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (K_rev coeff_explicit)
open Polynomial in
open Polynomial in
open Finset
open scoped BigOperators
open Finset Matrix
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (permanent_scale_rows)
open OMA.S_oeis_a397445 (krawtchouk)

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → n % 8 = 0 → (¬ ∃ h : ℕ, n = 2^h) →
    (krawtchouk n).permanent ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 8 = 0 → (¬ ∃ h : ℕ, n = 2^h) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a397445_R1_H1_R1_H2_R1
