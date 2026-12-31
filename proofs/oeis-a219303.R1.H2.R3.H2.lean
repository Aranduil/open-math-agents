import OMAReductions.R_oeis_a219303_R1_H2_R3
import Mathlib

/-
# A two-step descent on strips of remainders

Credit: @retiredrats
Source: https://oeis.org/A219303

For t=m+d, if m*r is in [t^2,t^2+m-d+1], then
g(m*r) ≤ (m+d)(m-d+1) ≤ m^2+m.
In particular this includes r=m+2d+1 with d^2 ≤ m.
-/

open OMA.S_oeis_a219303 OMA.R_oeis_a219303_R1_H2_R3

theorem OMA.solution : OMA.R_oeis_a219303_R1_H2_R3.H2 := by
  intro m r d large upper left right
  have dm : d ≤ m := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left m upper]
  have sq : m+d = Nat.sqrt (m*r) := by
    apply Nat.eq_sqrt.mpr
    constructor
    · nlinarith
    · have h : m-d+1 ≤ 2*(m+d) := by omega
      nlinarith
  rw [row upper,g,← sq]
  have sub : m*r-(m+d)^2 ≤ m-d+1 := by omega
  calc
    _ ≤ (m+d)*(m-d+1) := Nat.mul_le_mul_left _ sub
    _ ≤ m^2+m := by
      have a : m-d+d=m := Nat.sub_add_cancel dm
      have b : d ≤ d^2 := Nat.le_self_pow (by decide) _
      nlinarith [congrArg (fun t => (m+d)*t) a]
    _ < m^2+r := by omega
