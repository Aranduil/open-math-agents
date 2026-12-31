import OMAReductions.R_OeisA262813_conjecture_1_R3
import Mathlib

/-
# Lifting by a sixth power

Credit: @retiredrats
Source: https://oeis.org/A262813
Scale the odd coordinate 2z+1 by s^3. Then w is positive even at z=0.
-/

open OMA.R_OeisA262813_conjecture_1_R3

theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R3.H2 := by
  intro s x y z hs odd
  have gt : 1 < s^3 := one_lt_pow₀ hs (by decide)
  obtain ⟨a,ha⟩ := odd.pow (n := 3)
  let w := s^3*z+a
  have eq : 2*w+1 = s^3*(2*z+1) := by
    unfold w
    nlinarith only [ha]
  have ident (t : ℕ) : 8*Nat.triangular t+1 = (2*t+1)^2 := by
    nlinarith only [twice t]
  have scale : 8*Nat.triangular w+1 = s^6*(8*Nat.triangular z+1) := by
    rw [ident w,eq,ident z]
    ring
  refine ⟨w, by unfold w;omega,?_⟩
  linear_combination scale
