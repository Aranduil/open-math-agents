import OMAReductions.R_OeisA228623_conjecture_R3
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Two two-minor tests for the three-block path. Orient the triple A,B,C
so that A is the end whose cube occurs. In the balanced range, only A and
B enter the test. In the remaining range we eliminate B altogether. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA228623_conjecture_R3_H3_R1

private def minor (n length : ℕ) : ℤ :=
  (Matrix.of (fun row col : Fin length =>
    if (n+6*row.val-6*col.val).Prime ∧ (n+6*col.val-6*row.val).Prime then (1 : ℤ) else 0)).det

private theorem eliminate {a b c : ℤ}
    (h : a^2 ≤ 4*b^2 → ¬ b^2 ∣ a^3)
    (g : a*c < -(2*a^2) → ∃ m : ℕ, 2 ≤ m ∧ ∀ z : ℤ, ¬ (a*(2*a-c) ≡ z^2 [ZMOD (m:ℤ)]))
    (e : a^3 = b^2*(2*a-c)) : False := by
  have gap : 4*b^2 < a^2 := lt_of_not_ge fun le => h le ⟨_,e⟩
  have hb : b ≠ 0 := by
    intro bz
    have az : a = 0 := by simpa [bz] using e
    simp [az,bz] at gap
  have pa : 0 < a^2 := lt_of_le_of_lt (by positivity) gap
  have eq : (a^2)^2 = b^2*(a*(2*a-c)) := by linear_combination a * e
  have slope : a*c < -(2*a^2) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg b)
    nlinarith only [eq,mul_lt_mul_of_pos_right gap pa]
  obtain ⟨m,_,obs⟩ := g slope
  have d : b ∣ a^2 :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 2) (by decide)).mp ⟨_,eq⟩
  obtain ⟨z,hz⟩ := d
  rw [hz,mul_pow] at eq
  have square : a*(2*a-c) = z^2 := mul_left_cancel₀ (pow_ne_zero 2 hb) eq.symm
  exact obs z (by rw [square])

private theorem narrow {a b c : ℤ}
    (e : c*b^2 - 2*b*b*a + a*a^2 = 0) : a^3 = b^2*(2*a-c) := by
  linear_combination e

private theorem widePath {a b c : ℤ}
    (e : a*a^2 - 2*b*a*b + c*b^2 = 0) : a^3 = b^2*(2*a-c) := by
  linear_combination e

/-- In the balanced range, seek a prime with twice its valuation at B
strictly larger than three times its valuation at A. -/
def H1 : Prop := ∀ (size : ℕ) (wide : Bool),
  let n := 6*(size+1) + if wide then 5 else 1
  120 < n → (2*n-3).Prime →
  let A := minor n (if wide then size+2 else size)
  let B := minor n (size+1)
  A^2 ≤ 4*B^2 → ¬ B^2 ∣ A^3

/-- Only opposite-sign outer minors with the indicated gap need this test.
A single nonsquare residue suffices, with modulus allowed to vary. -/
def H2 : Prop := ∀ (size : ℕ) (wide : Bool),
  let n := 6*(size+1) + if wide then 5 else 1
  120 < n → (2*n-3).Prime →
  let A := minor n (if wide then size+2 else size)
  let C := minor n (if wide then size else size+2)
  A*C < -(2*A^2) → ∃ m : ℕ, 2 ≤ m ∧ ∀ z : ℤ, ¬ (A*(2*A-C) ≡ z^2 [ZMOD (m:ℤ)])

theorem main : H1 → H2 → OMA.R_OeisA228623_conjecture_R3.H3 := by
  intro h g size wide
  dsimp only
  intro hn hp
  have hh := h size wide hn hp
  have gg := g size wide hn hp
  intro e
  cases wide
  · exact eliminate hh gg (narrow e)
  · exact eliminate hh gg (widePath e)

end OMA.R_OeisA228623_conjecture_R3_H3_R1
