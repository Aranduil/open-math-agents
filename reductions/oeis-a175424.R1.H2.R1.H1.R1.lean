import OMAReductions.R_oeis_a175424_R1_H2_R1
import Mathlib

/-!
# Reduction of the step `oeis-a175424.R1.H2.R1.H1`

Source: https://oeis.org/A175424

The step `H1` covers the two bases 5 and 6.  Its two halves are independent:

* base 5: the digit-product cascade always lands in `{0, 1}` within three
  steps, so the implication holds unconditionally (a short congruence
  argument: `5 ^ e ≡ 25 [MOD 100]` makes `F e` even; `F e = 2` is a fixed
  point; `4 ∣ F e` and `5 ≤ F e` force `F^2 e = 0`; `F e ≡ 2 [MOD 4]` and
  `6 ≤ F e` force `5 ∣ F^2 e` and `3 ∣ F^2 e`, hence `F^3 e = 0`);
* base 6: `F e = 0` exactly when `6 ^ e` has a zero digit, so this half is
  the zeroless-powers-of-6 problem (OEIS A030702, probably finite; A020665
  conjectures the largest is `6 ^ 44`).

`H1` below is the base-5 half, `H2` the base-6 half.
-/

namespace OMA.R_oeis_a175424_R1_H2_R1_H1_R1

/-- Base 5 half: the cascade is unconditional. -/
def H1 : Prop := ∀ e : ℕ, (e < 8 ∨ ¬ 4 ∣ e) → 0 < e →
  (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) →
  let F := fun t : ℕ => if t = 0 then 0 else (Nat.digits 10 (5^t / 10)).prod
  (∃ k : ℕ, F^[k] e ≤ 1) → ∃ k ≤ 3, F^[k] e ≤ 1

/-- Base 6 half: the zeroless powers of 6. -/
def H2 : Prop := ∀ e : ℕ, ¬ 2500 ∣ e → 0 < e →
  (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) →
  let F := fun t : ℕ => if t = 0 then 0 else (Nat.digits 10 (6^t / 10)).prod
  (∃ k : ℕ, F^[k] e ≤ 1) → ∃ k ≤ 3, F^[k] e ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a175424_R1_H2_R1.H1 := by
  intro h5 h6 b e hb he hsmooth F hterm
  rcases hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact h5 e h he hsmooth hterm
  · exact h6 e h he hsmooth hterm

end OMA.R_oeis_a175424_R1_H2_R1_H1_R1
