import OMAReductions.R_oeis_a175403_R1
import Mathlib

/-
# A175403, powers of five and classes of exponents

Credit: @retiredrats
Sources: https://oeis.org/A175403, https://oeis.org/A008839,
https://oeis.org/A020665 and @perturbedmuffin's R1.

At width w, the last w decimal digits of 5^e encode the
fractional part of 5^(e-w)/2^w. A zero in position w therefore
amounts to a small residue modulo a power of two.
Among sixteen lifts of any exponent modulo 2^(m-2), one
always gives a residue below one sixteenth at width m+4.
The remaining sufficient criterion uses only widths up to
half the exponent, so it might be stronger than the claim.
-/

namespace OMA.R_oeis_a175403_R1_H3_R2

/-- This includes exponents below the required threshold of 87. -/
def H1 : Prop :=
  ∀ e : ℕ, 59 ≤ e → e < 524288 → 0 ∈ Nat.digits 10 (5^e)

/-- The w-th digit from the right is zero exactly when a power of
five lies in the initial tenth of the residues modulo 2^w. -/
def H2 : Prop :=
  ∀ w e : ℕ, 1 ≤ w → 2*w ≤ e →
    ((5^e/10^(w-1))%10 = 0 ↔ 10*(5^(e-w)%2^w) < 2^w)

/-- Eliminate at least one lift out of sixteen with every four
added binary digits of the exponent. The residue bound is stricter
than required for a decimal zero. -/
def H3 : Prop :=
  ∀ m v : ℕ, 4 ≤ m →
    ∃ j : ℕ, j < 16 ∧ 5^(v + 2^(m-2)*j)%2^(m+4) < 2^m

/-- Only exponents surviving all the one-in-sixteen deletions remain.
It would suffice to hit the gap between one sixteenth and one tenth
at some scale in the lower half of the digits indexed by e. -/
def H4 : Prop :=
  ∀ e : ℕ, 524288 ≤ e →
    (∀ m : ℕ, 4 ≤ m → 2*(m+4) ≤ e →
      let v := e-(m+4)
      2^m ≤ 5^v%2^(m+4) ∧
        ∃ j : ℕ, 1 ≤ j ∧ j < 16 ∧ 5^(v + 2^(m-2)*j)%2^(m+4) < 2^m) →
    ∃ w : ℕ, 8 ≤ w ∧ 2*w ≤ e ∧ 10*(5^(e-w)%2^w) < 2^w

lemma digit {n i : ℕ} (lo : 10^i ≤ n) (zero : n/10^i%10=0) :
    0 ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [← e]
  exact List.getElem_mem h

lemma found (testDigits : H2) (w e : ℕ) (hw : 1 ≤ w) (he : 2*w ≤ e)
    (small : 10*(5^(e-w)%2^w) < 2^w) : 0 ∈ Nat.digits 10 (5^e) := by
  have b : 10^w ≤ 5^e := by
    have u := Nat.pow_le_pow_left (by decide : 10 ≤ 5^2) w
    rw [← pow_mul] at u
    exact u.trans (Nat.pow_le_pow_right (by decide) he)
  exact digit ((Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le w 1)).trans b)
    ((testDigits w e hw he).mpr small)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a175403_R1.H3 := by
  intro finitePart testDigits liftOne tail e he
  by_cases early : e < 524288
  · exact finitePart _ (by omega) early
  by_contra bad
  have survivor (m : ℕ) (hm : 4 ≤ m) (lim : 2*(m+4) ≤ e) :
      let v := e-(m+4)
      2^m ≤ 5^v%2^(m+4) ∧
        ∃ j : ℕ, 1 ≤ j ∧ j < 16 ∧ 5^(v + 2^(m-2)*j)%2^(m+4) < 2^m := by
    let v := e-(m+4)
    have high : 2^m ≤ 5^v%2^(m+4) := by
      by_contra! low
      apply bad
      apply found testDigits (m+4) e (by omega) lim
      change 10*(5^v%2^(m+4)) < 2^(m+4)
      conv => rhs;rw [pow_add]
      norm_num only [show (2:ℕ)^4=16 by decide]
      omega
    obtain ⟨j,lt,q⟩ := liftOne m v hm
    have ne : j ≠ 0 := by
      rintro rfl
      rw [mul_zero,add_zero] at q
      exact not_lt.mpr high q
    exact ⟨high,j,by omega,lt,q⟩
  obtain ⟨w,hw,bound,small⟩ := tail e (by omega) survivor
  exact bad (found testDigits w e (by omega) bound small)

end OMA.R_oeis_a175403_R1_H3_R2
