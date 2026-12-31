import OMAReductions.R_oeis_a175403_R1
import Mathlib

/-
# Two forced zeros among twenty-five lifts for powers of two

Credit: @retiredrats
Sources: https://oeis.org/A175403, https://oeis.org/A007377,
@perturbedmuffin's R1 and the related digit problem discussed in
https://hexagonmath.org/pdf/2612.03272v1 (which has stronger
counting bounds, not a proof of the full conjecture).

At width w, the last w decimal digits encode the fraction
(2^(e-w) mod 5^w)/5^w. The next two quinary digits range over
all 25 possibilities on 25 lifts of an exponent. At least
two lifts put the fraction below 1/10. H4 only concerns the
survivors and asks for a hit within the first quarter of the
exponent in digits. It is a sufficient condition, still open.
-/

namespace OMA.R_oeis_a175403_R1_H1_R1

def H1 : Prop :=
  ∀ e : ℕ, 87 ≤ e → e < 131072 → 0 ∈ Nat.digits 10 (2^e)

def H2 : Prop :=
  ∀ w e : ℕ, 1 ≤ w → 4*w ≤ e →
    ((2^e/10^(w-1))%10 = 0 ↔ 10*(2^(e-w)%5^w) < 5^w)

def H3 : Prop :=
  ∀ m v a : ℕ, 2 ≤ m → a < 25 →
    ∃ j : ℕ, j < 25 ∧ 2^(v + 4*5^(m-1)*j)%5^(m+2)/5^m = a

def H4 : Prop :=
  ∀ e : ℕ, 131072 ≤ e →
    (∀ m : ℕ, 2 ≤ m → 4*(m+2) ≤ e →
      let v := e-(m+2)
      2 ≤ 2^v%5^(m+2)/5^m ∧ ∃ i j : ℕ,
        1 ≤ i ∧ i < 25 ∧ 1 ≤ j ∧ j < 25 ∧ i ≠ j ∧
        2^(v+4*5^(m-1)*i)%5^(m+2)/5^m = 0 ∧
        2^(v+4*5^(m-1)*j)%5^(m+2)/5^m = 1) →
    ∃ w : ℕ, 4 ≤ w ∧ 4*w ≤ e ∧ 10*(2^(e-w)%5^w) < 5^w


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

lemma found (testDigits : H2) (w e : ℕ) (hw : 1 ≤ w) (he : 4*w ≤ e)
    (small : 10*(2^(e-w)%5^w) < 5^w) : 0 ∈ Nat.digits 10 (2^e) := by
  have b : 10^w ≤ 2^e := by
    have u := Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) w
    rw [← pow_mul] at u
    exact u.trans (Nat.pow_le_pow_right (by decide) he)
  exact digit ((Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le w 1)).trans b)
    ((testDigits w e hw he).mpr small)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a175403_R1.H1 := by
  intro initial testDigits liftAll tail e he
  by_cases early : e < 131072
  · exact initial e he early
  by_contra bad
  apply bad
  obtain ⟨w,hw,fit,hit⟩ := tail e (by omega) (by
    intro m hm lim v
    have high : 2 ≤ 2^v%5^(m+2)/5^m := by
      by_contra! low
      have small := (Nat.div_lt_iff_lt_mul (show 0 < 5^m by positivity)).mp low
      apply bad
      apply found testDigits (m+2) e (by omega) lim
      change 10*(2^v%5^(m+2)) < 5^(m+2)
      conv => rhs;rw [pow_add]
      norm_num only [show (5:ℕ)^2 = 25 by decide]
      omega
    obtain ⟨i,li,ai⟩ := liftAll m v 0 hm (by decide)
    obtain ⟨j,lj,aj⟩ := liftAll m v 1 hm (by decide)
    refine ⟨high,i,j,?_,li,?_,lj,?_,ai,aj⟩
    · by_contra! lt
      rw [show i=0 by omega,mul_zero,add_zero] at ai
      omega
    · by_contra! lt
      rw [show j=0 by omega,mul_zero,add_zero] at aj
      omega
    · rintro rfl
      omega)
  exact found testDigits w e (by omega) fit hit

end OMA.R_oeis_a175403_R1_H1_R1
