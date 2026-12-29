import OMAStatements.S_oeis_a393173
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Source: https://oeis.org/A393173 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26685
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/128779

namespace Dyadic393
open PowerSeries
noncomputable section
abbrev PS := PowerSeries ℤ
def test (A : PS) (n : ℕ) := Ring.inverse (A - ((n^2 : ℕ) : PS) * X)

variable {A : PS} (h0 : constantCoeff A = 1)
    (hz : ∀ n : ℕ, 1 ≤ n → coeff n (test A n) = 0)

include h0 hz in
/-- In characteristic dividing four the two inverse series have complementary
supports, apart from their constant coefficients. This determines a quadratic
identity for the original series. -/
theorem quadratic (R : Type) [CommRing R] (h4 : (4:R) = 0) :
    let F := PowerSeries.map (Int.castRingHom R) A
    F^2 - 2*X*F - F + X = 0 := by
  let f := PowerSeries.map (Int.castRingHom R)
  let F := f A
  let B := f (test A 0)
  let D := f (test A 1)
  have unit (n : ℕ) : (F - ((n^2:ℕ) : PowerSeries R) * X) * f (test A n) = 1 := by
    have u : IsUnit (A - ((n^2:ℕ) : PS) * X) := by
      rw [isUnit_iff_constantCoeff]; simp [h0]
    have q := congrArg f (Ring.mul_inverse_cancel _ u)
    rw [map_mul,map_sub,map_mul,map_natCast,map_one,show f X = X by simp [f]] at q
    exact q
  have b : F*B = 1 := by simpa [B] using unit 0
  have d : (F-X)*D = 1 := by simpa [D] using unit 1
  have ueq {U V W : PowerSeries R} (a : U*V=1) (e : U*W=1) : V=W := by
    calc
      V = V*(U*W) := by rw [e,mul_one]
      _ = U*V*W := by ring
      _ = W := by rw [a,one_mul]
  have four : (4:PowerSeries R) = 0 := by rw [← map_ofNat (C (R:=R)),h4,map_zero]
  have z (n : ℕ) (hn : 1 ≤ n) : coeff n (f (test A n)) = 0 := by
    simp [f,coeff_map,hz n hn]
  have be (n : ℕ) (hn : n%2 = 0) : coeff n B = coeff n (1 : PowerSeries R) := by
    by_cases e : n = 0
    · subst n
      have a : constantCoeff F = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, h0, map_one]
      have l := congrArg constantCoeff b
      simpa [coeff_zero_eq_constantCoeff,a] using l
    obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2,by omega⟩
    have h := unit (2*m)
    rw [Nat.cast_pow, Nat.cast_mul,Nat.cast_ofNat,mul_pow,show (2:PowerSeries R)^2 = 4 by ring,
      four,zero_mul,zero_mul,sub_zero] at h
    rw [ueq b h,z _ (by omega),coeff_one,if_neg e]
  have od (n : ℕ) (hn : n%2 = 1) : coeff n D = 0 := by
    obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2,by omega⟩
    have h := unit (2*m+1)
    have sq : (((2*m+1)^2:ℕ):PowerSeries R) = 1 := by
      push_cast
      rw [show (2*(m:PowerSeries R)+1)^2=4*((m:PowerSeries R)^2+m)+1 by ring,four,zero_mul,zero_add]
    rw [sq,one_mul] at h
    rw [ueq d h,z _ (by omega)]
  have rel : D - B = X * (B*D) := by linear_combination B*d - D*b
  have key : B + X*D = 1 := by
    ext n
    cases n with
    | zero => simp only [map_add,coeff_zero_X_mul,add_zero,be 0 rfl]
    | succ n =>
      rw [map_add,coeff_succ_X_mul]
      by_cases he : n%2=1
      · rw [od n he,add_zero,be _ (by omega)]
      have prod : coeff n ((B-1)*D) = 0 := by
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨i,j⟩ hij
        have h : i+j=n := by simpa using hij
        change coeff i (B-1) * coeff j D = 0
        by_cases hi : i%2=0
        · rw [map_sub,be i hi,sub_self,zero_mul]
        · rw [od _ (by omega),mul_zero]
      rw [sub_mul,one_mul,map_sub,sub_eq_zero] at prod
      have h := congrArg (coeff (n+1)) rel
      rw [map_sub, od _ (by omega),coeff_succ_X_mul,prod] at h
      rw [← h, coeff_one,if_neg (by omega)]
      ring
  have v : F*(1-X*D) = 1 := by rw [show 1-X*D=B by linear_combination -key,b]
  change F^2 - 2*X*F - F + X = 0
  linear_combination (F-X)*v + F*X*d

private theorem sqCoeff (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F^2) = if 2 ∣ n then coeff (n/2) F else 0 := by
  have h : expand 2 (by decide) F = F^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=F))
  rw [←h,coeff_expand]

include h0 hz in
theorem parity (n : ℕ) (hn : 1 ≤ n) : Odd (coeff n A) ↔ ∃ k : ℕ, n = 2^k := by
  let F := PowerSeries.map (Int.castRingHom (ZMod 2)) A
  have h : F^2 - 2*X*F - F + X = 0 := quadratic h0 hz (ZMod 2) (by decide)
  have h2 : (2:PowerSeries (ZMod 2)) = 0 := by
    rw [←map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
  rw [h2,zero_mul,zero_mul,sub_zero] at h
  have eq : F = F^2+X := by linear_combination -h
  have iffcast : Odd (coeff n A) ↔ coeff n F = 1 := by
    rw [show coeff n F = ((coeff n A:ℤ):ZMod 2) from coeff_map _ _ _]
    rcases Int.even_or_odd (coeff n A) with he|ho
    · obtain ⟨t,ht⟩ := he
      rw [ht]
      simp [← two_mul, show (2:ZMod 2)=0 by decide]
    · refine iff_of_true ho ?_
      obtain ⟨t,ht⟩ := ho
      rw [ht];push_cast;rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  rw [iffcast]
  clear iffcast
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) eq
    rw [map_add, sqCoeff,coeff_X] at e
    by_cases h1 : n = 1
    · exact iff_of_true (by simpa [h1] using e) ⟨0,by simpa⟩
    by_cases he : 2 ∣ n
    · rw [if_pos he,if_neg h1,add_zero] at e
      rw [e]
      refine Iff.trans (ih (n/2) (by omega) (by omega)) ?_
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k+1, by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,hk⟩
        · simp [h1] at hk
        · rw [pow_succ] at hk
          exact ⟨k,by omega⟩
    · rw [if_neg he,if_neg h1,add_zero] at e
      rw [e]
      refine iff_of_false zero_ne_one ?_
      rintro ⟨_|k,hk⟩
      · simp [h1] at hk
      · rw [pow_succ] at hk; omega

end
end Dyadic393

theorem OMA.solution : type_of% @OMA.S_oeis_a393173.main := by
  intro A h0 hz n hn
  exact Dyadic393.parity h0 hz n hn
