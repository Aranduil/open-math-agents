import OMAStatements.S_oeis_a393173
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A393173 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26685
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a393173.lean

open PowerSeries
namespace InverseParity
private abbrev S := PowerSeries (ZMod 2)
private noncomputable def δ (U : S) : S := X * derivative (ZMod 2) U

private lemma act (U : S) (n : ℕ) :
    coeff n (δ U) = ((n%2:ℕ):ZMod 2) * coeff n U := by
  rw [ZMod.natCast_mod]
  cases n <;> simp [δ,coeff_derivative,mul_comm]

private lemma inverse_diff {U V : S} (h : U*V=1) :
    δ U * V + U * δ V = 0 := by
  have e := congrArg (derivative (ZMod 2)) h
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at e
  unfold δ
  linear_combination X * e

-- In characteristic two A² = A - X characterizes the desired support
-- in positive degrees, by halving an even degree at each step.
theorem support {A : S} (h : A^2 = A-X) (n : ℕ) (p : 0<n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n=2^k := by
  have sq : expand 2 (by decide) A = A^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=A))
  have t : A=expand 2 (by decide) A + X := (sub_eq_iff_eq_add.mp (sq.trans h).symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) t
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases l : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg l,add_zero] at e
    by_cases d : 2 ∣ n
    · rw [if_pos d] at e
      rw [e]
      have t₁ := ih (n/2) (by omega) (by omega)
      refine t₁.trans ?_
      constructor
      · rintro ⟨k,w⟩; exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,w⟩
        · simp [l] at w
        rw [pow_succ] at w; exact ⟨k,by omega⟩
    · rw [if_neg d] at e
      rw [e]
      constructor
      · intro z; contradiction
      rintro ⟨_|k,w⟩
      · simp [l] at w
      rw [pow_succ] at w
      omega

end InverseParity
open InverseParity in
theorem OMA.solution : type_of% @OMA.S_oeis_a393173.main := by
  intro F h0 hz
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  let A := f F
  let I (n : ℕ) := f (Ring.inverse (F - ((n^2:ℕ):PowerSeries ℤ)*X))
  have inv (n : ℕ) : (A-((n%2:ℕ):S)*X)*I n = 1 := by
    have unit : IsUnit (F-((n^2:ℕ):PowerSeries ℤ)*X) :=
      isUnit_iff_constantCoeff.mpr (by simp [h0])
    have e := congrArg f (Ring.mul_inverse_cancel _ unit)
    have h : ((n^2:ℕ):S) = (n%2:ℕ) := by
      rw [← map_natCast (C (R:=ZMod 2)),← map_natCast (C (R:=ZMod 2)),
        ZMod.natCast_mod, Nat.cast_pow]
      have z : ∀ x : ZMod 2, x^2=x := by decide
      rw [z]
    rw [map_mul,map_sub,map_mul,map_natCast,h,map_one,show f X = X by simp [f]] at e
    exact e
  have b : A*I 0=1 := by simpa using inv 0
  have d : (A-X)*I 1=1 := by simpa using inv 1
  have zero (n : ℕ) (hn : 0<n) : coeff n (I (n%2))=0 := by
    have e : I (n%2) = I n := by
      have h := inv (n%2)
      rw [Nat.mod_mod] at h
      linear_combination I n * h - I (n%2) * inv n
    rw [e,coeff_map,hz n hn,map_zero]
  -- Euler differentiation selects the odd-degree part in characteristic two.
  have od : δ (I 1)=0 := by
    ext n
    rw [act,map_zero]
    by_cases p : n%2=0
    · simp [p]
    · have q := zero n (by omega)
      rw [show n%2=1 by omega] at q
      rw [q,mul_zero]
  have ev : δ (I 0)=I 0-1 := by
    ext n
    rw [act,map_sub,coeff_one]
    by_cases hn : n=0
    · subst n
      have h := congrArg constantCoeff b
      have e : constantCoeff A = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff,h0,map_one]
      simp [e] at h
      simp [coeff_zero_eq_constantCoeff,h]
    rw [if_neg hn,sub_zero]
    by_cases p : n%2=0
    · have q := zero n (by omega)
      rw [p] at q
      rw [q,mul_zero]
    · simp [show n%2=1 by omega]
  have a : δ A = X := by
    have q := inverse_diff d
    rw [od,mul_zero,add_zero] at q
    have z : δ (A-X) = 0 := by linear_combination (A-X)*q - δ (A-X)*d
    simpa [δ,mul_sub,sub_eq_zero] using z
  have t := inverse_diff b
  rw [a,ev] at t
  have eq : A^2=A-X := by
    have two : (2:S)=0 := by
      rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
    linear_combination -A * t + (A+X) * b + X * two
  intro n hn
  rw [← ZMod.intCast_eq_one_iff_odd, ← support eq n hn]
  simp [A,f]
