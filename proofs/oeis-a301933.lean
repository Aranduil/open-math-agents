import OMAStatements.S_oeis_a301933
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Problem: A301933: G.f. A(x) satisfies: A(x) = x*(1 + 4*A(x)*A'(x)) / (1 + A(x)*A'(x)).
-- Upstream: statements/oeis-a301933.lean (declaration OMA.S_oeis_a301933.main)
-- Credit: @sun-jiao (statement and characteristic-two approach noted by @anmolspace)
-- Source: https://oeis.org/A301933 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/13953 (@luciusacarr)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/329023 (@bobcy2015)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a301933.lean
-- Changes by @StarrySky123123: replace the coefficient recursion by a
-- contraction, with existence and uniqueness over any commutative ring.

namespace Differential
open PowerSeries OMA.S_oeis_a301933
noncomputable section

variable {R : Type*} [CommRing R]
def step (A : PowerSeries R) := X + (4*X-A)*A*derivative R A

lemma preserves {A : PowerSeries R} (ha : X ∣ A) : X ∣ step A :=
  dvd_add dvd_rfl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)

lemma gain {A B : PowerSeries R} (ha : X ∣ A) (hb : X ∣ B) {n : ℕ}
    (d : X^(n+1) ∣ A-B) : X^(n+2) ∣ step A - step B := by
  have u : X ∣ 4*X-A := dvd_sub (dvd_mul_left _ _) ha
  have v : X^n ∣ derivative R (A-B) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_derivative,X_pow_dvd_iff.mp d (i+1) (by omega),zero_mul]
  have e : step A - step B = (A-B)*(4*X-A-B)*derivative R B +
      derivative R (A-B)*((4*X-A)*A) := by
    rw [step,step,map_sub]
    ring
  rw [e]
  apply dvd_add
  · rw [pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul d (dvd_sub u hb)) _
  · rw [pow_add,pow_two]
    exact mul_dvd_mul v (mul_dvd_mul u ha)

theorem unique {A B : PowerSeries R} (ha : X ∣ A) (hb : X ∣ B)
    (f : step A = A) (g : step B = B) : A=B := by
  have h (n : ℕ) : X^(n+1) ∣ A-B := by
    induction n with
    | zero => rw [pow_one];exact dvd_sub ha hb
    | succ n ih => simpa only [f,g] using gain ha hb ih
  ext n
  have := X_pow_dvd_iff.mp (h n) n (by omega)
  rwa [map_sub,sub_eq_zero] at this

theorem build : ∃ A : PowerSeries R, X ∣ A ∧ step A = A := by
  let t := fun n : ℕ => step^[n] (0:PowerSeries R)
  have it (n : ℕ) : t (n+1) = step (t n) := Function.iterate_succ_apply' _ _ _
  have z (n : ℕ) : X ∣ t n := by
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => rw [it]; exact preserves ih
  have same (n k : ℕ) : X^(n+1) ∣ t n - t (n+k) := by
    induction n with
    | zero => rw [pow_one];exact dvd_sub (z _) (z _)
    | succ n ih =>
      rw [show n+1+k=n+k+1 by omega,it n,it (n+k)]
      exact gain (z _) (z _) ih
  let A := mk (fun n => coeff n (t n))
  have close (n : ℕ) : X^(n+1) ∣ A-t n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,coeff_mk]
    have e := X_pow_dvd_iff.mp (same i (n-i)) i (by omega)
    rwa [Nat.add_sub_of_le (show i ≤ n by omega),map_sub] at e
  have a : X ∣ A := X_dvd_iff.mpr (by simp [A,t])
  refine ⟨A,a,?_⟩
  ext n
  have b := X_pow_dvd_iff.mp (gain a (z n) (close n)) n (by omega)
  have c := X_pow_dvd_iff.mp (close (n+1)) n (by omega)
  rw [map_sub,sub_eq_zero] at b
  rw [it,map_sub,sub_eq_zero] at c
  exact b.trans c.symm

theorem existsSeries : ∃ A, Defines A := by
  obtain ⟨A,h,e⟩ := build (R:=ℤ)
  have z := X_dvd_iff.mp h
  unfold step at e
  refine ⟨A,z,?_,?_⟩
  · have d : X^2 ∣ (4*X-A)*A*derivative ℤ A := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_sub (dvd_mul_left _ _) h) h) _
    have b := congrArg (coeff 1) e
    rw [map_add,coeff_X,X_pow_dvd_iff.mp d _ (by decide)] at b
    simpa using b.symm
  · linear_combination -e

private abbrev S := PowerSeries (ZMod 2)

private lemma second (Y : S) : derivative (ZMod 2) (derivative (ZMod 2) Y) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_zero, mul_assoc]
  push_cast
  have hz : (((n : ZMod 2) + 1 + 1) * ((n : ZMod 2) + 1)) = 0 := by
    exact (by decide : ∀ x : ZMod 2, (x+1+1)*(x+1)=0) _
  rw [hz,mul_zero]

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

end
end Differential

open PowerSeries Differential in
theorem OMA.solution : type_of% @OMA.S_oeis_a301933.main := by
  refine ⟨existsSeries,?_⟩
  intro A h n hn
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  let Y := f A
  let D := derivative (ZMod 2)
  have der : f (derivative ℤ A) = D Y := by
    ext i
    simp [f,D,Y,coeff_derivative]
  have two : (2:S) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 2)), show (2:ZMod 2)=0 by decide, map_zero]
  have a : Y+Y^2*D Y=X := by
    have b := congrArg f h.2.2
    have four : (4:S)=0 := by linear_combination 2*two
    rw [map_mul,map_add,map_one,map_mul,der,map_mul,PowerSeries.map_X,map_add,
      map_one,map_mul,map_mul,map_ofNat,four,zero_mul,zero_mul,add_zero,mul_one] at b
    simpa only [Y,pow_two,mul_add,mul_one,mul_assoc] using b
  have d : D Y=1 := by
    have b := congrArg D a
    dsimp only [D] at b ⊢
    rw [map_add,pow_two,Derivation.leibniz,Derivation.leibniz,second,
      derivative_X] at b
    simp only [smul_eq_mul] at b
    linear_combination b - Y*(derivative (ZMod 2) Y)^2*two
  have p : Y^2 = Y-X := by
    rw [d,mul_one] at a
    linear_combination -a + Y^2*two
  rw [← ZMod.intCast_eq_one_iff_odd,← ZMod.intCast_eq_one_iff_odd,← support p n hn]
  have eq : f (A*derivative ℤ A)=Y := by rw [map_mul,der,d,mul_one]
  have v := congrArg (coeff n) eq
  rw [coeff_map, Int.coe_castRingHom] at v
  change ((coeff n (A * derivative ℤ A):ℤ):ZMod 2) = coeff n Y at v
  rw [v]
  simp [Y,f]
