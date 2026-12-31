import OMAStatements.S_oeis_a141117
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
open PowerSeries

-- Source: https://oeis.org/A141117 (Paul D. Hanna)
-- Source: https://doi.org/10.5281/zenodo.22026845 (Yuan Chi)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/24407 (@Volkopat)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/150415 (@matteson)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a141117.lean
-- We retain the rational candidate. The comparison now uses the
-- individual summands of the power series substitution directly.

lemma van {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    constantCoeff (subst g f) = 0 := constantCoeff_subst_eq_zero hg _ hf

abbrev R := PowerSeries (ZMod 4)
def Near (n : ℕ) (a b : R) := ∀ i<n, coeff i a = coeff i b

lemma congrSub {f g a b : R} {n} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (p : Near n a b) (q : Near n f g) : Near n (subst a f) (subst b g) := by
  intro i hi
  rw [coeff_subst' (.of_constantCoeff_zero' ha),coeff_subst' (.of_constantCoeff_zero' hb)]
  apply finsum_congr
  intro j
  have e : X^n ∣ a-b := X_pow_dvd_iff.mpr fun k hk => by rw [map_sub,p k hk,sub_self]
  have h := X_pow_dvd_iff.mp (e.trans (sub_dvd_pow_sub_pow a b j)) i hi
  rw [map_sub,sub_eq_zero] at h
  rw [h]
  by_cases u : j<n
  · rw [q j u]
  · rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hb) j) i (by omega)]
    simp

noncomputable def H : R := (X+X^2-X^3) * Ring.inverse (1+X^3)
lemma unit {u : R} (e : constantCoeff u = 1) : IsUnit u :=
  isUnit_iff_constantCoeff.mpr (e ▸ isUnit_one)
lemma frac : H*(1+X^3) = X+X^2-X^3 := by
  rw [H,mul_assoc,Ring.inverse_mul_cancel _ (unit (by simp)),mul_one]
lemma h0 : constantCoeff H = 0 := by simp [H]
lemma four : (4:R) = 0 := by
  rw [show (4:R)=C 4 from rfl,show (4:ZMod 4)=0 by decide,map_zero]

-- Evaluate H on a rational series U=P/Q by clearing Q^3 once.
lemma evaluate {U P Q S A : R} (z : constantCoeff U = 0) (q : constantCoeff Q = 1)
    (h : U*Q=P) (e : P*(Q^2+P*Q-P^2)*S = A*(Q^3+P^3)) : subst U H * S = A := by
  have a := HasSubst.of_constantCoeff_zero' z
  have b := congrArg (subst U) frac
  have o : subst U (1:R) = 1 := by rw [← coe_substAlgHom a,map_one]
  simp only [subst_mul a,subst_sub a,subst_add a,subst_X a,subst_pow a,o] at b
  have c : subst U H * (Q^3+P^3) = P*(Q^2+P*Q-P^2) := by
    rw [← h]; linear_combination Q^3*b
  apply (unit (u:=Q^3+P^3) (by simp [← h,z,q])).mul_right_cancel
  rw [mul_right_comm,c,e]

lemma twice : subst H H * (1-X^3) = X + 2*X^2 + X^4 := by
  apply evaluate h0 (by simp) frac
  linear_combination (-X^12+X^11-X^10-2*X^9-X^8-3*X^5-2*X^4)*four

lemma fixed : H = X + X * subst (subst H H) H := by
  have c : subst (subst H H) H * (1+X^3) = X-X^2-X^3 := by
    apply evaluate (van h0 h0) (by simp) twice
    linear_combination (-X^11-X^9-3*X^8-4*X^7-4*X^6-5*X^5+X^3+X^2)*four
  apply (unit (u:=1+X^3) (by simp)).mul_right_cancel
  rw [frac,add_mul,mul_assoc,c]
  ring

lemma unique (f : R) (z : constantCoeff f = 0) (e : f = X + X * subst (subst f f) f) :
    f = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [z,h0]
    | succ n =>
      have p := congrSub z h0 ih ih
      have q := congrSub (van z z) (van h0 h0) p ih n (by omega)
      rw [e,fixed,map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,q]

def pattern (n : ℕ) : ZMod 4 := if n=1 then 1 else if 3∣n then 0 else 2

lemma second : subst H H = mk pattern := by
  apply (unit (u:=1-X^3) (by simp)).mul_right_cancel
  rw [twice]
  ext n
  rw [map_add,map_add,coeff_X,show (2:R)=C 2 from rfl,coeff_C_mul,coeff_X_pow,
    coeff_X_pow,mul_sub,mul_one,map_sub,coeff_mul_X_pow',coeff_mk,coeff_mk]
  rcases n with _|_|_|_|_|n
  all_goals first | decide | (unfold pattern; split_ifs <;> first | omega | decide)

theorem OMA.solution : type_of% @OMA.S_oeis_a141117.main := by
  rintro G _ z e rfl
  have t := van z z
  constructor
  · have g : coeff 1 G = 1 := by
      rw [e,map_add,coeff_X,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,van z t]
      simp
    have s := HasSubst.of_constantCoeff_zero' z
    have b := congrArg (subst G) e
    rw [subst_add s,subst_mul s,subst_X s] at b
    rw [b,map_add,g,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ,z,van (van z t) z]
  let φ := Int.castRingHom (ZMod 4)
  have v : PowerSeries.map φ (subst G G) = mk pattern := by
    have a := congrArg (PowerSeries.map φ) e
    simp only [map_add,map_mul,map_X] at a
    simp only [PowerSeries.map] at a ⊢
    have s := HasSubst.of_constantCoeff_zero' z
    rw [map_subst (.of_constantCoeff_zero' t),map_subst s] at a
    have u := unique (PowerSeries.map φ G) (by rw [←coeff_zero_eq_constantCoeff_apply]; simp [z]) a
    rw [map_subst s,←second,←u]
    rfl
  intro n hn
  have h := congrArg (coeff n) v
  rw [coeff_map,coeff_mk] at h
  have q := ZMod.val_intCast (n:=4) (coeff n (subst G G))
  change ((φ (coeff n (subst G G))).val:ℤ) = _ at q
  rw [h] at q
  change _ = coeff n (subst G G) % 4 at q
  rw [←q]
  constructor <;> intro d <;> simp [pattern,d,show n ≠ 1 by omega]
  all_goals decide
