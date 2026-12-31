import OMAStatements.S_oeis_a386666
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A386666 (Paul D. Hanna), https://oeis.org/A039966
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/31922 (@Volkopat)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a386666.lean
-- The ternary coefficient argument and the map lemma are adapted from
-- the preceding proof. The order argument below works directly with
-- the defect A + A² - X, without comparing solutions of a composition.

namespace TernarySeries
open PowerSeries OMA.S_oeis_a386666
private abbrev S := PowerSeries (ZMod 3)

private lemma three : (3:S) = 0 := by
  rw [← map_ofNat (C (R:=ZMod 3)),show (3:ZMod 3)=0 by decide,map_zero]

private lemma composed (A Y : S) (z : constantCoeff Y = 0) : compPS A Y = A.subst Y := by
  ext n
  rw [compPS,coeff_mk,coeff_subst' (HasSubst.of_constantCoeff_zero' z)]
  simp only [smul_eq_mul]
  symm
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change coeff k A * coeff n (Y^k) ≠ 0 at hk
  rw [Finset.mem_coe,Finset.mem_range]
  by_contra! lt
  have d : (X:S)^k ∣ Y^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr z) k
  exact hk (by rw [X_pow_dvd_iff.mp d n lt,mul_zero])

/-- Substituting Y at least doubles a vanishing order ≥ 2. But
multiplication by F + 2X raises the order by just one. -/
private theorem vanishes (F Y : S) (hF : X^2 ∣ F) (hY : X^2 ∣ Y)
    (eq : F.subst Y = F*(F+X+X)) : F = 0 := by
  have hs : HasSubst Y := HasSubst.of_constantCoeff_zero'
    (X_dvd_iff.mp ((dvd_pow_self X (by decide : 2 ≠ 0)).trans hY))
  have all (n : ℕ) : coeff n F = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases low : n<2
      · exact X_pow_dvd_iff.mp hF _ low
      have d : X^n ∣ F := X_pow_dvd_iff.mpr ih
      have left : X^(2*n) ∣ F.subst Y := by
        obtain ⟨q,hq⟩ := d
        rw [hq,subst_mul hs,subst_pow hs,subst_X hs,pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hY n) _
      have right : X^(2*n) ∣ F*F := by
        rw [two_mul,pow_add]
        exact mul_dvd_mul d d
      have e := X_pow_dvd_iff.mp left (n+1) (by omega)
      rw [eq,mul_add,mul_add,map_add,map_add,coeff_succ_mul_X,
        X_pow_dvd_iff.mp right (n+1) (by omega),zero_add] at e
      exact (show ∀ x : ZMod 3, x+x=0 → x=0 by decide) _ e
  ext n
  rw [all,map_zero]

theorem quadratic (A : S) (z : constantCoeff A = 0) (l : coeff 1 A = 1)
    (e : A^2 = compPS A (X^2 + A^3)) : A + A^2 = X := by
  have d := X_dvd_iff.mpr z
  have dy : X^2 ∣ X^2 + A^3 :=
    dvd_add dvd_rfl ((pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 3)))
  have dz : constantCoeff (X^2 + A^3) = 0 := by simp [z]
  have h : HasSubst (X^2 + A^3) := HasSubst.of_constantCoeff_zero' dz
  rw [composed _ _ dz] at e
  apply sub_eq_zero.mp
  refine vanishes _ _ ?_ dy ?_
  · have t : X^2 ∣ A-X := by
      rw [X_pow_dvd_iff]
      intro i hi
      have : i=0 ∨ i=1 := by omega
      rcases this with rfl | rfl <;> simp [z,l]
    rw [add_sub_right_comm]
    exact dvd_add t (pow_dvd_pow_of_dvd d _)
  · rw [subst_sub h,subst_add h,subst_X h,subst_pow h,← e]
    linear_combination -A^3 * three

private lemma coeff_X_mul_eq (f : S) (n : ℕ) :
    coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  cases n <;> simp

private lemma coeff_cube_zmod3 (f : S) (n : ℕ) :
    coeff n (f ^ 3) = if n % 3 = 0 then coeff (n / 3) f else 0 := by
  have sq : expand 3 (by decide) f = f^3 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 3) 3 (by decide) (f:=f))
  simp only [← sq,coeff_expand,Nat.dvd_iff_mod_eq_zero]

lemma compPS_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : PowerSeries R) :
    PowerSeries.map φ (compPS f g) = compPS (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  ext n
  simp only [compPS, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => by rw [← map_pow, PowerSeries.coeff_map]

lemma noDigitTwo_iff_div3 (n : ℕ) :
    IsNoDigitTwoBase3 n ↔ n % 3 ≠ 2 ∧ IsNoDigitTwoBase3 (n / 3) := by
  unfold IsNoDigitTwoBase3
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · have h0 := h 0; simpa using h0
    · have hk := h (k + 1)
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at hk
      exact hk
  · rintro ⟨hn3, hdiv⟩ k
    cases k with
    | zero => simpa using hn3
    | succ r =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hdiv r

lemma noDigitTwo_zero : IsNoDigitTwoBase3 0 := fun _ => by simp

open Classical in
noncomputable def Pseries : PowerSeries (ZMod 3) :=
  PowerSeries.mk fun n => if IsNoDigitTwoBase3 n then 1 else 0

open Classical in
lemma one_add_X_mul_P3 :
    (1 + (PowerSeries.X : PowerSeries (ZMod 3))) * Pseries ^ 3 = Pseries := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_mul_eq, coeff_cube_zmod3]
  by_cases h3 : n % 3 = 0
  · rw [if_pos h3]
    have hsec : (if 1 ≤ n then PowerSeries.coeff (n - 1) (Pseries ^ 3) else 0) = 0 := by grind [coeff_cube_zmod3]
    rw [hsec, add_zero]
    simp only [Pseries, PowerSeries.coeff_mk]
    have hiff : IsNoDigitTwoBase3 (n / 3) ↔ IsNoDigitTwoBase3 n := by
      rw [noDigitTwo_iff_div3 n]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    by_cases h : IsNoDigitTwoBase3 n
    · grind
    · grind
  · by_cases h31 : n % 3 = 1
    · have h1 : 1 ≤ n := by omega
      rw [if_neg h3, zero_add, if_pos h1, coeff_cube_zmod3, if_pos (by omega)]
      simp only [Pseries, PowerSeries.coeff_mk]
      rw [show (n - 1) / 3 = n / 3 by omega]
      have hiff : IsNoDigitTwoBase3 (n / 3) ↔ IsNoDigitTwoBase3 n := by
        rw [noDigitTwo_iff_div3 n]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      by_cases h : IsNoDigitTwoBase3 n
      · grind
      · grind
    · have h32 : n % 3 = 2 := by omega
      rw [if_neg h3, zero_add]
      have hsec : (if 1 ≤ n then PowerSeries.coeff (n - 1) (Pseries ^ 3) else 0) = 0 := by grind [coeff_cube_zmod3]
      rw [hsec]
      simp only [Pseries, PowerSeries.coeff_mk]
      rw [if_neg (fun h => ((noDigitTwo_iff_div3 n).mp h).1 h32)]

open Classical in
noncomputable def Bseries : PowerSeries (ZMod 3) :=
  1 - (1 + (PowerSeries.X : PowerSeries (ZMod 3))) * Pseries

private theorem identify (A : S) (z : constantCoeff A = 0) (h : A + A^2 = X) :
    A = Bseries := by
  have pn : Pseries ≠ 0 := by
    intro hz
    have e := congrArg constantCoeff hz
    simp [Pseries,noDigitTwo_zero] at e
  have hp : (1+X)*Pseries^2=1 := by
    apply mul_right_cancel₀ pn
    rw [mul_assoc,← pow_succ,one_mul]
    exact one_add_X_mul_P3
  have e : (1-A - (1+X)*Pseries)*(1-A + (1+X)*Pseries) = 0 := by
    linear_combination h - A*three - (1+X)*hp
  rcases mul_eq_zero.mp e with he|he
  · unfold Bseries
    linear_combination -he
  · have u := congrArg constantCoeff he
    simp [z,Pseries,noDigitTwo_zero] at u
    exact False.elim ((show (1:ZMod 3)+1≠0 by decide) u)

end TernarySeries

open OMA.S_oeis_a386666 TernarySeries Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a386666.main := by
  intro A hA0 hA1 hAeq n hn
  set Am : PowerSeries (ZMod 3) := PowerSeries.map (Int.castRingHom (ZMod 3)) A
  have hAm0 : PowerSeries.constantCoeff Am = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hA0, map_zero]
  have hAm1 : PowerSeries.coeff 1 Am = 1 := by simp [Am,hA1]
  have hAmeq : Am ^ 2 = compPS Am (PowerSeries.X ^ 2 + Am ^ 3) := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 3))) hAeq
    rw [map_pow, compPS_map, map_add, map_pow, PowerSeries.map_X, map_mul, map_ofNat,
      map_pow] at hm
    have h4 : (4 : PowerSeries (ZMod 3)) = 1 := by
      rw [← map_ofNat (PowerSeries.C (R:=ZMod 3)),show (4:ZMod 3)=1 by decide,map_one]
    rwa [h4, one_mul] at hm
  have hEq : Am = Bseries := identify Am hAm0 (quadratic Am hAm0 hAm1 hAmeq)
  have hcoeff : ∀ k : ℕ, 1 ≤ k →
      ((PowerSeries.coeff k A : ℤ) : ZMod 3) =
        -((if IsNoDigitTwoBase3 k then (1 : ZMod 3) else 0) +
          (if IsNoDigitTwoBase3 (k - 1) then (1 : ZMod 3) else 0)) := by
    intro k hk
    have hc := congrArg (PowerSeries.coeff k) hEq
    rw [PowerSeries.coeff_map] at hc
    rw [show ((PowerSeries.coeff k A : ℤ) : ZMod 3) =
        (Int.castRingHom (ZMod 3)) (PowerSeries.coeff k A) from rfl, hc]
    simp only [Bseries, map_sub, PowerSeries.coeff_one, show k ≠ 0 by omega, ↓reduceIte, zero_sub,
      add_mul, one_mul, map_add, coeff_X_mul_eq, hk, Pseries, PowerSeries.coeff_mk]
  have h3n0 : IsNoDigitTwoBase3 (3 * n) ↔ IsNoDigitTwoBase3 n := by
    rw [noDigitTwo_iff_div3 (3 * n), show 3 * n / 3 = n by omega]
    simp
  have h3n1 : IsNoDigitTwoBase3 (3 * n + 1) ↔ IsNoDigitTwoBase3 n := by
    rw [noDigitTwo_iff_div3 (3 * n + 1), show (3 * n + 1) / 3 = n by omega]
    simp
  have h3nm1 : ¬ IsNoDigitTwoBase3 (3 * n - 1) := by
    intro h
    have := ((noDigitTwo_iff_div3 (3 * n - 1)).mp h).1
    omega
  have h3n2 : ¬ IsNoDigitTwoBase3 (3 * n + 2) := by
    intro h
    have := ((noDigitTwo_iff_div3 (3 * n + 2)).mp h).1
    omega
  dsimp only
  rw [hcoeff (3 * n) (by omega), hcoeff (3 * n + 1) (by omega), hcoeff (3 * n + 2) (by omega),
    show 3 * n + 1 - 1 = 3 * n by omega, show 3 * n + 2 - 1 = 3 * n + 1 by omega]
  by_cases h : IsNoDigitTwoBase3 n
  · grind
  · grind
