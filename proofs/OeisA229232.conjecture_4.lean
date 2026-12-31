import FormalConjectures.OEIS.«229232»
import Mathlib

/-! A circular ordering of finite-field units with primitive shifted products.
The graph argument follows Luo and She (arXiv:2610.06289). We verify the finite cases
using explicit certificates. A prior computational classification for all shifts is at
https://evidencepress.org/releases/sun-circular-primitive-permutation/. -/

open Fintype renaming card → fCd, bijective_iff_injective_and_card → fBI, ofFinite → fF
open Nat renaming prime_of_mem_primeFactors → primeF, card_eq_fintype_card → nCf, mod_eq_of_lt → nML, dvd_of_mem_primeFactors → dvdF, mod_lt → nMT, cast_sub → castS, mod_eq_zero_of_dvd → nMZ, le_of_dvd → nLD, cast_one → nC1, Prime → nPr, card → nCd
open Bool renaming and_eq_true → bAT
open Function renaming Injective → InjF
open List renaming mem_cons_of_mem → lMC, getD_eq_getElem → getE, mem_of_mem_tail → lMT, mem_cons_self → lMS, mem_append → lMA
open Prod renaming fst → fstP
open Real renaming sqrt → sqR, sqrt_nonneg → sqN
open Finset renaming mem_univ → inU, sum_add_distrib → sumA, mul_sum → mSum, sum_congr → sumC, sum_comm → sumW
open Equiv renaming ofBijective → ofB
open Units renaming mk0 → uM
open Fin renaming ext → extF
open Or renaming inr → inR, inl → inL

namespace SunCorrelation
open Finset

/-- The off-diagonal character correlation used in the large-field edge estimate. -/
lemma offDiag {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ)
    (hne : χ ≠ 1) {u v : F} (huv : u ≠ v) :
    ∑ x : F, χ (x-u) * star (χ (x-v)) = -1 := by
  classical
  let d := v-u
  have hd : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hχd : χ d ≠ 0 := χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hχ1 : χ (-1) ≠ 0 := χ.apply_ne_zero_iff.mpr (by simp)
  let e : F ≃ F := (Equiv.mulLeft₀ d hd).trans (Equiv.addLeft u)
  rw [← e.sum_comp (fun x : F => χ (x-u) * star (χ (x-v)))]
  have term (t : F) : χ (e t-u)*star (χ (e t-v)) =
      χ⁻¹ (-1) * (χ t * χ⁻¹ (1-t)) := by
    change χ (u+d*t-u)*star (χ (u+d*t-v)) = _
    have H : u+d*t-v = (-1)*d*(1-t) := by dsimp [d]; ring
    rw [H, add_sub_cancel_left, MulChar.star_apply']
    simp only [map_mul, MulChar.inv_apply_eq_inv']
    field_simp
  simp_rw [term]
  rw [← mSum]
  change χ⁻¹ (-1) * jacobiSum χ χ⁻¹ = -1
  rw [jacobiSum_nontrivial_inv hne,MulChar.inv_apply_eq_inv']
  field_simp

/-- Diagonal entry of the same correlation matrix. -/
lemma diag {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (u : F) :
    ∑ x : F, χ (x-u) * star (χ (x-u)) = (fCd F : ℂ)-1 := by
  classical
  have aux (x : F) : χ (x-u) * star (χ (x-u)) = if x=u then 0 else 1 := by
    split_ifs with h
    · simp [h,χ.map_zero]
    · rw [MulChar.star_apply',MulChar.inv_apply_eq_inv',mul_inv_cancel₀]
      exact χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))
  simp_rw [aux]
  have diff (x : F) : (if x=u then (0:ℂ) else 1) = 1 - (if x=u then 1 else 0) := by
    by_cases h : x=u <;> simp [h]
  simp_rw [diff]
  simp [Finset.sum_sub_distrib]
end SunCorrelation

namespace SunCorrelation
open Finset
lemma moment {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hne : χ ≠ 1)
    (w : F → ℂ) :
    (∑ x : F, (∑ u : F, w u * χ (x-u)) * star (∑ v : F, w v * χ (x-v))) +
      (∑ u : F, w u) * star (∑ v : F, w v) =
    (fCd F : ℂ) * ∑ u : F, w u * star (w u) := by
  classical
  have entry (u v : F) : (∑ x : F, χ (x-u) * star (χ (x-v))) + 1 =
      if u=v then (fCd F : ℂ) else 0 := by
    by_cases h : u=v
    · subst v; rw [diag]; simp
    · rw [offDiag χ hne h]; simp [h]
  have exchange (f : F → F → F → ℂ) :
      (∑ x, ∑ u, ∑ v, f x u v) = ∑ u, ∑ v, ∑ x, f x u v := by
    rw [sumW]; apply sumC rfl; intro u _; rw [sumW]
  simp only [star_sum,star_mul',Finset.sum_mul,mSum]
  rw [exchange,← sumA]
  apply sumC rfl
  intro u _
  rw [← sumA]
  calc
    _ = ∑ v : F, (w v*star (w u))*((∑ x : F, χ (x-v)*star (χ (x-u)))+1) := by
      apply sumC rfl
      intro v _
      rw [mul_add,mSum,mul_one]
      congr 1
      apply sumC rfl
      intro x _
      ring
    _ = _ := by simp_rw [entry]; simp [mul_ite]; ring
end SunCorrelation

namespace SunCorrelation
open Finset
lemma translate_bound {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hne : χ ≠ 1)
    (w : F → ℂ) (X : Finset F) :
    ‖∑ x ∈ X, ∑ u : F, w u * χ (x-u)‖ ^ 2 ≤
      X.card * ((fCd F : ℝ) * ∑ u : F, ‖w u‖^2) := by
  classical
  let row (x : F) := ∑ u : F, w u * χ (x-u)
  have absSq (z : ℂ) : z * star z = ((‖z‖^2 : ℝ) : ℂ) := by
    simpa only [RCLike.star_def,Complex.ofReal_pow] using Complex.mul_conj' z
  have hm := moment χ hne w
  change (∑ x, row x * star (row x)) + _ = _ at hm
  simp_rw [absSq] at hm
  have realEq : (∑ x : F, ‖row x‖^2) + ‖∑ u : F, w u‖^2 =
      (fCd F : ℝ)*(∑ u : F, ‖w u‖^2) := by exact_mod_cast hm
  have sub : (∑ x ∈ X, ‖row x‖^2) ≤ ∑ x : F, ‖row x‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => sq_nonneg _)
  change ‖∑ x ∈ X, row x‖^2 ≤ _
  calc
    _ ≤ (∑ x ∈ X, ‖row x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
    _ ≤ (X.card : ℝ)*(∑ x ∈ X, ‖row x‖^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖∑ u : F, w u‖]) (by positivity)
end SunCorrelation

namespace SunCorrelation
open Finset
lemma product_bound {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hne : χ ≠ 1)
    (X Y : Finset F) (hY : 0 ∉ Y) :
    ‖∑ x ∈ X, ∑ y ∈ Y, χ (x*y-1)‖^2 ≤
      (X.card : ℝ)*((fCd F : ℝ)*Y.card) := by
  classical
  let w (u : F) : ℂ := if u⁻¹∈Y then χ u⁻¹ else 0
  let e : F ≃ F := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  have row (x : F) : (∑ u : F, w u * χ (x-u)) = ∑ y ∈ Y, χ (x*y-1) := by
    rw [← e.sum_comp (fun u : F => w u * χ (x-u))]
    calc
      _ = ∑ y : F, if y∈Y then χ (x*y-1) else 0 := by
        apply sum_congr rfl; intro y _
        change w y⁻¹ * χ (x-y⁻¹) = _
        by_cases hy : y∈Y
        · have hy0 : y ≠ 0 := by rintro rfl; exact hY hy
          simp only [w, inv_inv,if_pos hy,← map_mul]
          congr 1
          rw [mul_sub,mul_inv_cancel₀ hy0,mul_comm]
        · simp [w,hy]
      _ = _ := by simp
  have mass : (∑ u : F, ‖w u‖^2) = (Y.card : ℝ) := by
    rw [← e.sum_comp (fun u : F => ‖w u‖^2)]
    calc
      _ = ∑ y : F, if y∈Y then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro y _
        change ‖w y⁻¹‖^2 = _
        by_cases hy : y∈Y
        · have hy0 : y ≠ 0 := by rintro rfl; exact hY hy
          have H : ‖χ y‖=1 := Complex.norm_eq_one_of_mem_rootsOfUnity
            (χ.apply_mem_rootsOfUnity (uM y hy0))
          simp [w,hy,H]
        · simp [w,hy]
      _ = _ := by simp
  simpa only [row,mass] using translate_bound χ hne w X
end SunCorrelation

namespace SunCorrelation
open Finset
lemma principal {F : Type*} [Field F] [Fintype F] (X Y : Finset F)
    (hX : 0 ∉ X) [DecidableEq F] :
    (∑ x ∈ X, ∑ y ∈ Y, (1 : MulChar F ℂ) (x*y-1)) =
      (X.card:ℂ)*Y.card - (X.filter (fun x => x⁻¹∈Y)).card := by
  classical
  have single (x : F) (hx : x∈X) (y : F) :
      (1 : MulChar F ℂ) (x*y-1) = 1 - (if y=x⁻¹ then 1 else 0) := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX hx
    by_cases he : y=x⁻¹
    · subst y; simp [hx0, MulChar.map_zero]
    · have hn : x*y-1 ≠ 0 := by intro h; apply he; field_simp; linear_combination h
      simp [he,MulChar.one_apply,isUnit_iff_ne_zero,hn]
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, (1-(if y=x⁻¹ then 1 else 0) : ℂ) :=
      sum_congr rfl (fun x hx => sum_congr rfl (fun y _ => single x hx y))
    _ = _ := by simp [sum_sub_distrib, Finset.sum_boole]
end SunCorrelation

namespace SunEdges
open Finset
variable {F : Type*} [Field F] [Fintype F]

noncomputable def hits (n : ℕ) (X Y : Finset F) : ℕ := by
  classical exact ∑ x ∈ X, (Y.filter (fun y => orderOf (x*y-1)=n)).card

/-- Count ordered pairs using a generator-indicator expansion on nonzero elements.
The principal term counts every pair except those with xy=1. -/
lemma estimate [DecidableEq F] {ι : Type*} (T : Finset ι) (ψ : ι → MulChar F ℂ)
    (c : ℂ) (weight : ι → ℂ) (n : ℕ) (hn : n ≠ 0)
    (nontriv : ∀ i∈T, ψ i ≠ 1)
    (expansion : ∀ z : F, z ≠ 0 →
      (if orderOf z = n then (1:ℂ) else 0) = c + ∑ i ∈ T, weight i * ψ i z)
    (X Y : Finset F) (hX : 0∉X) (hY : 0∉Y) :
    ‖(hits n X Y : ℂ) -
      c*((X.card:ℂ)*Y.card - (X.filter (fun x => x⁻¹∈Y)).card)‖ ≤
      (∑ i ∈ T, ‖weight i‖) *
        sqR ((X.card:ℝ)*((fCd F:ℝ)*Y.card)) := by
  classical
  have allz (z : F) : (if orderOf z = n then (1:ℂ) else 0) =
      c * (1 : MulChar F ℂ) z + ∑ i ∈ T, weight i * ψ i z := by
    by_cases h : z=0
    · subst z; simp [orderOf_zero,hn.symm,MulChar.map_zero]
    · rw [expansion z h,MulChar.one_apply (isUnit_iff_ne_zero.mpr h),mul_one]
  let s (i : ι) := ∑ x ∈ X, ∑ y ∈ Y, ψ i (x*y-1)
  have count : (hits n X Y : ℂ) =
      ∑ x ∈ X, ∑ y ∈ Y, (if orderOf (x*y-1)=n then 1 else 0) := by
    simp [hits, Finset.sum_boole]
  have ident : (hits n X Y : ℂ) =
      c*((X.card:ℂ)*Y.card-(X.filter (fun x => x⁻¹∈Y)).card) +
      ∑ i ∈ T, weight i*s i := by
    rw [count,← SunCorrelation.principal X Y hX]
    simp_rw [allz,sumA]
    congr 1
    · simp [mSum]
    · calc
        _ = ∑ x ∈ X, ∑ i ∈ T, ∑ y ∈ Y, weight i * ψ i (x*y-1) := by
          apply sum_congr rfl; intro x _; rw [sumW]
        _ = _ := by rw [sumW]; simp [s, mSum]
  rw [ident,add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ T, ‖weight i*s i‖ := norm_sum_le .. 
    _ ≤ ∑ i ∈ T, ‖weight i‖ * sqR ((X.card:ℝ)*((fCd F:ℝ)*Y.card)) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.le_sqrt_of_sq_le
      exact SunCorrelation.product_bound (ψ i) (nontriv i hi) X Y hY
    _ = _ := (Finset.sum_mul ..).symm
end SunEdges

namespace SunEdges
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma empty_rectangle {ι : Type*} (T : Finset ι) (ψ : ι → MulChar F ℂ)
    (c : ℝ) (hc : 0<c) (weight : ι → ℂ) (n : ℕ) (hn : n≠0)
    (nontriv : ∀ i∈T, ψ i ≠ 1)
    (expansion : ∀ z : F, z ≠ 0 →
      (if orderOf z = n then (1:ℂ) else 0) = (c:ℂ) + ∑ i ∈ T, weight i * ψ i z)
    (X Y : Finset F) (hX : 0∉X) (hY : 0∉Y) (empty : hits n X Y=0) :
    sqR ((X.card:ℝ)*Y.card) ≤ 1 +
      (∑ i ∈ T, ‖weight i‖)/c * sqR (fCd F) := by
  classical
  let bad := X.filter (fun x => x⁻¹∈Y)
  let t := sqR ((X.card:ℝ)*Y.card)
  let L := ∑ i∈T, ‖weight i‖
  have hx : bad.card ≤ X.card := card_filter_le ..
  have hy : bad.card ≤ Y.card := card_le_card_of_injOn (fun x : F => x⁻¹)
    (fun _ ha => (mem_filter.mp ha).2) inv_injective.injOn
  have hb : (bad.card:ℝ) ≤ t := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show bad.card^2 ≤ X.card*Y.card by simpa [sq] using Nat.mul_le_mul hx hy)
  have ht : 0 ≤ t := sqN _
  have ht2 : t^2 = (X.card:ℝ)*Y.card := Real.sq_sqrt (by positivity)
  have h0 := estimate T ψ c weight n hn nontriv expansion X Y hX hY
  rw [empty,Nat.cast_zero,zero_sub,norm_neg] at h0
  have H : c*((X.card:ℝ)*Y.card-bad.card) ≤ L*(sqR (fCd F)*t) := by
    calc
      _ ≤ |c*((X.card:ℝ)*Y.card-bad.card)| := le_abs_self _
      _ = ‖(c:ℂ)*((X.card:ℂ)*Y.card-(bad.card:ℂ))‖ := by
        norm_cast
      _ ≤ _ := by
        convert h0 using 1
        rw [show (X.card:ℝ)*((fCd F:ℝ)*Y.card) =
            (fCd F:ℝ)*((X.card:ℝ)*Y.card) by ring,Real.sqrt_mul (by positivity)]
  change t ≤ 1+L/c*sqR (fCd F)
  by_cases h : t=0
  · rw [h]; have hl : 0 ≤ L := sum_nonneg (fun _ _ => norm_nonneg _)
    positivity
  have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm h)
  rw [← ht2] at H
  have lower := mul_le_mul_of_nonneg_left hb hc.le
  have fin : c*t ≤ c+L*sqR (fCd F) := by
    apply le_of_mul_le_mul_right (a := t) _ ht'
    nlinarith only [H,lower]
  field_simp [hc.ne']
  linarith
end SunEdges

namespace SunRamanujan
open Finset
abbrev P (n : ℕ) := {p // p ∈ n.primeFactors}
abbrev Digits (n : ℕ) := (p : P n) → Fin p.val
def zeroDigit (n : ℕ) : Digits n := fun p => ⟨0, Nat.pos_of_mem_primeFactors p.property⟩
def frequency {n : ℕ} (a : Digits n) : ℕ := ∑ p, (n/p.val)*(a p).val
def weight (p j : ℕ) : ℚ := (if j = 0 then 1 else 0) - (p : ℚ)⁻¹
def coeff {n : ℕ} (a : Digits n) : ℚ := ∏ p, weight p.val (a p).val
def density (n : ℕ) : ℚ := (n.totient : ℚ)/n

lemma coeff_zero {n : ℕ} (hn : 0 < n) : coeff (zeroDigit n) = density n := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h₀ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [coeff, zeroDigit, weight, if_true, density]
  rw [h, mul_div_cancel_left₀ _ h₀]
  exact Finset.prod_attach n.primeFactors (fun p : ℕ => 1 - (p : ℚ)⁻¹)

lemma sum_abs_weight {p : ℕ} (hp : nPr p) :
    ∑ j : Fin p, |weight p j.val| = 2*(1-(p : ℚ)⁻¹) := by
  have h₂ : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0 : ℚ) < p := by linarith
  let z : Fin p := ⟨0,hp.pos⟩
  have hw (j : Fin p) : |weight p j.val| =
      (if j = z then 1-2*(p : ℚ)⁻¹ else 0) + (p : ℚ)⁻¹ := by
    by_cases he : j = z
    · subst j
      have hi : (p : ℚ)⁻¹ ≤ 1 := (inv_le_one₀ h₀).mpr (by linarith)
      simp [z, weight,abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
    · have hj : j.val ≠ 0 := fun h => he (extF h)
      simp [weight,he,hj,abs_of_nonneg (inv_nonneg.mpr h₀.le)]
  simp_rw [hw]
  simp [sumA, h₀.ne']
  ring

lemma sum_abs_coeff {n : ℕ} (hn : 0 < n) :
    ∑ a : Digits n, |coeff a| = density n * 2^n.primeFactors.card := by
  classical
  simp only [coeff, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (p : P n) (j : Fin p.val) => |weight p.val j.val|)]
  simp_rw [fun (p : P n) => sum_abs_weight (primeF p.property)]
  rw [Finset.prod_mul_distrib, ← coeff_zero hn]
  simp [coeff,weight,zeroDigit,mul_comm]

lemma frequency_injective {n : ℕ} (hn : 0 < n) :
    InjF (fun a : Digits n => (frequency a : ZMod n)) := by
  classical
  intro a b h
  funext p
  let m := ∏ q ∈ (Finset.univ.erase p), q.val
  have hpq : p.val.Coprime m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (primeF p.property)
      (primeF q.property)).mpr (fun he =>
        (Finset.mem_erase.mp hq).1 (Subtype.ext he.symm))
  have hmul (c : Digits n) :
      ((frequency c : ZMod n) * m) = ((n/p.val*(c p).val*m : ℕ) : ZMod n) := by
    simp only [frequency, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single p]
    · push_cast
      rfl
    · intro q _ hq
      have hqm : q.val ∣ m := Finset.dvd_prod_of_mem (fun q : P n => q.val)
        (Finset.mem_erase.mpr ⟨hq,inU q⟩)
      obtain ⟨k,hk⟩ := hqm
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      use (c q).val*k
      rw [hk, show n/q.val*(c q).val*(q.val*k) = (n/q.val*q.val)*((c q).val*k) by ring,
        Nat.div_mul_cancel (dvdF q.property)]
    · simp
  have he := (hmul a).symm.trans ((congrArg (fun x : ZMod n => x*(m : ZMod n)) h).trans (hmul b))
  rw [ZMod.natCast_eq_natCast_iff, Nat.mul_assoc,Nat.mul_assoc] at he
  have hd := dvdF p.property
  have hm : n/p.val*p.val = n := Nat.div_mul_cancel hd
  have hc : n/p.val ≠ 0 := by intro hz; rw [hz,zero_mul] at hm; omega
  have ht : (a p).val*m ≡ (b p).val*m [MOD p.val] :=
    Nat.ModEq.mul_left_cancel' hc (hm.symm ▸ he : _ ≡ _ [MOD n/p.val*p.val])
  exact extF (by simpa [Nat.ModEq, nML (a p).isLt, nML (b p).isLt]
    using Nat.ModEq.cancel_right_of_coprime hpq ht)

lemma local_sum {p : ℕ} (hp : nPr p) (z : ℂ) (hz : z^p=1) :
    ∑ j : Fin p, (weight p j.val : ℂ) * z^j.val = if z=1 then 0 else 1 := by
  classical
  let j₀ : Fin p := ⟨0,hp.pos⟩
  have hterm (j : Fin p) : (weight p j.val : ℂ) * z^j.val =
      (if j = j₀ then 1 else 0) - (p : ℂ)⁻¹*z^j.val := by
    by_cases he : j = j₀
    · subst j; simp [j₀,weight]
    · have hj : j.val ≠ 0 := fun h => he (extF h)
      simp [weight,he,hj]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← mSum, Fin.sum_univ_eq_sum_range]
  by_cases he : z=1
  · subst z
    have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [hp₀]
  · have hg := geom_sum_mul z p
    rw [hz,sub_self,mul_eq_zero] at hg
    simp [he, hg.resolve_right (sub_ne_zero.mpr he)]

lemma expansion {G : Type*} [Monoid G] (χ : G →* ℂ) (hχ : InjF χ)
    (x : G) {n : ℕ} (hn : 0<n) (hx : x^n=1) :
    (if orderOf x=n then (1:ℂ) else 0) =
    ∑ a : Digits n, (coeff a : ℂ) * χ x ^ frequency a := by
  classical
  have hfactor (p : P n) : (χ x ^ (n/p.val)) ^ p.val = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel (dvdF p.property),← map_pow,hx,map_one]
  have hl (p : P n) : (∑ j : Fin p.val, (weight p.val j.val : ℂ) *
      (χ x ^ (n/p.val))^j.val) = (if χ x^(n/p.val)=1 then 0 else 1) :=
    local_sum (primeF p.property) _ (hfactor p)
  have he (a : Digits n) : (coeff a : ℂ) * χ x ^ frequency a =
      ∏ p, ((weight p.val (a p).val : ℂ) * (χ x^(n/p.val))^(a p).val) := by
    simp only [coeff,frequency,Rat.cast_prod,Finset.prod_mul_distrib,← pow_mul, Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (p : P n) (j : Fin p.val) =>
    (weight p.val j.val : ℂ)*(χ x^(n/p.val))^j.val)]
  simp_rw [hl]
  by_cases ho : orderOf x = n
  · rw [if_pos ho]
    symm
    apply Finset.prod_eq_one
    intro p _
    have hp := primeF p.property
    have ht : χ x^(n/p.val) ≠ 1 := by
      intro h
      rw [← map_pow] at h
      have hd := orderOf_dvd_of_pow_eq_one (hχ (h.trans χ.map_one.symm))
      rw [ho] at hd
      exact (Nat.div_lt_self hn hp.one_lt).not_ge
        (nLD (Nat.div_pos (nLD hn (dvdF p.property)) hp.pos) hd)
    simp [ht]
  · rw [if_neg ho]
    symm
    by_contra h
    apply ho
    apply orderOf_eq_of_pow_and_pow_div_prime hn hx
    intro q hq hqd hpow
    let p : P n := ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqd,hn.ne'⟩⟩
    have hz : χ x^(n/p.val) = 1 := by rw [← map_pow,show p.val=q from rfl,hpow,map_one]
    exact h (Finset.prod_eq_zero (inU p) (if_pos hz))

def nonzeroDigits (n : ℕ) : Finset (Digits n) := Finset.univ.erase (zeroDigit n)

lemma sum_abs_nonzero {n : ℕ} (hn : 0<n) :
    ∑ a ∈ nonzeroDigits n, |coeff a| = density n * (2^n.primeFactors.card-1) := by
  have h := Finset.sum_erase_add Finset.univ (fun a : Digits n => |coeff a|)
    (inU (zeroDigit n))
  rw [sum_abs_coeff hn, coeff_zero hn, abs_of_nonneg (show 0 ≤ density n by unfold density; positivity)] at h
  unfold nonzeroDigits
  linarith

lemma finite_field_expansion (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ χ : MulChar F ℂ,
      (∀ a ∈ nonzeroDigits (fCd Fˣ), χ ^ frequency a ≠ 1) ∧
      ∀ z : F, z ≠ 0 →
      (if orderOf z = fCd Fˣ then (1:ℂ) else 0) =
        (density (fCd Fˣ) : ℂ) +
        ∑ a ∈ nonzeroDigits (fCd Fˣ), (coeff a : ℂ) * (χ ^ frequency a) z := by
  classical
  let n := fCd Fˣ
  have hn : 0<n := Fintype.card_pos
  let _ : NeZero n := ⟨hn.ne'⟩
  let e : Fˣ ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq
    ((nCf).trans (Complex.card_rootsOfUnity n).symm)
  let c : Fˣ →* ℂ := (Units.coeHom ℂ).comp ((rootsOfUnity n ℂ).subtype.comp e.toMonoidHom)
  have hc : InjF c := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  let χ := MulChar.ofUnitHom c.toHomUnits
  have he (x : Fˣ) (k : ℕ) : (χ^k) (x:F) = c x ^ k := by
    simp only [χ,MulChar.pow_apply_coe,MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits]
  have hz₀ : frequency (zeroDigit n) = 0 := by simp [frequency,zeroDigit]
  refine ⟨χ,?_,?_⟩
  · intro a ha h
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have ho : orderOf g = n := (orderOf_eq_card_of_forall_mem_zpowers hg).trans nCf
    have hh : c g ^ frequency a = 1 := by rw [← he, h, MulChar.one_apply_coe]
    have hd := orderOf_dvd_of_pow_eq_one (hc (by rw [map_pow,hh,map_one] : c (g^frequency a)=c 1))
    rw [ho] at hd
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    exact (Finset.mem_erase.mp ha).1 (frequency_injective hn (by change (frequency a : ZMod n) = (frequency (zeroDigit n) : ZMod n); simpa [hz₀] using hzero))
  · intro z hz
    let u := uM z hz
    have hs := expansion c hc u hn (show u^n=1 from pow_card_eq_one)
    rw [← Finset.add_sum_erase _ _ (inU (zeroDigit n)), coeff_zero hn, hz₀, pow_zero, mul_one] at hs
    change (if orderOf (u:F) = n then (1:ℂ) else 0) = (density n : ℂ) + _
    rw [orderOf_units]
    simpa only [nonzeroDigits,he,show z=(u:F) from rfl] using hs

end SunRamanujan

namespace SunBridge
open Finset SunRamanujan

lemma empty_size {F : Type*} [Field F] [Fintype F] [DecidableEq F] (X Y : Finset F)
    (hX : 0∉X) (hY : 0∉Y) (he : SunEdges.hits (fCd Fˣ) X Y=0) :
    sqR ((X.card:ℝ)*Y.card) ≤ 1+
        ((2:ℝ)^(fCd Fˣ).primeFactors.card-1)*sqR (fCd F) := by
  let n := fCd Fˣ
  have hn : 0<n := Fintype.card_pos
  obtain ⟨χ,hnon,hexp⟩ := finite_field_expansion F
  have hc : 0 < density n := div_pos (by exact_mod_cast Nat.totient_pos.mpr hn) (by exact_mod_cast hn)
  have hexp' (z:F) (hz:z≠0) : (if orderOf z=n then (1:ℂ) else 0) =
      ((density n : ℝ):ℂ) + ∑ a ∈ nonzeroDigits n, (coeff a:ℂ)*(χ^frequency a) z := by
    simpa only [Complex.ofReal_ratCast] using hexp z hz
  have H := SunEdges.empty_rectangle (nonzeroDigits n) (fun a => χ^frequency a)
      (density n : ℝ) (by exact_mod_cast hc) (fun a => (coeff a:ℂ)) n hn.ne' hnon hexp' X Y hX hY he
  have mass : (∑ a ∈ nonzeroDigits n, ‖(coeff a : ℂ)‖) =
      (density n : ℝ)*((2:ℝ)^n.primeFactors.card-1) := by
    simp only [Complex.norm_ratCast]
    exact_mod_cast sum_abs_nonzero hn
  rw [mass,mul_div_cancel_left₀ _ (show (density n : ℝ) ≠ 0 by exact_mod_cast hc.ne')] at H
  exact H
end SunBridge

namespace SunGraph
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def graph (F : Type*) [Field F] [Fintype F] [DecidableEq F] : SimpleGraph Fˣ where
  Adj x y := x ≠ y ∧ IsPrimitiveRoot ((x : F)*(y : F)-1) (fCd Fˣ)
  symm := ⟨by intro x y h; exact ⟨h.1.symm,by simpa only [mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (graph F).Adj := Classical.decRel _

lemma degree_lower (x : Fˣ) (hn : 2 < fCd Fˣ) :
    (fCd Fˣ).totient ≤ (graph F).degree x + 1 := by
  classical
  let n := fCd Fˣ
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hg' : IsPrimitiveRoot (g:F) n := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    simpa only [orderOf_units,n,nCf] using hg
  let T := primitiveRoots n F
  have hroot (w : T) : IsPrimitiveRoot (w:F) n :=
    (mem_primitiveRoots (by dsimp [n]; omega) : _ ↔ _).mp w.property
  have notneg (w : T) : (w:F)+1 ≠ 0 := by
    intro he
    have eq : (w:F) = -1 := by linear_combination he
    exact (hroot w).pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) hn (by rw [eq]; ring)
  let f (w : T) : Fˣ := uM ((w:F)+1) (notneg w) / x
  have invert (w : T) : (x:F)*(f w:F)-1 = (w:F) := by
    simp only [f,Units.val_div_eq_div_val,Units.val_mk0]
    field_simp <;> ring
  have inject : InjF f := by
    intro a b eq
    exact Subtype.ext <| (invert a).symm.trans ((congrArg (fun y : Fˣ => (x:F)*(y:F)-1) eq).trans (invert b))
  have inc : T.attach.image f ⊆ insert x ((graph F).neighborFinset x) := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    by_cases eq : x=f w
    · simp [← eq]
    · apply mem_insert_of_mem
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨eq,by rw [invert]; exact hroot w⟩
  have H := Finset.card_le_card inc
  rw [card_image_of_injective _ inject,card_attach,card_insert_of_notMem (by simp),
    SimpleGraph.card_neighborFinset_eq_degree] at H
  simpa [T,hg'.card_primitiveRoots,n] using H
end SunGraph

namespace SunExpansion
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two large disjoint vertex sets must have a crossing edge. -/
def crosses (M : ℕ) : Prop := ∀ A B : Finset V, Disjoint A B → M < A.card → M < B.card →
    ∃ a∈A, ∃ b∈B, G.Adj a b

lemma independent_bound {M : ℕ} (he : crosses G M) (S : Finset V)
    (hi : G.IsIndepSet (S : Set V)) : S.card ≤ 2*M+1 := by
  classical
  by_contra! hs
  obtain ⟨A,hAS,hA⟩ := Finset.exists_subset_card_eq (s := S) (show M+1 ≤ S.card by omega)
  have hB : (S \ A).card = S.card-A.card := card_sdiff_of_subset hAS
  have hd : Disjoint A (S \ A) := disjoint_sdiff_self_right
  obtain ⟨a,ha,b,hb,hab⟩ := he A _ hd (by omega) (by omega)
  exact hi (hAS ha) (mem_sdiff.mp hb).1 hab.ne hab

lemma connected_after {M k : ℕ} (he : crosses G M)
    (hdegree : ∀ v, M+k ≤ G.degree v+1) (T : Set V) (hT : T.ncard < k) :
    (G.induce Tᶜ).Preconnected := by
  classical
  intro x y
  by_contra bad
  let closed (v : V) := insert v (G.neighborFinset v) \ T.toFinset
  have large (v : V) : M < (closed v).card := by
    have ratio := Finset.card_le_card_sdiff_add_card (s := insert v (G.neighborFinset v)) (t := T.toFinset)
    have hv := hdegree v
    rw [card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree] at ratio
    have ht' : T.toFinset.card = T.ncard := (Set.ncard_eq_toFinset_card' T).symm
    change M < ((insert v (G.neighborFinset v)) \ T.toFinset).card
    omega
  have outside {v a : V} (ha : a ∈ closed v) : a ∈ Tᶜ := by
    simpa using (mem_sdiff.mp ha).2
  have near (v : ↥(Tᶜ : Set V)) {a : V} (ha : a ∈ closed v.val) :
      (G.induce Tᶜ).Reachable v ⟨a,outside ha⟩ := by
    rcases mem_insert.mp (mem_sdiff.mp ha).1 with rfl | h
    · exact Reachable.refl _
    · exact (show (G.induce Tᶜ).Adj v ⟨a,outside ha⟩ from
        (G.mem_neighborFinset v.val a).mp h).reachable
  have hd : Disjoint (closed x.val) (closed y.val) := by
    rw [Finset.disjoint_left]; intro a ha hb
    exact bad ((near x ha).trans (near y hb).symm)
  obtain ⟨a,ha,b,hb,hab⟩ := he _ _ hd (large _) (large _)
  exact bad ((near x ha).trans ((show (G.induce Tᶜ).Adj ⟨a,outside ha⟩ ⟨b,outside hb⟩ from hab).reachable.trans
    (near y hb).symm))
end SunExpansion

namespace SunFieldGraph
open Finset
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
noncomputable def budget : ℝ :=
  1+((2:ℝ)^(fCd Fˣ).primeFactors.card-1)*sqR (fCd F)

lemma crossing : SunExpansion.crosses (SunGraph.graph F) ⌊budget F⌋₊ := by
  classical
  intro A B hdis hA hB
  by_contra! noedge
  let emb : Fˣ ↪ F := ⟨Units.val,Units.val_injective⟩
  let X := A.map emb
  let Y := B.map emb
  have nz (U : Finset Fˣ) : (0:F)∉U.map emb := by
    intro mem
    obtain ⟨u,_,hu⟩ := mem_map.mp mem
    exact u.ne_zero hu
  have he : SunEdges.hits (fCd Fˣ) X Y = 0 := by
    unfold SunEdges.hits
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro y hy gen
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have ne : a≠b := by rintro rfl; exact (Finset.disjoint_left.mp hdis ha hb)
    exact noedge a ha b hb ⟨ne, IsPrimitiveRoot.iff_orderOf.mpr gen⟩
  have H := SunBridge.empty_size X Y (nz A) (nz B) he
  change sqR ((X.card:ℝ)*Y.card) ≤ budget F at H
  have h0 : 0≤budget F := by
    dsimp [budget]
    have h : 1≤(2:ℝ)^(fCd Fˣ).primeFactors.card := one_le_pow₀ (by norm_num)
    positivity
  have ha := Nat.lt_of_floor_lt hA
  have hb := Nat.lt_of_floor_lt hB
  have bigger : budget F * budget F < (A.card:ℝ)*B.card :=
    (mul_le_mul_of_nonneg_right ha.le h0).trans_lt (mul_lt_mul_of_pos_left hb (h0.trans_lt ha))
  simp only [X,Y,card_map] at H
  have hs := Real.sq_sqrt (show 0≤(A.card:ℝ)*B.card by positivity)
  nlinarith [sq_le_sq' (by linarith [sqN ((A.card:ℝ)*B.card)]) H]

lemma parameters (hn : 2 < fCd Fˣ)
    (hnum : 3*⌊budget F⌋₊+1 ≤ (fCd Fˣ).totient) :
    (∀ S : Finset Fˣ, (SunGraph.graph F).IsIndepSet (S:Set Fˣ) →
       S.card ≤ 2*⌊budget F⌋₊+1) ∧
    (∀ T : Set Fˣ, T.ncard < 2*⌊budget F⌋₊+1 →
       ((SunGraph.graph F).induce Tᶜ).Preconnected) := by
  constructor
  · exact SunExpansion.independent_bound _ (crossing F)
  · apply SunExpansion.connected_after _ (crossing F)
    intro v
    have H := SunGraph.degree_lower v hn
    omega
end SunFieldGraph

namespace SunHamilton
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {a a' b b' : V}

/-- If two attachment successors are adjacent, an external ear reroutes a cycle
through all the original vertices and strictly increases its length. -/
lemma successor_chord_extends
    (aa : G.Adj a a') (bb : G.Adj b b') (p : G.Walk a' b) (q : G.Walk b' a)
    (hc : (Walk.cons aa (p.append (Walk.cons bb q))).IsCycle)
    (ear : G.Walk a b) (he : ear.IsPath) (hl : 1 < ear.length)
    (outside : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support → x = a ∨ x = b)
    (chord : G.Adj a' b') :
    ∃ c : G.Walk b b, c.IsCycle ∧
      (Walk.cons aa (p.append (Walk.cons bb q))).length < c.length ∧
      ∀ x ∈ (Walk.cons aa (p.append (Walk.cons bb q))).support, x ∈ c.support := by
  let r := p.reverse.append (Walk.cons chord q)
  have old : (p.support ++ q.support).Nodup := by
    have h := ((Walk.cons_isCycle_iff _ _).mp hc).1.support_nodup
    simpa [Walk.support_append] using h
  obtain ⟨hp,hq,hd⟩ := List.nodup_append'.mp old
  have rs : r.support = p.support.reverse ++ q.support := by simp [r, Walk.support_append]
  have hr : r.IsPath := by
    rw [Walk.isPath_def, rs, List.nodup_append']
    exact ⟨by simpa using hp, hq, fun x hx hy => hd (by simpa using hx) hy⟩
  have source_avoided {v w : V} {t : G.Walk v w} (ht : t.IsPath) : v ∉ t.support.tail := by
    have H := ht.support_nodup
    rw [← t.cons_tail_support, List.nodup_cons] at H
    exact H.1
  refine ⟨r.append ear, hr.isCycle_append he ?_ (inR hl), ?_, ?_⟩
  · intro x hx hy
    have hx' := lMT hx
    have hy' := lMT hy
    rw [rs] at hx'
    have both : x ∈ p.support ∨ x ∈ q.support := by simpa using hx'
    rcases outside x hy' both with rfl | rfl
    · exact source_avoided he hy
    · exact source_avoided hr hx
  · simp [r]; omega
  · intro x hx
    apply Walk.support_subset_support_append_left r ear
    rw [rs, lMA, List.mem_reverse]
    simp [Walk.support_append] at hx
    rcases hx with rfl | h | h
    · exact inR q.end_mem_support
    · exact inL h
    · exact inR h
/-- An external ear replaces one edge when its endpoints are consecutive. -/
lemma edge_ear_extends (aa : G.Adj a a') (p : G.Walk a' a)
    (hc : (Walk.cons aa p).IsCycle) (ear : G.Walk a a') (he : ear.IsPath)
    (hl : 1 < ear.length) (outside : ∀ x ∈ ear.support, x ∈ p.support → x = a ∨ x = a') :
    (p.append ear).IsCycle ∧ (Walk.cons aa p).length < (p.append ear).length ∧
      ∀ x ∈ (Walk.cons aa p).support, x ∈ (p.append ear).support := by
  have hp := ((Walk.cons_isCycle_iff _ _).mp hc).1
  have avoid {v w : V} {t : G.Walk v w} (ht : t.IsPath) : v ∉ t.support.tail := by
    have H := ht.support_nodup
    rw [← t.cons_tail_support, List.nodup_cons] at H
    exact H.1
  refine ⟨hp.isCycle_append he ?_ (inR hl), by simp; omega, ?_⟩
  · intro x hx hy
    rcases outside x (lMT hy) (lMT hx) with rfl | rfl
    · exact avoid he hy
    · exact avoid hp hx
  · intro x hx
    apply Walk.support_subset_support_append_left p ear
    rcases List.mem_cons.mp hx with rfl | hx
    · exact p.end_mem_support
    · exact hx

/-- The successors of two distinct attachments of one exterior component
cannot be adjacent on a longest cycle, given the exterior connecting ear. -/
lemma longest_successors_nonadjacent
    (aa : G.Adj a a') (bb : G.Adj b b') (p : G.Walk a' b) (q : G.Walk b' a)
    (hc : (Walk.cons aa (p.append (Walk.cons bb q))).IsCycle)
    (maximal : ∀ (v : V) (w : G.Walk v v), w.IsCycle →
      w.length ≤ (Walk.cons aa (p.append (Walk.cons bb q))).length)
    (ear : G.Walk a b) (he : ear.IsPath) (hl : 1 < ear.length)
    (outside : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support → x = a ∨ x = b) :
    ¬ G.Adj a' b' := by
  intro chord
  obtain ⟨c,hc',hlen,_⟩ := successor_chord_extends aa bb p q hc ear he hl outside chord
  exact (not_lt_of_ge (maximal _ c hc')) hlen

/-- Consecutive vertices of a longest cycle cannot be joined by an external ear. -/
lemma longest_no_consecutive_ear (aa : G.Adj a a') (p : G.Walk a' a)
    (hc : (Walk.cons aa p).IsCycle)
    (maximal : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≤ (Walk.cons aa p).length)
    (ear : G.Walk a a') (he : ear.IsPath) (hl : 1 < ear.length)
    (outside : ∀ x ∈ ear.support, x ∈ p.support → x = a ∨ x = a') : False := by
  obtain ⟨hcy,hlt,_⟩ := edge_ear_extends aa p hc ear he hl outside
  exact (not_lt_of_ge (maximal _ _ hcy)) hlt

end SunHamilton

namespace SunHamilton
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- Deleting fewer than k vertices leaves the induced graph preconnected. -/
def survivesDeletion (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → (G.induce Tᶜ).Preconnected

/-- Vertices of S with a neighbor in a given component of the complement. -/
def attachments (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {v | v ∈ S ∧ ∃ x : ↥(Sᶜ : Set V), x ∈ C.supp ∧ G.Adj v x}

private theorem closed_walk {W : Type*} {H : SimpleGraph W} {P : W → Prop}
    (step : ∀ x y, H.Adj x y → P x → P y) {x y : W} (p : H.Walk x y) :
    P x → P y := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (step _ _ h hx)

/-- Deleting the attachment set separates its exterior component from any
unattached vertex of S. This applies to arbitrary vertex sets S. -/
lemma card_attachments_or_full {k : ℕ} (hk : survivesDeletion G k)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    k ≤ (attachments C).ncard ∨ S ⊆ attachments C := by
  classical
  by_contra! bad
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp bad.2
  let T := attachments C
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have xT : x.val ∉ T := fun h => x.property h.1
  let P : ↥(Tᶜ : Set V) → Prop := fun y => ∃ h : y.val ∈ Sᶜ, (⟨y.val,h⟩ : ↥(Sᶜ : Set V)) ∈ C.supp
  have step (y z : ↥(Tᶜ : Set V)) (hyz : (G.induce Tᶜ).Adj y z) : P y → P z := by
    change G.Adj y.val z.val at hyz
    rintro ⟨hy,hC⟩
    have hz : z.val ∉ S := by
      intro h
      exact z.property ⟨h, ⟨⟨y.val,hy⟩,hC, hyz.symm⟩⟩
    exact ⟨hz, (C.mem_supp_congr_adj (v := ⟨y.val,hy⟩) (w := ⟨z.val,hz⟩) (show (G.induce Sᶜ).Adj ⟨y.val,hy⟩ ⟨z.val,hz⟩ from hyz)).mp hC⟩
  obtain ⟨p⟩ := hk T bad.1 ⟨x.val,xT⟩ ⟨v,hn⟩
  obtain ⟨h,_⟩ := closed_walk step p (show P ⟨x.val,xT⟩ from ⟨x.property,hx⟩)
  exact h hv

/-- Two distinct attachments are connected by a simple ear whose internal
vertices are outside S, even if they have the same exterior neighbor. -/
lemma ear_of_attachments (C : (G.induce Sᶜ).ConnectedComponent) {a b : V}
    (ha : a ∈ attachments C) (hb : b ∈ attachments C) (hab : a ≠ b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
      ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b := by
  obtain ⟨aS,x,hx,hax⟩ := ha
  obtain ⟨bS,y,hy,hby⟩ := hb
  have hxy : (G.induce Sᶜ).Reachable x y :=
    ConnectedComponent.exact ((C.mem_supp_iff _).mp hx |>.trans ((C.mem_supp_iff _).mp hy).symm)
  obtain ⟨t,ht⟩ := hxy.exists_isPath
  let f := Embedding.induce (G := G) Sᶜ
  let s : G.Walk x.val y.val := t.map f.toHom
  have hs : s.IsPath := (Walk.isPath_map_iff_of_injective (f := f.toHom) (p := t) f.injective).mpr ht
  have out (v : V) (hv : v ∈ s.support) : v ∉ S := by
    rw [show s.support = t.support.map f from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  let p := (Walk.cons hax s).concat hby.symm
  refine ⟨p, ?_, ?_, ?_⟩
  · apply (Walk.concat_isPath_iff _).mpr
    refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hs,fun h => out _ h aS⟩, ?_⟩
    exact fun h => (List.mem_cons.mp h).elim hab.symm (fun h => out _ h bS)
  · dsimp only [p]; rw [Walk.length_concat, Walk.length_cons]; omega
  · intro z hz hzS
    dsimp only [p] at hz
    rw [Walk.support_concat, Walk.support_cons] at hz
    simp only [lMA, List.mem_cons] at hz
    grind

/-- Every exterior component of a longest cycle has at least k attachments.
If every cycle vertex were an attachment, its first edge would admit an exterior ear. -/
lemma longest_cycle_attachment_bound {k : ℕ} (hk : survivesDeletion G k)
    {v : V} (w : G.Walk v v) (hc : w.IsCycle)
    (hm : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent) :
    k ≤ (attachments C).ncard := by
  rcases card_attachments_or_full hk C with h | h
  · exact h
  cases w with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons aa p =>
    have ha := h (show v ∈ (Walk.cons aa p).support from (Walk.cons aa p).start_mem_support)
    have hb := h (show _ ∈ (Walk.cons aa p).support from lMC _ p.start_mem_support)
    obtain ⟨ear,he,hl,hout⟩ := ear_of_attachments C ha hb aa.ne
    exact False.elim (longest_no_consecutive_ear aa p hc hm ear he hl
      (fun x hx hxp => hout x hx (lMC _ hxp)))

end SunHamilton

namespace SunHamilton
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {v a b : V}

private theorem root_at_first (c : G.Walk a a) (hc : c.IsCycle)
    (ab : G.Adj a b) (hd : (⟨⟨a,b⟩,ab⟩ : G.Dart) ∈ c.darts) :
    ∃ tail : G.Walk b a, c = Walk.cons ab tail := by
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons h t =>
    have H := hc.nodup_dropLast_support
    rw [← Walk.map_fst_darts] at H
    have eq := List.inj_on_of_nodup_map H lMS hd rfl
    have he := congrArg (fun D : G.Dart => D.snd) eq
    subst_vars
    exact ⟨_, rfl⟩

/-- Rotating at either of two darts splits a simple cycle into its two intervening arcs. -/
lemma two_dart_arcs [DecidableEq V] (w : G.Walk v v) (hc : w.IsCycle)
    (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts) (hne : d.fst ≠ e.fst) :
    ∃ (p : G.Walk d.snd e.fst) (q : G.Walk e.snd d.fst),
      w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd) =
        Walk.cons d.adj (p.append (Walk.cons e.adj q)) := by
  let s := w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd)
  have mem (x : G.Dart) : x ∈ s.darts ↔ x ∈ w.darts := (w.rotate_darts _ _).mem_iff
  obtain ⟨t,ht⟩ := root_at_first s (hc.rotate _) d.adj ((mem d).mpr hd)
  have he' := (mem e).mpr he
  rw [ht, Walk.darts_cons, List.mem_cons] at he'
  rcases he' with h | h
  · exact (hne (congrArg (fun D : G.Dart => D.fst) h).symm).elim
  obtain ⟨p,q,hpq⟩ := (Walk.isSubwalk_toWalk_adj_iff_mem_darts t).mpr h
  refine ⟨p,q,?_⟩
  change s = _
  rw [ht,hpq,← Walk.append_assoc]
  rfl

section Longest
variable [DecidableEq V] (w : G.Walk v v) (hc : w.IsCycle)
  (hm : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
  (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent)

include hc hm
lemma successor_not_attachment (d : G.Dart) (hd : d ∈ w.darts)
    (ha : d.fst ∈ attachments C) : d.snd ∉ attachments C := by
  intro hb
  obtain ⟨ear,he,hl,hout⟩ := ear_of_attachments C ha hb d.adj.ne
  let s := w.rotate d.fst ha.1
  obtain ⟨p,hp⟩ := root_at_first s (hc.rotate _) d.adj ((w.rotate_darts _ _).mem_iff.mpr hd)
  apply longest_no_consecutive_ear d.adj p (hp ▸ hc.rotate _) _ ear he hl
  · intro x hx hxp
    apply hout _ hx
    apply (w.mem_support_rotate_iff _ _).mp
    rw [show w.rotate d.fst ha.1 = _ from hp]
    exact lMC _ hxp
  · intro z u hu
    rw [← hp]
    simpa [s] using hm z u hu

lemma successor_pair_nonadjacent (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts)
    (ha : d.fst ∈ attachments C) (hb : e.fst ∈ attachments C) (hne : d.fst ≠ e.fst) :
    ¬ G.Adj d.snd e.snd := by
  obtain ⟨p,q,hs⟩ := two_dart_arcs w hc d e hd he hne
  obtain ⟨ear,he',hl,hout⟩ := ear_of_attachments C ha hb hne
  apply longest_successors_nonadjacent d.adj e.adj p q (hs ▸ hc.rotate _) _ ear he' hl
  · intro x hx hxp
    apply hout _ hx
    apply (w.mem_support_rotate_iff _ _).mp
    rw [hs]
    simp [Walk.support_append]
    tauto
  · intro z u hu
    rw [← hs, Walk.length_rotate]
    exact hm z u hu

include C
/-- A nonspanning longest cycle forces an independent set of at least k+1 vertices. -/
lemma indepNum_gt_of_external [Fintype V] {k : ℕ} (hk : survivesDeletion G k) :
    k < G.indepNum := by
  classical
  have starting (x : V) (hx : x ∈ w.support) : ∃ d ∈ w.darts, d.fst = x := by
    have h : x ∈ w.support.dropLast := by
      by_cases hv : x = v
      · rw [hv, ← w.support_dropLast hc.not_nil]
        exact w.dropLast.start_mem_support
      · rw [← w.map_fst_darts_append, lMA, List.mem_singleton] at hx
        rw [← w.map_fst_darts]
        exact hx.resolve_right hv
    rw [← w.map_fst_darts, List.mem_map] at h
    exact h
  have dart_exists (a : attachments C) := starting a.val a.property.1
  choose d hd hfst using dart_exists
  let f (x : attachments C) := (d x).snd
  have hinj : InjF f := by
    intro x y h
    have H := hc.2
    rw [← w.map_snd_darts] at H
    have eq := List.inj_on_of_nodup_map H (hd x) (hd y) h
    exact Subtype.ext ((hfst x).symm.trans (eq ▸ hfst y))
  let T := Finset.univ.image f
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have inS (z : attachments C) : f z ∈ w.support := w.dart_snd_mem_support_of_mem_darts (hd z)
  have xT : x.val ∉ T := by
    intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
    exact x.property (hz ▸ inS z)
  have nonadj (z : attachments C) : ¬ G.Adj x.val (f z) := by
    intro h
    have hA := z.property
    rw [← hfst z] at hA
    exact successor_not_attachment w hc hm C _ (hd z) hA ⟨inS z,x,hx,h.symm⟩
  have pairwise (i j : attachments C) (h : f i ≠ f j) : ¬ G.Adj (f i) (f j) := by
    apply successor_pair_nonadjacent w hc hm C _ _ (hd i) (hd j)
    · rw [hfst i]; exact i.property
    · rw [hfst j]; exact j.property
    · rw [hfst i, hfst j]
      exact fun e => h (congrArg f (Subtype.ext e))
  have indep : G.IsIndepSet (insert x.val T : Finset V) := by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (huv rfl).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact nonadj j
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact fun h => nonadj i h.symm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact pairwise i j huv
  have lower := indep.card_le_indepNum
  rw [Finset.card_insert_of_notMem xT, show T.card = fCd (attachments C) from
    (Finset.card_image_of_injective _ hinj).trans Finset.card_univ] at lower
  have count := longest_cycle_attachment_bound hk w hc hm C
  rw [← Nat.card_coe_set_eq, nCf] at count
  omega

end Longest
private theorem exists_cycle_of_survives [Fintype V] {k : ℕ}
    (hcard : 2 < fCd V) (h2 : 2 ≤ k) (hk : survivesDeletion G k) :
    ∃ (z : V) (w : G.Walk z z), w.IsCycle := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! h
  have pre : G.Preconnected := by
    intro x y
    have hh := hk ∅ (by simp; omega) ⟨x,by simp⟩ ⟨y, by simp⟩
    exact hh.map (Embedding.induce (G := G) _).toHom
  have tree : G.IsTree := ⟨⟨pre⟩, fun _ w => h _ w⟩
  obtain ⟨x,hx⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨y,hxy,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  have third : ∃ z : V, z ≠ x ∧ z ≠ y := by
    obtain ⟨i,j,l,hij,hil,hjl⟩ := Fintype.two_lt_card_iff.mp hcard
    by_contra! no
    have ni := no i
    have nj := no j
    have nl := no l
    by_cases i = x <;> by_cases j = x <;> by_cases l = x <;> grind
  obtain ⟨z,hzx,hzy⟩ := third
  let T : Set V := {y}
  have xT : x ∈ Tᶜ := hxy.ne
  have zT : z ∈ Tᶜ := hzy
  obtain ⟨t,ht⟩ := (hk T (by simp [T]; omega) ⟨x,xT⟩ ⟨z,zT⟩).nonempty_neighborSet_left
    (fun e => hzx (congrArg Subtype.val e).symm)
  exact t.property (show t.val = y from unique _ ht)

lemma chvatal_erdos [Fintype V] [DecidableEq V] {k : ℕ} (hcard : 2 < fCd V)
    (h2 : 2 ≤ k) (hk : survivesDeletion G k) (hi : G.indepNum ≤ k) : G.IsHamiltonian := by
  classical
  obtain ⟨a,c,hc⟩ := exists_cycle_of_survives hcard h2 hk
  let L : Set ℕ := {n | ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = n}
  have finite : L.Finite := Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
    (fun n ⟨_,_,hw,hn⟩ => hn ▸ hw.isTrail.length_le_card_edgeFinset)
  obtain ⟨_,⟨⟨v,w,hw,rfl⟩,maximal⟩⟩ := finite.exists_maximal ⟨c.length,a,c,hc,rfl⟩
  have hm (z : V) (u : G.Walk z z) (hu : u.IsCycle) : u.length ≤ w.length := by
    have hh := maximal (show u.length ∈ L from ⟨z,u,hu,rfl⟩)
    omega
  have all (x : V) : x ∈ w.support := by
    by_contra hx
    let S : Set V := {y | y ∈ w.support}
    let C := (G.induce Sᶜ).connectedComponentMk ⟨x,hx⟩
    exact (not_lt_of_ge hi) (indepNum_gt_of_external w hw hm C hk)
  intro _
  refine ⟨v,w,hw,hw.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro x
  rw [w.support_tail_of_not_nil hw.not_nil]
  rcases (w.mem_support_iff.mp (all x)) with rfl | h
  · exact w.end_mem_tail_support hw.not_nil
  · exact h

end SunHamilton
namespace SunFieldGraph
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
lemma hamiltonian (hn : 2 < fCd Fˣ)
    (hnum : 3*⌊budget F⌋₊+1 ≤ (fCd Fˣ).totient) :
    (SunGraph.graph F).IsHamiltonian := by
  classical
  obtain ⟨ind,conn⟩ := parameters F hn hnum
  have hW : 1 ≤ (2:ℝ)^(fCd Fˣ).primeFactors.card := one_le_pow₀ (by norm_num)
  have hB : 1 ≤ budget F := by
    unfold budget
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hW) (sqN _))
  have hM : 1 ≤ ⌊budget F⌋₊ := Nat.le_floor (by simpa using hB)
  apply SunHamilton.chvatal_erdos hn (k := 2*⌊budget F⌋₊+1) (by omega) conn
  obtain ⟨S,hS⟩ := (SunGraph.graph F).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact ind S hS.isIndepSet
end SunFieldGraph

namespace SunHamilton
open SimpleGraph

/-- Index the vertices of a Hamiltonian graph in their order on a cycle. -/
lemma cycle_index {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 1 < fCd V) (hG : G.IsHamiltonian) :
    ∃ a : Fin (fCd V) ≃ V, ∀ i : Fin (fCd V),
      G.Adj (a i) (a ⟨(i.val + 1) % fCd V, nMT _ (by omega)⟩) := by
  obtain ⟨v,w,hw⟩ := hG hn.ne'
  have hl := hw.length_eq
  let f (i : Fin (fCd V)) := w.getVert i.val
  have hinj : InjF f := by
    intro i j hij
    apply extF
    apply hw.isCycle.getVert_injOn' _ _ hij
    · change i.val ≤ w.length - 1
      have := i.isLt
      omega
    · change j.val ≤ w.length - 1
      have := j.isLt
      omega
  refine ⟨ofB f ((fBI f).mpr ⟨hinj,by simp⟩), ?_⟩
  intro i
  change G.Adj (w.getVert i.val) (w.getVert ((i.val + 1) % fCd V))
  have hi := i.isLt
  have ha := w.adj_getVert_succ (i := i.val) (by omega)
  by_cases h : i.val + 1 = fCd V
  · rw [h, Nat.mod_self, w.getVert_zero]
    rwa [h.trans hl.symm, w.getVert_length] at ha
  · rwa [nML (by omega)]

end SunHamilton

namespace SunGraph

lemma conjecture_of_hamiltonian (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : fCd F > 7) (hG : (graph F).IsHamiltonian) :
    let m := fCd F - 1
    ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m,
      IsPrimitiveRoot
        ((a i : F) * (a ⟨(i.val + 1) % m, nMT _ (by omega)⟩ : F) - 1) m := by
  let P (n : ℕ) := ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n, IsPrimitiveRoot
    ((a i : F) * (a ⟨(i.val + 1) % n, nMT _ (by have := i.isLt; omega)⟩ : F) - 1) n
  change P (fCd F - 1)
  rw [← Fintype.card_units]
  obtain ⟨a,ha⟩ := SunHamilton.cycle_index (graph F) (by rw [Fintype.card_units]; omega) hG
  exact ⟨a,fun i => (ha i).2⟩

end SunGraph

namespace SunThirteen
private def nums : Fin 12 → ℕ := ![1,3,4,2,6,7,11,5,12,10,9,8]
private def u (i : Fin 12) : (ZMod 13)ˣ :=
  ZMod.unitOfCoprime (nums i) ((by decide : ∀ j : Fin 12, (nums j).Coprime 13) i)
private def v (i : Fin 12) : ZMod 13 := nums i * (nums (i+1) : ZMod 13) - 1

lemma cycle :
    ∃ a : Fin 12 ≃ (ZMod 13)ˣ, ∀ i : Fin 12,
      IsPrimitiveRoot ((a i : ZMod 13) * (a (i+1) : ZMod 13) - 1) 12 := by
  have hinj : InjF u := by
    intro i j h
    exact (by decide : ∀ i j : Fin 12, (nums i : ZMod 13) = (nums j : ZMod 13) → i=j) i j
      (congrArg (fun x : (ZMod 13)ˣ => (x : ZMod 13)) h)
  have hc : fCd (Fin 12) = fCd (ZMod 13)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient]; decide
  refine ⟨ofB u ((fBI u).mpr ⟨hinj,hc⟩), ?_⟩
  intro i
  change IsPrimitiveRoot (v i) 12
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · exact (by decide : ∀ j : Fin 12, (v j)^12 = 1) i
  · intro l hl hk
    exact (by decide : ∀ j r : Fin 12, 0 < r.val → (v j)^r.val ≠ 1) i ⟨l,hk⟩ hl
end SunThirteen

/-!
Kernel-checkable batch replay for prime field orders.

For a prime `q = 2d+1`, a certificate is `(q, A, r, ps)` where `ps` lists the primes dividing `q-1`.
The checker works on `ℕ` literals only (binary modular exponentiation, trial-division primality of
the entries of `ps`), so `decide +kernel` runs on GMP-accelerated `Nat` arithmetic. Primality of
`q` itself is not assumed: it follows from Lucas' criterion applied to `A-1`, whose order is `q-1`.
-/

namespace SunBatchPrime

/-- Alternately traverse the subgroup generated by r and its coset A times that subgroup. -/
def vertex {G : Type*} [CommGroup G] (A r : G) {d : ℕ} (i : Fin (2*d)) : G :=
  if i.val % 2 = 0 then r ^ (i.val / 2) else A / r ^ (i.val / 2)

lemma cycle {F : Type*} [Field F] [Fintype Fˣ] {d : ℕ} (hd : 0 < d)
    (hc : fCd Fˣ = 2*d) (A r : Fˣ) (hr : IsPrimitiveRoot r d)
    (hcoset : ∀ k : ℕ, A ≠ r^k)
    (hA : IsPrimitiveRoot ((A : F) - 1) (2*d))
    (hB : IsPrimitiveRoot (((A*r : Fˣ) : F) - 1) (2*d)) :
    ∃ a : Fin (2*d) ≃ Fˣ, ∀ i : Fin (2*d),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val + 1) % (2*d), nMT _ (by omega)⟩ : F) - 1) (2*d) := by
  have sep (i j : ℕ) : r^i ≠ A/r^j := by
    intro h
    exact hcoset (i+j) (by rw [pow_add]; rw [h]; simp)
  have inj : InjF (vertex A r (d := d)) := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    unfold vertex at h
    split at h <;> split at h
    · have := hr.pow_inj (by omega) (by omega) h
      exact extF (by omega)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · have he : r ^ (i.val / 2) = r ^ (j.val / 2) := by simpa using h
      have := hr.pow_inj (by omega) (by omega) he
      exact extF (by omega)
  let a := ofB (vertex A r (d := d))
    ((fBI _).mpr ⟨inj, by simp [hc]⟩)
  refine ⟨a, ?_⟩
  intro i
  let j : Fin (2*d) := ⟨(i.val+1)%(2*d), nMT _ (by omega)⟩
  change IsPrimitiveRoot (((vertex A r i : Fˣ) : F) * ((vertex A r j : Fˣ) : F) - 1) _
  rw [← Units.val_mul]
  have hi := i.isLt
  by_cases hlast : i.val+1 = 2*d
  · have hj : j.val = 0 := by simp [j, hlast]
    have ho : i.val % 2 ≠ 0 := by omega
    have he : i.val/2+1 = d := by omega
    have hpow : r^(i.val/2)*r=1 := by rw [← pow_succ, he]; exact hr.pow_eq_one
    have hprod : vertex A r i * vertex A r j = A*r := by
      simp [vertex, ho, hj]
      grind [div_eq_mul_inv, mul_eq_one_iff_inv_eq]
    rwa [hprod]
  · have hji : j.val=i.val+1 := nML (by omega)
    by_cases he : i.val%2=0
    · have ho : j.val%2≠0 := by omega
      have hdiv : j.val/2=i.val/2 := by omega
      have hp : vertex A r i * vertex A r j = A := by simp [vertex,he,ho,hdiv]
      rwa [hp]
    · have ho : j.val%2=0 := by omega
      have hdiv : j.val/2=i.val/2+1 := by omega
      have hp : vertex A r i * vertex A r j = A*r := by
        simp [vertex,he,ho,hdiv,pow_succ,← mul_assoc]
      rwa [hp]

/-! ### Nat-level arithmetic -/

/-- Binary exponentiation; arguments are fuel, base, exponent, accumulator. -/
def powAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f+1, b, e, acc =>
    if e = 0 then acc
    else powAux q f (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc)

lemma powAux_spec (q : ℕ) :
    ∀ f b e acc, e < 2^f → powAux q f b e acc % q = acc * b^e % q := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powAux]
  | succ f ih =>
    intro b e acc he
    unfold powAux
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by ring
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]

def powMod (a e q : ℕ) : ℕ := powAux q 64 a e 1 % q

lemma powMod_eq {a e q : ℕ} (he : e < 2^64) : powMod a e q = a^e % q := by
  rw [powMod, powAux_spec q 64 a e 1 he, one_mul]

lemma powMod_eq_one_iff {a e q : ℕ} (hq : 1 < q) (he : e < 2^64) :
    powMod a e q = 1 ↔ ((a : ℕ) : ZMod q)^e = 1 := by
  rw [powMod_eq he, ← Nat.cast_pow, ← nC1 (R := ZMod q), ZMod.natCast_eq_natCast_iff',
    nML hq]

/-- Trial division from `k` upwards; arguments are fuel and `k`. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, k => if p < k*k then true else if p % k = 0 then false else noDiv p f (k+1)

lemma noDiv_sound (p : ℕ) :
    ∀ f k, noDiv p f k = true → ∀ m, k ≤ m → m*m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro k h; simp [noDiv] at h
  | succ f ih =>
    intro k h m hkm hmp hdvd
    unfold noDiv at h
    by_cases h1 : p < k*k
    · have := Nat.mul_le_mul hkm hkm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % k = 0
      · simp [h2] at h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
        · exact h2 (nMZ hdvd)
        · exact ih _ h m hlt hmp hdvd

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p p 2

lemma primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, bAT, decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hs =>
    noDiv_sound p p 2 h.2 m hm (Nat.le_sqrt.mp hs)⟩

/-- `x` has order `n` modulo `q`, tested on the primes in `ps`. -/
def orderB (q x n : ℕ) (ps : List ℕ) : Bool :=
  decide (powMod x n q = 1) &&
    ps.all (fun p => decide (n % p ≠ 0) || decide (powMod x (n/p) q ≠ 1))

/-- Certificate check for the prime `q`, coset representative `A`, generator of squares `r`,
and the list `ps` of all primes dividing `q-1`. -/
def check (q A r : ℕ) (ps : List ℕ) : Bool :=
  decide (3 < q) && decide (q < 2^64) && decide ((q-1) % 2 = 0) &&
    ps.all primeB && decide (ps.prod ^ 64 % (q-1) = 0) &&
    decide (powMod A ((q-1)/2) q ≠ 1) &&
    orderB q r ((q-1)/2) ps &&
    orderB q (A+q-1) (q-1) ps &&
    orderB q (A*r+q-1) (q-1) ps

/-- The conclusion: `q` is prime and the units of `ZMod q` have a cyclic ordering in which
every product of neighbours, minus one, is a primitive root. -/
def Good (q : ℕ) : Prop :=
  q.Prime ∧ ∃ h : 0 < q-1, ∃ a : Fin (q-1) ≃ (ZMod q)ˣ, ∀ i : Fin (q-1),
    IsPrimitiveRoot ((a i : ZMod q) *
      (a ⟨(i.val + 1) % (q-1), nMT _ h⟩ : ZMod q) - 1) (q-1)

lemma mem_of_prime_dvd {ps : List ℕ} {n p : ℕ} (hps : ∀ x ∈ ps, x.Prime)
    (hn : ps.prod ^ 64 % n = 0) (hp : p.Prime) (hpn : p ∣ n) : p ∈ ps := by
  have h1 : p ∣ ps.prod := hp.dvd_of_dvd_pow (hpn.trans (Nat.dvd_of_mod_eq_zero hn))
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp h1
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hps a ha)).mp hpa]

lemma orderB_sound {q x n : ℕ} {ps : List ℕ} (hq : 1 < q) (hn' : n < 2^64)
    (hps : ∀ p, p.Prime → p ∣ n → p ∈ ps) (h : orderB q x n ps = true) :
    ((x : ℕ) : ZMod q)^n = 1 ∧ ∀ p, p.Prime → p ∣ n → ((x : ℕ) : ZMod q)^(n/p) ≠ 1 := by
  simp only [orderB, bAT, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨(powMod_eq_one_iff hq hn').mp h.1, fun p hp hpn hx => ?_⟩
  rcases h.2 p (hps p hp hpn) with h1 | h1
  · exact h1 (nMZ hpn)
  · exact h1 ((powMod_eq_one_iff hq (lt_of_le_of_lt (Nat.div_le_self _ _) hn')).mpr hx)

lemma isPrimitiveRoot_of {M : Type*} [CommMonoid M] {x : M} {n : ℕ} (hn : 0 < n)
    (h : x^n = 1 ∧ ∀ p, p.Prime → p ∣ n → x^(n/p) ≠ 1) : IsPrimitiveRoot x n :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime hn h.1 h.2)

lemma check_sound {q A r : ℕ} {ps : List ℕ} (h : check q A r ps = true) : Good q := by
  simp only [check, bAT, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq3, hq64⟩, heven⟩, hprime⟩, hprod⟩, hAd⟩, hr⟩, hA⟩, hB⟩ := h
  have hq1 : 1 < q := by omega
  obtain ⟨d, hd⟩ : ∃ d, q - 1 = 2*d := ⟨(q-1)/2, by omega⟩
  have hdpos : 0 < d := by omega
  have hdiv : (q-1)/2 = d := by omega
  rw [hdiv] at hAd hr
  have hps : ∀ p, p.Prime → p ∣ q-1 → p ∈ ps := fun p hp hpn =>
    mem_of_prime_dvd (fun x hx => primeB_sound (hprime x hx)) hprod hp hpn
  have hpsd : ∀ p, p.Prime → p ∣ d → p ∈ ps := fun p hp hpd =>
    hps p hp (hd ▸ Dvd.dvd.mul_left hpd 2)
  have oA := orderB_sound hq1 (by omega) hps hA
  have oB := orderB_sound hq1 (by omega) hps hB
  have or := orderB_sound hq1 (by omega) hpsd hr
  have hqp : q.Prime := lucas_primality q _ oA.1 oA.2
  refine ⟨hqp, by omega, ?_⟩
  have : Fact q.Prime := ⟨hqp⟩
  have hAd' : ((A : ℕ) : ZMod q)^d ≠ 1 := fun hx =>
    hAd ((powMod_eq_one_iff hq1 (by omega)).mpr hx)
  have hr0 : ((r : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have := or.1
    rw [h0, zero_pow hdpos.ne'] at this
    exact zero_ne_one this
  have hA0 : ((A : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hdpos.ne'] at hAd'
    have := oA.1
    have hc : ((A + q - 1 : ℕ) : ZMod q) = -1 := by
      rw [castS (by omega), Nat.cast_add, h0]; simp
    rw [hc, hd, pow_mul, neg_one_sq, one_pow] at this
    have h2 := oA.2 2 Nat.prime_two (by omega)
    rw [hc, hd, Nat.mul_div_cancel_left _ (by norm_num)] at h2
    -- (-1)^d ≠ 1 is consistent; instead use the order of -1 directly
    have hord : IsPrimitiveRoot (-1 : ZMod q) (2*d) := by
      have := isPrimitiveRoot_of (x := ((A + q - 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oA
      rwa [hc, hd] at this
    have h2d : 2*d ∣ 2 := hord.dvd_of_pow_eq_one 2 (by simp)
    have := nLD (by norm_num) h2d
    omega
  let A' : (ZMod q)ˣ := uM _ hA0
  let r' : (ZMod q)ˣ := uM _ hr0
  have key : ∀ n, n = 2*d → ∀ h : 0 < n, ∃ a : Fin n ≃ (ZMod q)ˣ, ∀ i : Fin n,
      IsPrimitiveRoot ((a i : ZMod q) *
        (a ⟨(i.val + 1) % n, nMT _ h⟩ : ZMod q) - 1) n := by
    rintro n rfl _
    refine cycle hdpos ?_ A' r' ?_ ?_ ?_ ?_
    · rw [ZMod.card_units_eq_totient, Nat.totient_prime hqp, hd]
    · exact IsPrimitiveRoot.coe_units_iff.mp (isPrimitiveRoot_of hdpos or)
    · intro k he
      apply hAd'
      have : ((A : ℕ) : ZMod q) = ((r : ℕ) : ZMod q)^k := by
        have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) he
        simpa [A', r'] using this
      rw [this, ← pow_mul, Nat.mul_comm, pow_mul, or.1, one_pow]
    · have := isPrimitiveRoot_of (x := ((A + q - 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oA
      rw [hd] at this
      convert this using 1
      rw [castS (by omega), Nat.cast_add]; simp [A']
    · have := isPrimitiveRoot_of (x := ((A*r + q - 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oB
      rw [hd] at this
      convert this using 1
      rw [castS (by omega), Nat.cast_add]; simp [A', r']
  exact key (q-1) hd (by omega)

/-- A batch of certificates `(q, A, r, ps)`. -/
abbrev CertTable := List (ℕ × ℕ × ℕ × List ℕ)

def checkAll (l : CertTable) : Bool :=
  l.all (fun c => check c.1 c.2.1 c.2.2.1 c.2.2.2)

lemma checkAll_sound (l : CertTable) (h : checkAll l = true := by decide +kernel) :
    ∀ q ∈ l.map (·.1), Good q := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  exact check_sound (List.all_eq_true.mp h c hc)

end SunBatchPrime

namespace SunFinish
def Circle (F : Type*) [Field F] (m : ℕ) : Prop :=
  ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m,
    IsPrimitiveRoot ((a i : F) * (a ⟨(i.val+1)%m,nMT _ (by have := i.isLt; omega)⟩ : F) - 1) m

lemma transport {K F : Type*} [Field K] [Field F] {m : ℕ}
    (e : K ≃+* F) (h : Circle K m) : Circle F m := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.trans (Units.mapEquiv e.toMulEquiv).toEquiv, ?_⟩
  intro i
  change IsPrimitiveRoot (e (a i : K) * e (a _ : K) - 1) m
  simpa using (ha i).map_of_injective e.injective

lemma of_prime_certificate (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hc : fCd F = q) (h : SunBatchPrime.Good q) : Circle F (fCd F-1) := by
  obtain ⟨hq, _, a, ha⟩ := h
  letI : Fact q.Prime := ⟨hq⟩
  rw [hc]
  exact transport (FiniteField.ringEquivOfCardEq ((ZMod.card q).trans hc.symm)) ⟨a,ha⟩

lemma thirteen (F : Type*) [Field F] [Fintype F]
    (h : fCd F = 13) : Circle F (fCd F-1) := by
  rw [h]
  haveI : Fact (nPr 13) := ⟨by decide⟩
  exact transport (FiniteField.ringEquivOfCardEq ((ZMod.card 13).trans h.symm)) SunThirteen.cycle

end SunFinish

namespace SunBatchPrime

-- The letter identifies the common prefix. The final digit counts the remaining entries.
def rA1 (q a r x : ℕ) :=
  (q, a, r, [2, x])

def rA2 (q a r x y : ℕ) :=
  (q, a, r, [2, x, y])

def rA3 (q a r x y z : ℕ) :=
  (q, a, r, [2, x, y, z])

def rB1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, x])

def rB2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, x, y])

def rB3 (q a r x y z : ℕ) :=
  (q, a, r, [2, 3, x, y, z])

def rB4 (q a r x y z t : ℕ) :=
  (q, a, r, [2, 3, x, y, z, t])

def rC1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 11, x])

def rC2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 11, x, y])

def rD1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 13, x])

def rE1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, x])

def rE2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 5, x, y])

def rE4 (q a r x y z t : ℕ) :=
  (q, a, r, [2, 3, 5, x, y, z, t])

def rF1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, 11, x])

def rF2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 5, 11, x, y])

def rG1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, 13, x])

def rG2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 5, 13, x, y])

def rH1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, 17, x])

def rI1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, 7, x])

def rI2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 5, 7, x, y])

def rJ1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, 7, 11, x])

def rJ2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 5, 7, 11, x, y])

def rJ3 (q a r x y z : ℕ) :=
  (q, a, r, [2, 3, 5, 7, 11, x, y, z])

def rK1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 5, 7, 13, x])

def rL1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 7, x])

def rL2 (q a r x y : ℕ) :=
  (q, a, r, [2, 3, 7, x, y])

def rM1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 7, 11, x])

def rN1 (q a r x : ℕ) :=
  (q, a, r, [2, 3, 7, 11, 13, x])

def rO2 (q a r x y : ℕ) :=
  (q, a, r, [2, 5, x, y])

def rO3 (q a r x y z : ℕ) :=
  (q, a, r, [2, 5, x, y, z])

def certs0 : CertTable := [
  rA1 11 7 9 5,
  (17,6,2,[2]),
  rA1 19 3 5 3,
  rA1 23 11 16 11,
  rA1 29 3 4 7,
  rB1 31 12 14 5,
  rA1 37 6 3 3,
  rA1 41 7 2 5,
  rB1 43 19 15 7,
  rA1 47 11 36 23,
  rA1 53 3 7 13,
  rA1 59 11 12 29,
  rB1 61 7 36 5,
  rB1 67 3 4 11,
  rA2 71 14 27 5 7,
  rA1 73 14 48 3,
  rB1 79 7 72 13,
  rA1 83 6 30 41,
  rA1 89 7 53 11,
  rA1 97 15 2 3,
  rA1 101 3 70 5,
  rB1 103 6 2 17,
  rA1 107 6 19 53,
  rA1 109 11 31 3,
  rA1 113 6 41 7,
  rB1 127 7 42 7,
  rA2 131 18 125 5 13,
  rA1 137 6 25 17,
  rB1 139 3 99 23,
  rA1 149 3 103 37,
  rB1 151 7 45 5,
  rB1 157 7 3 13,
  rA1 163 3 57 3,
  rA1 167 35 25 83,
  rA1 173 3 4 43,
  rA1 179 7 129 89,
  rB1 181 19 60 5,
  rA2 191 22 10 5 19,
  rA1 193 20 137 3,
  rA1 197 3 4 7,
  rB1 199 39 47 11,
  rE1 211 3 6 7,
  rB1 223 11 143 37,
  rA1 227 6 78 113,
  rB1 229 8 204 19,
  rA1 233 6 120 29,
  rA2 239 14 3 7 17,
  rB1 241 35 50 5,
  rA1 251 19 28 5,
  rA1 263 15 89 131,
  rA1 269 3 182 67,
  rB1 271 27 112 5,
  rB1 277 6 141 23,
  rA2 281 13 175 5 7,
  rB1 283 18 174 47,
  rA1 293 3 198 73,
  rB1 307 14 177 17,
  rA2 311 23 218 5 31,
  rB1 313 15 128 13,
  rA1 317 3 216 79,
  rE1 331 12 30 11,
  rB1 337 11 155 7,
  rB1 349 33 202 29,
  rA1 353 6 120 11,
  rB1 367 11 268 61,
  rB1 373 6 194 31,
  rB1 379 3 129 7,
  rB1 397 6 202 11,
  rA1 401 13 220 5,
  rB1 409 22 243 17,
  rA2 419 11 154 11 19,
  rE1 421 23 258 7,
  rA2 431 14 218 5 43,
  rA1 433 20 218 3,
  rB1 439 24 422 73,
  rA2 443 6 75 13 17,
  rA1 449 13 348 7,
  rB1 457 31 385 19,
  rA2 461 3 311 5 23,
  rL1 463 6 2 11,
  rA1 487 7 419 3,
  rA2 491 7 422 5 7,
  rB1 499 8 438 83,
  rA2 521 7 151 5 13,
  rB1 523 3 356 29,
  rB1 541 11 251 5,
  rL1 547 3 6 13,
  rE1 571 18 34 19,
  rA1 577 29 459 3,
  rA2 599 23 444 13 23,
  rB1 601 43 15 5,
  rB1 607 6 307 101,
  rB1 613 6 411 17,
  rA2 617 6 313 7 11,
  rB1 619 3 210 103,
  rE1 631 13 535 7,
  rB1 643 12 537 107,
  rA2 647 11 590 17 19,
  rA2 659 7 566 7 47,
  rE1 661 7 5 11]

def orders0 := certs0.map fstP

lemma good0 : ∀ q ∈ orders0, Good q :=
  checkAll_sound certs0

def certs8 : CertTable := [
  rL1 16087 6 13407 383,
  rE1 16111 15 10743 179,
  rE1 16141 7 4616 269,
  rB2 16183 27 4797 29 31,
  rB2 16189 8 4052 19 71,
  rE1 16231 24 2 541,
  rL1 16339 3 4 389,
  rC1 16369 14 1172 31,
  rI1 16381 18 15472 13,
  rE1 16411 14 10551 547,
  rO2 16451 8 12341 7 47,
  rE1 16561 29 14849 23,
  rC1 16567 6 13808 251,
  rL1 16633 20 4160 11,
  rE1 16651 15 8882 37,
  rO2 16661 12 2778 7 17,
  rD1 16693 6 13912 107,
  rC1 16699 11 13664 23,
  rB2 16729 14 1198 17 41,
  rE1 16741 19 7051 31,
  rL1 16759 13 6448 19,
  rF1 16831 12 8420 17,
  rL1 16843 3 5621 401,
  rO2 16871 63 4018 7 241,
  rB2 16879 7 9649 29 97,
  rE1 16921 52 652 47,
  rL2 16927 12 11288 13 31,
  rC1 16963 3 6 257,
  rE1 16981 7 9705 283,
  rB2 16987 20 4249 19 149,
  rE1 17011 3 5674 7,
  rC1 17029 18 6625 43,
  rE1 17041 14 13391 71,
  rL1 17053 6 4 29,
  rL1 17137 30 9141 17,
  rE1 17191 27 3822 191,
  rB2 17203 3 5737 47 61,
  rD1 17239 24 2 17,
  rO3 17291 7 14824 7 13 19,
  rC1 17293 8 3 131,
  rD1 17317 6 14434 37,
  rE1 17341 19 3652 17,
  rC1 17359 30 4631 263,
  rL1 17389 40 16086 23,
  rE1 17401 22 16612 29,
  rI1 17431 14 16188 83,
  rB2 17443 3 11635 17 19,
  rB2 17467 13 12094 41 71,
  rF1 17491 11 14312 53,
  rB2 17539 12 7309 37 79,
  rE1 17551 7 7524 13,
  rE1 17581 18 2933 293,
  rL1 17599 7 15087 419,
  rC1 17623 6 14687 89,
  rL1 17683 18 15722 421,
  rD1 17707 18 8855 227,
  rB2 17749 11 5 17 29,
  rE1 17761 93 2102 37,
  rE1 17791 7 5087 593,
  rI1 17851 3 4 17,
  rD1 17863 21 5106 229,
  rE1 17881 34 15779 149,
  rE1 17911 12 2987 199,
  rB2 17923 3 4 29 103,
  rB2 17959 7 2 41 73,
  rE1 17971 51 4582 599,
  rL1 17977 38 5678 107,
  rB2 18013 14 2576 19 79,
  rB2 18043 3 6017 31 97,
  rI1 18061 11 11498 43,
  rD1 18097 23 2 29,
  rE1 18121 47 8870 151,
  rB2 18127 6 15108 19 53,
  rO2 18131 8 15869 7 37,
  rE1 18181 14 6496 101,
  rE1 18211 13 4204 607,
  rC1 18217 21 11281 23,
  rL1 18229 18 11141 31,
  rE1 18301 7 2616 61,
  rL1 18313 30 14041 109,
  rL1 18397 14 17084 73,
  rB2 18427 3 12289 37 83,
  rL1 18439 7 15807 439,
  rE1 18451 12 12304 41,
  rI1 18481 58 18164 11,
  rB2 18493 6 12330 23 67,
  rE1 18541 29 14706 103,
  rB2 18583 11 13516 19 163,
  rE1 18661 31 5419 311,
  rC1 18679 12 7784 283,
  rI1 18691 34 10446 89,
  rB2 18787 3 6267 31 101,
  rL1 18859 3 4 449,
  rB2 18973 6 4 17 31,
  rE1 19051 3 6353 127,
  rL1 19069 19 2009 227,
  rE1 19081 34 13471 53,
  rF1 19141 7 5472 29,
  rB2 19183 13 11807 23 139,
  rC1 19207 6 3203 97]

def orders8 := certs8.map fstP

lemma good8 : ∀ q ∈ orders8, Good q :=
  checkAll_sound certs8

def certs16 : CertTable := [
  rE2 102811 3 34274 23 149,
  rC2 102829 22 28046 19 41,
  rL2 102859 11 46757 31 79,
  rE2 102931 15 41175 47 73,
  rE2 103171 15 34393 19 181,
  rE2 103231 7 44244 31 37,
  rF1 103291 11 84512 313,
  rI1 103951 7 74255 11,
  rB3 104053 7 59462 13 23 29,
  rL2 104119 7 2 37 67,
  rI1 104161 38 32895 31,
  rF1 104281 47 53251 79,
  rL2 104287 6 86907 13 191,
  rE2 104311 7 74510 19 61,
  rC2 104347 12 26089 17 31,
  rH1 104551 24 87128 41,
  rL2 104623 48 87187 47 53,
  rC2 104677 21 39878 13 61,
  rG1 104911 7 14989 269,
  rI1 105211 13 64747 167,
  rM1 105337 47 2 19,
  rL2 105379 3 35134 13 193,
  rL2 105673 20 36990 17 37,
  rG1 105691 3 4 271,
  rJ1 106261 19 72708 23,
  rE2 106531 22 14528 53 67,
  rF2 106591 12 26649 17 19,
  rI1 106681 47 70367 127,
  rG1 106861 8 26723 137,
  rE2 107071 24 66921 43 83,
  rI1 107101 14 99456 17,
  rL2 107227 23 32636 23 37,
  rF1 107251 27 71504 13,
  rL2 107563 12 53787 13 197,
  rF1 107581 7 61476 163,
  rG1 107641 34 6334 23,
  rM1 107647 6 53835 233,
  rE2 107671 7 30765 37 97,
  rE2 107881 157 18554 29 31,
  rI1 107941 14 69392 257,
  rE2 107971 13 91363 59 61,
  rM1 108109 71 36545 13,
  rG1 108421 18 42165 139,
  rL2 108529 62 91026 17 19,
  rJ1 108571 8 95004 47,
  rH1 108631 24 27159 71,
  rC2 108967 6 36326 13 127,
  rI1 108991 7 46716 173,
  rH1 109141 31 98580 107,
  rL2 109159 7 2 23 113,
  rI1 109201 47 97588 13,
  rE2 109471 27 101364 41 89,
  rI1 109621 11 59795 29,
  rE2 109741 14 23519 31 59,
  rI1 109831 13 76038 523,
  rF1 109891 3 4 37,
  rF1 110221 8 82668 167,
  rM1 110419 27 102241 239,
  rE2 110491 3 5 29 127,
  rE2 110581 43 48863 19 97,
  rI1 110881 116 16251 11,
  rL2 110923 8 27735 19 139,
  rI1 111091 3 37038 23,
  rF1 111211 8 97311 337,
  rI1 111301 32 100868 53,
  rI1 111721 69 103627 19,
  rF1 111871 12 46614 113,
  rL2 111973 6 55995 31 43,
  rE2 112111 24 51386 37 101,
  rE2 112291 8 98256 19 197,
  rI1 112771 3 75187 179,
  rL2 113023 6 75352 13 23,
  rE2 113161 43 60530 23 41,
  rH1 113731 13 52497 223,
  rL2 113989 40 19950 23 59,
  rI1 114031 7 16292 181,
  rI1 114451 8 42922 109,
  rL2 114493 15 76331 29 47,
  rE2 114571 3 38193 19 67,
  rM1 114577 40 28647 31,
  rI1 114661 55 35442 13,
  rH1 115771 3 77198 227,
  rF1 115831 15 54056 13,
  rM1 115963 3 4 251,
  rI1 116131 13 44668 79,
  rI1 116341 23 55643 277,
  rF1 116491 3 38834 353,
  rC2 116689 84 59735 13 17,
  rH1 116791 12 58400 229,
  rJ1 117811 3 4 17,
  rE2 117991 12 19667 19 23,
  rG1 118171 8 59087 101,
  rF1 118471 12 49364 359,
  rE2 118681 74 72172 23 43,
  rL2 118819 8 44560 23 41,
  rH1 118831 22 91825 233,
  rI1 118861 38 25025 283,
  rL2 118903 6 99087 19 149,
  rF1 119131 3 5 19,
  rE2 119191 15 103304 29 137]

def orders16 := certs16.map fstP

lemma good16 : ∀ q ∈ orders16, Good q :=
  checkAll_sound certs16


def certs1 : CertTable := [
  rB1 673 20 439 7,
  rA2 683 6 115 11 31,
  rE1 691 13 533 23,
  rA2 701 3 471 5 7,
  rB1 709 18 277 59,
  rB1 727 6 488 11,
  rB1 733 7 420 61,
  rB1 739 8 649 41,
  rA2 743 14 691 7 53,
  rB1 751 15 2 5,
  rB1 757 15 204 7,
  rA2 761 12 573 5 19,
  rB1 787 3 529 131,
  rB1 811 14 465 5,
  rA2 821 3 4 5 41,
  rB1 823 7 707 137,
  rA2 827 7 710 7 59,
  rB1 829 22 39 23,
  rB1 853 7 490 71,
  rC1 859 3 5 13,
  rB1 877 6 587 73,
  rA2 881 7 381 5 11,
  rB1 883 3 4 7,
  rB1 907 3 305 151,
  rO2 911 22 250 7 13,
  rB1 919 15 799 17,
  rB1 937 11 600 13,
  rA2 941 3 4 5 47,
  rA2 947 6 159 11 43,
  rA2 953 11 261 7 17,
  rL1 967 6 807 23,
  rA2 971 11 709 5 97,
  rE1 991 7 145 11,
  rB1 997 18 57 83,
  rB1 1009 23 835 7,
  rA2 1013 8 130 11 23,
  rE1 1021 31 528 17,
  rA2 1031 35 60 5 103,
  rB1 1033 11 96 43,
  rB1 1039 12 955 173,
  rE1 1051 8 133 7,
  rA2 1061 3 358 5 53,
  rB1 1063 21 255 59,
  rB1 1069 7 612 89,
  rB1 1087 11 100 181,
  rA2 1091 18 487 5 109,
  rL1 1093 15 440 13,
  rA2 1103 11 1004 19 29,
  rB1 1117 18 1056 31,
  rC1 1123 3 10 17,
  rB1 1129 34 300 47,
  rA2 1151 39 385 5 23,
  rA2 1163 6 195 7 83,
  rE1 1171 3 394 13,
  rA2 1181 8 1035 5 59,
  rB1 1201 34 391 5,
  rB1 1213 6 4 101,
  rA2 1223 20 185 13 47,
  rE1 1231 24 2 41,
  rB1 1237 6 826 103,
  rB1 1249 22 740 13,
  rA2 1259 11 688 17 37,
  rA2 1277 3 854 11 29,
  rB1 1279 22 757 71,
  rA2 1289 12 753 7 23,
  rE1 1291 3 449 43,
  rA2 1301 3 9 5 13,
  rL1 1303 7 560 31,
  rE1 1321 14 852 11,
  rD1 1327 6 1107 17,
  rA2 1361 7 391 5 17,
  rE1 1381 11 757 23,
  rB1 1399 27 882 233,
  rB1 1423 7 205 79,
  rA2 1427 6 716 23 31,
  rL1 1429 30 525 17,
  rB1 1447 21 1380 241,
  rA2 1451 7 1039 5 29,
  rB1 1453 32 774 11,
  rE1 1471 30 1423 7,
  rA2 1481 39 153 5 37,
  rD1 1483 3 4 19,
  rB1 1489 35 980 31,
  rA2 1499 7 645 7 107,
  rA2 1511 23 199 5 151,
  rE1 1531 3 16 17,
  rB1 1543 6 259 257,
  rB1 1549 19 1143 43,
  rA2 1559 38 1191 19 41,
  rB1 1567 6 263 29,
  rA2 1571 11 1146 5 157,
  rB1 1579 13 367 263,
  rA2 1583 15 529 7 113,
  rL1 1597 34 189 19,
  rA2 1607 11 1170 11 73,
  rB1 1609 29 390 67,
  rA2 1613 8 407 13 31,
  rB1 1621 18 4 5,
  rB1 1627 13 502 271,
  rB1 1657 40 1451 23]

def orders1 := certs1.map fstP

lemma good1 : ∀ q ∈ orders1, Good q :=
  checkAll_sound certs1

def certs9 : CertTable := [
  rE1 19231 7 2749 641,
  rL1 19237 18 2140 229,
  rD1 19267 20 16378 19,
  rC1 19273 31 4975 73,
  rH1 19381 31 3127 19,
  rD1 19423 6 12952 83,
  rL1 19447 7 16673 463,
  rF1 19471 12 6494 59,
  rB2 19483 3 6497 17 191,
  rL1 19489 62 8803 29,
  rE1 19501 7 8363 13,
  rI1 19531 32 1222 31,
  rB2 19597 6 13068 23 71,
  rB2 19609 66 10697 19 43,
  rE1 19681 34 13895 41,
  rB2 19687 6 9847 17 193,
  rL1 19699 8 17238 67,
  rB2 19717 8 14790 31 53,
  rE1 19801 39 15233 11,
  rD1 19813 7 8494 127,
  rE1 19861 31 17940 331,
  rM1 19867 3 9 43,
  rG1 19891 3 4 17,
  rL1 19993 31 8387 17,
  rE2 20011 22 14555 23 29,
  rO3 20021 15 1336 7 11 13,
  rD1 20047 11 16406 257,
  rE1 20071 15 1340 223,
  rE1 20101 24 7540 67,
  rB2 20149 11 5498 23 73,
  rE1 20161 39 11893 7,
  rL1 20287 6 3385 23,
  rE1 20341 7 5 113,
  rD1 20359 12 3395 29,
  rB2 20407 6 6809 19 179,
  rE1 20431 22 6502 227,
  rE1 20521 47 8734 19,
  rE1 20551 23 18766 137,
  rC1 20593 15 9612 13,
  rE1 20611 38 8137 229,
  rE1 20641 69 18548 43,
  rL2 20707 12 6904 17 29,
  rE1 20731 3 6918 691,
  rL2 20749 30 19367 13 19,
  rC1 20857 20 13559 79,
  rL1 20959 12 15724 499,
  rD1 20983 6 11 269,
  rE1 21001 89 3777 7,
  rE1 21031 24 2632 701,
  rE1 21061 32 2634 13,
  rE1 21121 115 1103 11,
  rD1 21139 3 14099 271,
  rC1 21187 3 6 107,
  rI1 21211 3 4 101,
  rC2 21319 15 7110 17 19,
  rL1 21379 3 14259 509,
  rE2 21391 30 20679 23 31,
  rE1 21481 35 17186 179,
  rC1 21517 6 10762 163,
  rD1 21529 58 17819 23,
  rL1 21589 24 8997 257,
  rC1 21649 29 748 41,
  rE1 21661 7 6190 19,
  rL1 21673 30 14450 43,
  rE1 21751 7 2 29,
  rL1 21757 6 14507 37,
  rL1 21799 14 20243 173,
  rI1 21841 77 3405 13,
  rE1 21961 69 21326 61,
  rE1 21991 7 15710 733,
  rD1 21997 8 5507 47,
  rE1 22051 8 19297 7,
  rL1 22093 15 2947 263,
  rF1 22111 13 20412 67,
  rE1 22171 13 8532 739,
  rE1 22291 11 10134 743,
  rL1 22303 7 3188 59,
  rE1 22381 11 4071 373,
  rF1 22441 57 7876 17,
  rE1 22531 3 4 751,
  rD1 22543 12 7516 17,
  rC1 22573 7 6452 19,
  rG1 22621 18 5029 29,
  rL1 22639 7 3236 11,
  rE1 22651 15 12082 151,
  rE1 22741 8 17058 379,
  rL1 22807 7 6518 181,
  rE1 22861 7 16337 127,
  rE1 22921 14 11463 191,
  rG1 23011 8 2880 59,
  rL1 23017 70 10852 137,
  rL1 23059 8 20178 61,
  rE1 23071 23 11035 769,
  rE1 23131 11 4207 257,
  rL2 23143 6 15432 19 29,
  rC1 23167 6 11590 13,
  rL1 23227 19 2446 79,
  rE1 23251 3 6 31,
  rL1 23269 19 12249 277,
  rI1 23311 7 3334 37]

def orders9 := certs9.map fstP

lemma good9 : ∀ q ∈ orders9, Good q :=
  checkAll_sound certs9

def certs17 : CertTable := [
  rE2 119311 22 92198 41 97,
  rM1 119659 11 97904 37,
  rI1 119701 30 71822 19,
  rH1 119851 32 71163 47,
  rE2 119971 11 21814 31 43,
  rJ1 120121 59 107908 13,
  rI1 120331 3 40120 191,
  rG1 120511 42 83211 103,
  rH1 120871 24 20147 79,
  rI1 121171 13 27967 577,
  rG1 121291 12 70756 311,
  rF1 121441 35 114503 23,
  rM1 121507 3 13 263,
  rI1 121591 27 22518 193,
  rI1 122011 8 15253 83,
  rE2 122131 27 67852 23 59,
  rE2 122611 13 28296 61 67,
  rF1 122761 131 59976 31,
  rF1 123091 3 41034 373,
  rL2 123397 33 33655 13 113,
  rG1 123631 15 4 317,
  rM1 123817 35 10614 67,
  rG1 124021 19 52221 53,
  rE2 124231 7 35498 41 101,
  rL2 124489 67 111484 13 19,
  rI1 124951 7 2 17,
  rE2 125131 3 6 43 97,
  rI1 125371 8 109701 199,
  rF1 125731 13 48361 127,
  rI1 125791 24 68138 599,
  rM1 126127 12 42044 13,
  rI1 126211 3 84145 601,
  rE2 126271 24 10524 23 61,
  rI1 126421 30 80069 43,
  rH1 126481 29 30534 31,
  rE2 126541 54 79675 19 37,
  rI1 126631 7 18092 67,
  rE2 126691 3 4 41 103,
  rI1 127051 3 21 11,
  rI1 127261 11 57849 101,
  rI1 127681 52 58931 19,
  rF1 127711 12 4 43,
  rG1 127921 57 4490 41,
  rK1 128311 31 111756 47,
  rE2 128341 19 47286 23 31,
  rM1 128437 6 21410 139,
  rI1 128521 23 50297 17,
  rE2 128761 22 29267 29 37,
  rI1 128941 47 115225 307,
  rI1 129361 53 2443 11,
  rE2 129631 13 9974 29 149,
  rF1 130021 7 92886 197,
  rI1 130201 38 65103 31,
  rG1 130261 31 4203 167,
  rI1 130411 3 43481 23,
  rE2 130531 11 23734 19 229,
  rI1 130621 51 64031 311,
  rG1 130651 44 118775 67,
  rE2 130981 30 122250 37 59,
  rF1 131011 3 5 397,
  rI1 131041 47 100375 13,
  rH1 131071 13 50414 257,
  rE2 131101 18 14568 19 23,
  rE2 131371 3 43793 29 151,
  rG1 131431 24 32859 337,
  rH1 131581 14 18799 43,
  rJ1 131671 7 18817 19,
  rE2 132241 47 64715 19 29,
  rF1 132331 18 29410 401,
  rI1 132511 13 10195 631,
  rF1 132661 19 76805 67,
  rI1 132721 47 110133 79,
  rF1 133321 29 27586 101,
  rI1 133351 7 76205 127,
  rM1 133519 12 77888 17,
  rJ1 133981 19 7057 29,
  rG1 134161 63 129903 43,
  rI1 134191 7 76684 71,
  rE2 134851 3 89905 29 31,
  rH1 135151 12 33789 53,
  rI1 135241 58 20987 23,
  rF1 135301 31 113480 41,
  rI2 135661 23 70782 17 19,
  rG1 135721 35 104701 29,
  rG1 136111 60 24955 349,
  rI1 136501 43 117456 13,
  rF1 136621 71 36562 23,
  rI1 136711 12 113931 31,
  rF1 136951 12 68479 83,
  rI1 137131 8 68567 653,
  rH1 137191 13 73875 269,
  rI1 137341 31 57596 109,
  rF1 137941 8 103458 19,
  rN1 138139 11 50236 23,
  rI1 138181 24 17275 47,
  rG1 138451 3 9 71,
  rG1 138841 22 100977 89,
  rI1 139021 31 103147 331,
  rF1 139591 7 59828 47,
  rI1 139861 14 129875 37]

def orders17 := certs17.map fstP

lemma good17 : ∀ q ∈ orders17, Good q :=
  checkAll_sound certs17


def certs2 : CertTable := [
  rB1 1663 6 1387 277,
  rA2 1667 6 279 7 17,
  rB1 1669 7 478 139,
  rB1 1693 6 3 47,
  rB1 1699 12 427 283,
  rA2 1709 13 527 7 61,
  rA2 1721 13 663 5 43,
  rL1 1723 13 399 41,
  rE1 1741 19 278 29,
  rB1 1747 3 585 97,
  rB1 1753 15 587 73,
  rB1 1759 7 758 293,
  rB1 1777 11 972 37,
  rB1 1783 11 326 11,
  rA2 1787 6 597 19 47,
  rB1 1789 11 327 149,
  rB1 1801 79 1027 5,
  rA2 1811 19 860 5 181,
  rE1 1831 7 525 61,
  rA2 1847 20 648 13 71,
  rE1 1861 19 1471 31,
  rB1 1867 3 1249 311,
  rO2 1871 29 260 11 17,
  rB1 1873 35 1072 13,
  rA2 1877 3 4 7 67,
  rB1 1879 12 784 313,
  rA2 1901 15 1522 5 19,
  rA2 1931 14 553 5 193,
  rL1 1933 6 969 23,
  rE1 1951 12 979 13,
  rA2 1973 3 1318 17 29,
  rA2 1979 18 551 23 43,
  rB1 1987 3 667 331,
  rB1 1993 15 400 83,
  rB1 1999 7 861 37,
  rA3 2003 6 669 7 11 13,
  rE1 2011 8 1007 67,
  rB1 2017 38 1328 7,
  rB1 2029 7 1452 13,
  rB1 2053 6 690 19,
  rA2 2069 3 6 11 47,
  rA2 2081 22 1421 5 13,
  rB1 2083 3 697 347,
  rA2 2087 14 1939 7 149,
  rB1 2089 57 1174 29,
  rA2 2111 14 1058 5 211,
  rB1 2113 14 1058 11,
  rA2 2129 12 1776 7 19,
  rE1 2131 3 5 71,
  rB1 2137 31 139 89,
  rA2 2141 3 4 5 107,
  rL1 2143 6 1787 17,
  rB1 2161 57 532 5,
  rB1 2179 8 823 11,
  rB1 2203 12 1654 367,
  rA2 2213 3 4 7 79,
  rE1 2221 11 607 37,
  rB1 2239 24 188 373,
  rB1 2251 8 285 5,
  rB1 2269 19 957 7,
  rE1 2281 78 469 19,
  rB1 2287 20 345 127,
  rB1 2293 14 985 191,
  rA2 2297 6 390 7 41,
  rI1 2311 12 968 11,
  rA2 2339 8 587 7 167,
  rE1 2341 22 1812 13,
  rB2 2347 12 979 17 23,
  rA2 2351 52 1584 5 47,
  rE1 2371 3 1585 79,
  rB1 2377 20 2022 11,
  rO2 2381 22 218 7 17,
  rB1 2383 6 403 397,
  rB1 2389 11 2174 199,
  rA2 2411 18 135 5 241,
  rA2 2423 11 2204 7 173,
  rL1 2437 6 4 29,
  rA2 2441 7 2100 5 61,
  rB1 2467 3 7 137,
  rB1 2473 31 721 103,
  rB1 2503 6 1671 139,
  rE1 2521 44 2 7,
  rO2 2531 7 1809 11 23,
  rB1 2539 3 850 47,
  rA2 2549 3 9 7 13,
  rE1 2551 31 742 17,
  rB1 2557 6 7 71,
  rO2 2591 29 984 7 37,
  rB1 2617 11 953 109,
  rA2 2621 3 878 5 131,
  rB1 2647 6 1767 7,
  rB1 2659 3 5 443,
  rE1 2671 15 1070 89,
  rB1 2677 8 1679 223,
  rB1 2683 3 904 149,
  rB1 2689 47 1489 7,
  rC1 2707 3 7 41,
  rA2 2711 29 1778 5 271,
  rB1 2713 23 1299 113,
  rB1 2719 13 1049 151]

def orders2 := certs2.map fstP

lemma good2 : ∀ q ∈ orders2, Good q :=
  checkAll_sound certs2

def certs10 : CertTable := [
  rE2 23371 3 15588 19 41,
  rF1 23431 14 5022 71,
  rM1 23563 3 4 17,
  rE1 23581 8 2949 131,
  rE1 23671 7 3385 263,
  rL1 23689 67 2 47,
  rE1 23761 29 10655 11,
  rL1 23773 6 11889 283,
  rC1 23827 3 15889 19,
  rL1 23857 20 8353 71,
  rD1 23869 7 3411 17,
  rL1 23899 3 15937 569,
  rE1 23911 39 1229 797,
  rH1 23971 15 20777 47,
  rE1 24061 14 5161 401,
  rF1 24091 12 2010 73,
  rL1 24109 18 16074 41,
  rE1 24121 14 5 67,
  rI1 24151 7 5 23,
  rG1 24181 51 18967 31,
  rE1 24391 31 22033 271,
  rF1 24421 8 3057 37,
  rE1 24481 89 3852 17,
  rI1 24571 29 4238 13,
  rE1 24631 43 22341 821,
  rE1 24691 3 8233 823,
  rI1 24781 18 16523 59,
  rE1 24841 29 5141 23,
  rL1 24907 8 21796 593,
  rL1 25033 44 8535 149,
  rE1 25111 14 10764 31,
  rL2 25117 20 22608 13 23,
  rE1 25171 18 12587 839,
  rE1 25261 8 3162 421,
  rE1 25321 23 4407 211,
  rI1 25411 8 12707 11,
  rE1 25471 31 9861 283,
  rL1 25537 30 11919 19,
  rE1 25561 44 2906 71,
  rL1 25579 3 8529 29,
  rI1 25621 14 7322 61,
  rF1 25741 30 7724 13,
  rE1 25771 3 17185 859,
  rE1 25801 22 23457 43,
  rL1 25873 131 24294 11,
  rE1 25951 7 11124 173,
  rE1 25981 14 18560 433,
  rI1 26041 53 3932 31,
  rL1 26083 8 9784 23,
  rE1 26161 53 14316 109,
  rL1 26209 34 18505 13,
  rE1 26251 3 8753 7,
  rE1 26371 8 3298 293,
  rE1 26431 13 2035 881,
  rE1 26641 22 3635 37,
  rE1 26701 30 6233 89,
  rE1 26731 11 24302 11,
  rE1 26821 19 19765 149,
  rE1 26881 77 15362 7,
  rH1 27031 7 15448 53,
  rF1 27061 8 20298 41,
  rI1 27091 8 4 43,
  rE1 27211 13 8374 907,
  rE1 27241 58 24425 227,
  rM1 27259 3 4 59,
  rE1 27271 39 18881 101,
  rE1 27361 29 2833 19,
  rE1 27481 62 19504 229,
  rE1 27541 31 3557 17,
  rE1 27631 7 15793 307,
  rG1 27691 15 9233 71,
  rE1 27751 12 4627 37,
  rL2 27847 7 11952 13 17,
  rE1 27901 8 6978 31,
  rE1 27961 14 23971 233,
  rF1 28051 3 4 17,
  rE1 28081 62 11777 13,
  rE1 28111 13 15139 937,
  rM1 28183 6 4699 61,
  rE1 28201 22 5130 47,
  rO3 28211 7 24182 7 13 31,
  rE1 28351 7 4052 7,
  rL1 28393 23 25926 13,
  rE1 28411 3 9474 947,
  rE1 28621 30 20990 53,
  rF1 28711 13 15464 29,
  rI1 28771 3 6 137,
  rC2 28843 3 6 19 23,
  rC2 29173 15 19451 13 17,
  rI1 29191 29 8054 139,
  rE1 29251 3 5 13,
  rE1 29401 38 27856 7,
  rL2 29527 6 24607 19 37,
  rL1 29569 59 19046 11,
  rH1 29581 11 8071 29,
  rI1 29611 8 7405 47,
  rG1 29641 29 8178 19,
  rE2 29671 13 13696 23 43,
  rE1 29761 67 2222 31,
  rL2 29947 18 19967 23 31]

def orders10 := certs10.map fstP

lemma good10 : ∀ q ∈ orders10, Good q :=
  checkAll_sound certs10

def certs18 : CertTable := [
  rF1 139921 43 117145 53,
  rI2 140071 60 98051 23 29,
  rE2 140221 18 54533 19 41,
  rI1 140281 52 91724 167,
  rM1 140449 83 25384 19,
  rH1 140761 43 9822 23,
  rG1 141181 7 100847 181,
  rF1 141241 58 87668 107,
  rI1 141961 44 45172 13,
  rF1 142231 12 71118 431,
  rI1 142381 11 103552 113,
  rI1 142591 13 120656 97,
  rF1 143551 7 20509 29,
  rF1 143881 35 94552 109,
  rI1 144271 15 57711 229,
  rI1 144481 107 98573 43,
  rF1 144541 8 108408 73,
  rI1 145531 18 113194 11,
  rF2 145861 42 3474 13 17,
  rI1 146161 47 55978 29,
  rF1 146191 27 32488 443,
  rF1 146521 47 49882 37,
  rI1 146581 31 137126 349,
  rG1 147031 22 60151 29,
  rI1 147211 39 33973 701,
  rG1 148201 83 49997 19,
  rI1 148471 7 106054 101,
  rI1 148891 3 99265 709,
  rI1 149101 11 108440 71,
  rF1 149161 29 133733 113,
  rI1 149521 52 69011 89,
  rI2 149731 19 78807 23 31,
  rJ1 150151 7 128703 13,
  rI1 150571 8 131751 239,
  rI1 150991 7 129423 719,
  rF1 151471 12 2 17,
  rI1 152041 38 100028 181,
  rI1 152461 24 107995 11,
  rI1 152671 7 5 727,
  rI2 153511 14 142550 17 43,
  rI1 154981 11 5 41,
  rI1 155191 7 88685 739,
  rI1 155821 11 99161 53,
  rI1 156241 52 78122 31,
  rJ1 157081 92 54638 17,
  rI1 157291 3 104867 107,
  rK1 158341 55 40306 29,
  rI1 158551 24 13215 151,
  rF2 158731 12 145505 13 37,
  rI1 159811 12 146497 761,
  rI1 160231 15 74776 109,
  rI1 160441 79 93423 191,
  rI1 160651 3 107107 17,
  rI1 160861 38 131231 383,
  rK1 161071 12 40269 59,
  rI1 161911 7 138789 257,
  rF2 162691 8 142359 17 29,
  rI1 162751 24 88158 31,
  rF2 163021 7 23292 13 19,
  rI1 163171 3 54393 37,
  rJ1 164011 8 82007 71,
  rI1 164431 7 23492 29,
  rI1 165901 19 52392 79,
  rF1 167311 30 150582 13,
  rI1 168211 19 150506 89,
  rJ1 168631 13 103774 73,
  rI2 171571 11 124780 19 43,
  rI1 174721 68 56529 13,
  rI1 174931 19 46036 17,
  rF2 175891 8 153909 13 41,
  rI1 176611 8 154537 29,
  rI1 178501 14 63752 17,
  rJ1 180181 23 94013 13,
  rK1 185641 94 118496 17,
  rN1 186187 8 46549 31,
  rI1 187111 27 166323 11,
  rI2 187531 8 164091 19 47,
  rI2 188791 12 157329 29 31,
  rJ1 189421 31 122209 41,
  rG2 192271 15 4 17 29,
  rF2 194371 3 4 19 31,
  rF2 197341 31 25465 13 23,
  rI2 198031 7 28294 23 41,
  rJ1 200971 3 66994 29,
  rK1 202021 41 197095 37,
  rI2 207061 24 120787 17 29,
  rK1 207481 88 127320 19,
  rI2 210631 14 120366 17 59,
  rF2 213181 23 46345 17 19,
  rJ1 214831 15 200511 31,
  rG2 214891 22 87911 19 29,
  rI2 217771 3 72593 17 61,
  rJ1 219451 3 73161 19,
  rJ1 224071 7 96036 97,
  rI2 227011 8 113507 23 47,
  rF2 227371 12 208425 13 53,
  rG2 229711 22 41767 19 31,
  rK1 232051 19 219839 17,
  rK1 234781 18 156523 43,
  rJ1 235621 31 220421 17]

def orders18 := certs18.map fstP

lemma good18 : ∀ q ∈ orders18, Good q :=
  checkAll_sound certs18


def certs3 : CertTable := [
  rI1 2731 8 2391 13,
  rA2 2741 3 1832 5 137,
  rB1 2749 7 1968 229,
  rB1 2767 6 2307 461,
  rE1 2791 39 2363 31,
  rB1 2797 6 4 233,
  rA2 2801 12 2336 5 7,
  rB1 2803 3 4 467,
  rB1 2833 11 517 59,
  rE1 2851 3 1907 19,
  rL1 2857 23 2113 17,
  rO2 2861 3 9 11 13,
  rD1 2887 6 483 37,
  rA3 2927 11 2130 7 11 19,
  rB1 2953 20 2512 41,
  rE1 2971 11 2702 11,
  rB1 3001 43 211 5,
  rO2 3011 40 2561 7 43,
  rB1 3019 3 1010 503,
  rC1 3037 6 3 23,
  rA2 3041 15 1421 5 19,
  rB1 3049 34 360 127,
  rE1 3061 14 1970 17,
  rL1 3067 3 4 73,
  rB1 3079 13 1660 19,
  rL1 3109 14 447 37,
  rE1 3121 63 2627 13,
  rB2 3163 19 334 17 31,
  rB1 3169 43 1549 11,
  rE1 3181 8 2390 53,
  rB1 3187 3 2129 59,
  rO2 3191 34 189 11 29,
  rB1 3217 46 1400 67,
  rO2 3221 15 217 7 23,
  rB1 3229 19 2551 269,
  rA2 3251 23 2828 5 13,
  rB1 3253 6 2170 271,
  rB1 3259 11 1483 181,
  rE1 3271 7 1871 109,
  rE1 3301 72 735 11,
  rB2 3307 3 11 19 29,
  rB1 3313 31 1177 23,
  rL1 3319 7 1431 79,
  rE1 3331 11 1213 37,
  rB1 3343 6 2231 557,
  rE1 3361 44 1682 7,
  rB1 3373 20 507 281,
  rE1 3391 12 850 113,
  rC1 3433 15 2 13,
  rB1 3463 6 579 577,
  rB1 3469 14 745 17,
  rC1 3499 3 4 53,
  rE1 3511 15 2 13,
  rB1 3517 7 1006 293,
  rB1 3529 38 280 7,
  rE1 3541 8 2218 59,
  rB1 3547 3 4 197,
  rB1 3559 31 1838 593,
  rI1 3571 3 1202 17,
  rB1 3583 6 1795 199,
  rB1 3607 6 2407 601,
  rL1 3613 15 243 43,
  rE1 3631 22 828 11,
  rB1 3637 15 1941 101,
  rB1 3643 3 2436 607,
  rB1 3673 11 1003 17,
  rE1 3691 3 2481 41,
  rL1 3697 41 452 11,
  rB1 3709 11 3 103,
  rB1 3727 11 2 23,
  rB1 3733 14 801 311,
  rL1 3739 8 1405 89,
  rB1 3769 35 755 157,
  rB1 3793 20 570 79,
  rL1 3823 7 553 13,
  rB1 3847 6 3207 641,
  rO2 3851 34 341 7 11,
  rB1 3853 7 1102 107,
  rB2 3877 21 1848 17 19,
  rL1 3907 3 6 31,
  rO2 3911 39 2008 17 23,
  rB1 3919 13 2112 653,
  rE1 3931 3 1313 131,
  rB1 3943 6 659 73,
  rB1 3967 13 2749 661,
  rB2 4003 3 1342 23 29,
  rE1 4021 19 3811 67,
  rC1 4027 12 1345 61,
  rB1 4051 13 313 5,
  rB1 4057 31 2620 13,
  rC1 4093 6 2730 31,
  rE1 4111 31 2654 137,
  rB1 4129 14 2069 43,
  rL1 4159 12 2082 11,
  rB1 4177 11 1900 29,
  rE1 4201 38 1770 7,
  rB2 4219 3 2817 19 37,
  rE1 4231 30 1130 47,
  rL1 4243 3 1417 101,
  rE1 4261 8 3732 71]

def orders3 := certs3.map fstP

lemma good3 : ∀ q ∈ orders3, Good q :=
  checkAll_sound certs3

def certs11 : CertTable := [
  rH1 30091 22 28725 59,
  rE2 30211 3 9 19 53,
  rE1 30241 44 18559 7,
  rI1 30661 43 25671 73,
  rL2 30703 7 26321 17 43,
  rE1 30781 30 28730 19,
  rE1 30871 7 8822 7,
  rO3 30941 3 9 7 13 17,
  rE1 31051 12 28465 23,
  rI1 31081 52 600 37,
  rL2 31123 12 28531 13 19,
  rG1 31981 7 4572 41,
  rE2 32191 22 26340 29 37,
  rI1 32341 47 25462 11,
  rG1 32371 3 4 83,
  rL2 32719 7 28047 19 41,
  rM1 32803 12 10937 71,
  rI1 32971 12 2750 157,
  rG1 33151 43 20817 17,
  rI1 33181 18 22122 79,
  rF1 33331 12 30557 101,
  rI1 33391 7 19084 53,
  rE1 33601 44 16040 7,
  rI1 33811 48 8454 23,
  rG1 33931 3 22632 29,
  rH1 34171 3 11393 67,
  rI1 34231 7 24455 163,
  rO3 34511 22 9414 7 17 29,
  rI1 34651 3 11553 11,
  rF1 34981 19 7368 53,
  rE1 35281 93 34144 7,
  rF1 35311 12 20600 107,
  rI1 35491 8 26623 13,
  rO3 35531 11 9692 11 17 19,
  rE2 35671 22 2 29 41,
  rI1 35911 13 13816 19,
  rM1 36037 15 2404 13,
  rO3 36191 22 31258 7 11 47,
  rI1 36541 11 19935 29,
  rE2 36571 3 24385 23 53,
  rL2 36583 29 11355 13 67,
  rL2 36709 11 20027 19 23,
  rI1 37171 19 13696 59,
  rL2 37507 18 8339 19 47,
  rI1 37591 7 5374 179,
  rG1 37831 59 34626 97,
  rF1 37951 12 9489 23,
  rI1 38011 3 25347 181,
  (38039,22,17293,[2,7,11,13,19]),
  rF1 38281 94 30545 29,
  rI1 38431 7 5495 61,
  rF1 38611 11 17554 13,
  rL2 38767 11 4 13 71,
  rI1 38851 23 25339 37,
  rL2 39607 20 15844 23 41,
  rM1 39733 15 2651 43,
  rI1 39901 54 28819 19,
  rI1 40111 13 6172 191,
  rE2 40471 7 11565 19 71,
  rI1 40531 3 9 193,
  rF1 40591 27 10525 41,
  rL2 40699 3 9 17 19,
  rO3 41231 34 26680 7 19 31,
  rG1 41341 7 23626 53,
  rL2 41413 14 26624 17 29,
  rL2 41539 19 6561 23 43,
  rE2 41611 3 4 19 73,
  rF1 41911 7 5989 127,
  rM1 42043 12 10513 13,
  rE2 42181 11 23010 19 37,
  rH1 42331 8 37041 83,
  rF1 42571 3 14194 43,
  rI1 42841 38 34951 17,
  rF1 42901 7 24516 13,
  rM1 42967 11 31250 31,
  rB3 42979 18 26266 13 19 29,
  rI1 43051 3 28705 41,
  rI1 43261 42 17512 103,
  rG1 43291 15 14433 37,
  rE2 43711 27 11336 31 47,
  rC2 43759 7 37511 13 17,
  rJ1 43891 12 21947 19,
  rG1 44071 24 14694 113,
  rF1 44221 23 1925 67,
  rL2 44269 23 40422 17 31,
  rH1 44371 3 29585 29,
  rL2 44773 23 1949 13 41,
  rG1 44851 11 4079 23,
  rL2 45319 30 13597 13 83,
  rL2 45403 8 17029 23 47,
  rF1 45541 30 33398 23,
  rB3 45943 7 26256 13 19 31,
  rG1 46021 29 25392 59,
  rC2 46399 22 44291 19 37,
  rK1 46411 29 16005 17,
  rM1 46663 6 38888 101,
  rO3 46691 7 33354 7 23 29,
  rI1 46831 13 18013 223,
  rF1 46861 29 4850 71,
  rL2 46957 20 32872 13 43]

def orders11 := certs11.map fstP

lemma good11 : ∀ q ∈ orders11, Good q :=
  checkAll_sound certs11

def certs19 : CertTable := [
  rK1 242971 11 198800 89,
  rI2 243391 15 48680 19 61,
  rJ1 244861 18 149639 53,
  rN1 246247 6 2 41,
  rI2 247381 42 235602 19 31,
  rF2 248821 24 186618 13 29,
  rJ1 251791 7 2 109,
  rG2 251941 30 184758 17 19,
  rF2 258061 7 36869 17 23,
  rJ1 261031 12 65259 113,
  rK1 264811 27 137311 97,
  rJ1 267961 52 133983 29,
  rB4 269179 11 146826 7 13 17 29,
  rJ1 270271 12 157664 13,
  rJ1 272581 31 43966 59,
  rG2 274171 8 5 19 37,
  rN1 276277 18 184187 23,
  rG2 278071 24 69519 23 31,
  rK1 281191 7 160684 103,
  rJ1 284131 11 258302 41,
  rG2 285091 11 103673 17 43,
  rK1 289381 31 168029 53,
  rI2 291271 27 248121 19 73,
  rF2 291721 38 115156 13 17,
  rF2 296011 3 21 13 23,
  rJ1 297991 7 42574 43,
  rJ1 300301 43 146660 13,
  rG2 304981 7 174276 17 23,
  rI2 305971 3 9 31 47,
  rK1 308491 32 250650 113,
  rJ1 309541 19 293251 67,
  rI2 310591 27 57518 17 29,
  rJ1 314161 38 57875 17,
  rJ1 316471 7 45224 137,
  rK1 316681 38 33336 29,
  rI2 317731 3 105922 17 89,
  rN1 318319 55 46302 53,
  rJ1 318781 41 31102 23,
  rJ1 321091 11 4 139,
  rI2 322771 3 107602 29 53,
  rK1 324871 67 58187 17,
  rJ1 330331 41 80570 13,
  rI2 331171 12 303575 19 83,
  rI2 332011 8 41505 17 31,
  (336491,11,5,[2,5,7,11,19,23]),
  rJ1 337261 14 72273 73,
  rI2 339151 7 48454 17 19,
  rF2 342211 35 19556 17 61,
  rN1 342343 6 57062 19,
  rI2 343141 34 90833 19 43,
  rK1 346711 24 101127 127,
  rI2 347131 12 202497 19 29,
  rF2 347821 8 260874 17 31,
  rJ1 348811 12 319745 151,
  rJ1 351121 164 6424 19,
  rG2 351391 38 27743 17 53,
  rF2 354091 3 4 29 37,
  rI2 355111 39 63739 19 89,
  (355811,7,152492,[2,5,7,13,17,23]),
  rF2 356731 8 312142 23 47,
  rI2 357421 47 266166 23 37,
  rJ1 358051 12 179031 31,
  rB4 358531 15 5 5 17 19 37,
  rI2 359311 7 307989 29 59,
  rB4 364183 46 292931 7 13 23 29,
  rI2 367711 7 105062 17 103,
  rG2 367771 15 196146 23 41,
  rI2 371071 7 106028 19 31,
  rK1 371281 38 3 17,
  rI2 371491 3 123838 29 61,
  rF2 373231 12 155518 13 29,
  rJ1 376531 42 358602 163,
  rI2 377581 19 218602 29 31,
  rG2 377911 15 151168 17 19,
  rB4 380563 33 357500 7 13 17 41,
  rI2 381991 7 218285 17 107,
  rB4 383839 12 95963 7 13 19 37,
  rJ1 385771 8 96445 167,
  rI2 387031 14 359387 19 97,
  rB4 389299 3 4 7 13 23 31,
  rJ1 390391 12 97599 13,
  rK1 395851 8 98965 29,
  rI2 396061 38 291837 23 41,
  rF2 398311 56 334298 17 71,
  rK1 398581 24 232507 73,
  rN1 402403 3 4 67,
  rI2 402991 35 184226 19 101,
  rF2 403261 8 50412 13 47,
  rG2 404431 12 67407 17 61,
  rI2 404671 12 168614 41 47,
  rI2 406981 70 52328 17 19,
  (410411,7,175893,[2,5,7,11,13,41]),
  rI2 410551 15 27372 17 23,
  rB4 412567 11 375063 7 11 19 47,
  rF2 415141 7 59307 17 37,
  rI2 415381 11 339860 23 43,
  rB4 416263 7 59469 7 11 17 53,
  rK1 417691 27 46412 17,
  rG2 418471 7 179351 29 37,
  rJ1 420421 51 115411 13]

def orders19 := certs19.map fstP

lemma good19 : ∀ q ∈ orders19, Good q :=
  checkAll_sound certs19


def certs4 : CertTable := [
  rO2 4271 14 3968 7 61,
  rL1 4327 7 1856 103,
  rB1 4357 6 2910 11,
  rO2 4421 11 1609 13 17,
  rC1 4423 6 739 67,
  rE1 4441 22 2 37,
  rD1 4447 7 637 19,
  rA3 4523 6 755 7 17 19,
  rE1 4561 23 3968 19,
  rE1 4591 12 767 17,
  rD1 4603 3 1537 59,
  rI1 4621 24 3660 11,
  rE1 4651 12 1164 31,
  rL1 4663 7 1338 37,
  rO2 4691 7 2015 7 67,
  rD1 4759 30 1429 61,
  rL1 4789 18 1332 19,
  rB1 4801 35 962 5,
  rI1 4831 13 2975 23,
  rB1 4861 30 2594 5,
  rB2 4903 6 3272 19 43,
  rO2 4931 11 1347 17 29,
  rE1 4951 7 2831 11,
  rL1 4957 6 2481 59,
  rL1 4999 13 1925 17,
  rE1 5011 3 3345 167,
  rE1 5101 31 4115 17,
  rB2 5107 3 1705 23 37,
  rL1 5167 13 796 41,
  rO2 5171 31 335 11 47,
  rL1 5209 23 229 31,
  rD1 5227 3 1750 67,
  rA3 5237 13 2821 7 11 17,
  rA3 5279 57 928 7 13 29,
  rE1 5281 29 2370 11,
  rB2 5407 21 1546 17 53,
  rC1 5413 6 3611 41,
  rL1 5419 19 287 43,
  rE1 5431 42 4010 181,
  rC1 5479 12 915 83,
  rL1 5503 11 1506 131,
  rE1 5521 29 2858 23,
  rO2 5531 11 4527 7 79,
  rE1 5581 23 488 31,
  rO2 5591 44 2798 13 43,
  rE1 5641 29 1559 47,
  rB2 5659 3 5 23 41,
  rE1 5701 7 3261 19,
  rO2 5741 11 2089 7 41,
  rC1 5743 11 5222 29,
  rE1 5791 7 829 193,
  rE1 5821 11 1060 97,
  rL1 5839 7 1670 139,
  rE1 5851 3 6 13,
  rE1 5881 53 3220 7,
  rL1 5923 3 1977 47,
  rO2 5981 11 2176 13 23,
  rM1 6007 40 752 13,
  rB2 6043 8 757 19 53,
  rC1 6073 20 2 23,
  rI1 6091 8 2292 29,
  rE1 6121 104 1237 17,
  rL1 6133 6 4092 73,
  rE1 6151 27 1368 41,
  rD1 6163 12 2056 79,
  rE1 6211 3 4147 23,
  rL1 6217 11 2829 37,
  rF1 6271 12 5229 19,
  rE1 6301 18 2102 7,
  rL1 6343 24 3437 151,
  rE1 6361 42 3182 53,
  rD1 6397 8 802 41,
  rE1 6421 18 4640 107,
  rL1 6427 20 4179 17,
  rE1 6451 12 1615 43,
  rL1 6469 31 5844 11,
  rO2 6491 7 5570 11 59,
  rL1 6553 11 1790 13,
  rE1 6571 11 4780 73,
  rO2 6581 15 5705 7 47,
  rL1 6637 6 4430 79,
  rE1 6661 14 3808 37,
  rL1 6679 15 4900 53,
  rE1 6691 3 2234 223,
  rD1 6709 7 2878 43,
  rC1 6733 21 963 17,
  rL1 6763 3 2257 23,
  rE1 6781 8 4242 113,
  rO2 6791 22 5866 7 97,
  rE1 6841 59 4871 19,
  rE1 6871 7 1967 229,
  rB2 6883 3 4595 31 37,
  rA3 6917 3 4619 7 13 19,
  rE1 6961 14 1495 29,
  rO2 6971 23 3335 17 41,
  rE1 6991 31 3610 233,
  rC1 6997 6 3501 53,
  rB2 7039 7 5030 17 23,
  rB2 7069 7 1011 19 31,
  rO2 7151 22 3252 11 13]

def orders4 := certs4.map fstP

lemma good4 : ∀ q ∈ orders4, Good q :=
  checkAll_sound certs4

def certs12 : CertTable := [
  rC2 47059 3 4 23 31,
  rH1 47431 13 10948 31,
  rG1 47581 11 12983 61,
  rO3 47741 19 25128 7 11 31,
  rI1 47881 94 20376 19,
  rM1 48049 74 7793 13,
  rI1 48091 8 18039 229,
  rC2 48247 11 43862 17 43,
  rL2 48679 7 2 19 61,
  rC2 48907 3 4 13 19,
  rM1 48973 6 40814 53,
  rE2 48991 13 15076 23 71,
  rF1 49171 3 6 149,
  rO3 49211 7 42182 7 19 37,
  rL2 49477 18 10997 19 31,
  rG1 49531 11 27018 127,
  rF1 49831 13 7668 151,
  rL2 49939 8 6 29 41,
  rO3 50051 7 21452 7 11 13,
  rG1 50311 48 31446 43,
  rM1 50359 15 43646 109,
  rI1 50821 23 13259 11,
  rE2 51061 18 36879 23 37,
  rF1 51151 15 47743 31,
  rL2 51199 13 23633 23 53,
  rI1 51241 47 49062 61,
  rM1 51283 3 4 37,
  rF1 51481 35 41186 13,
  rH1 51511 12 21464 101,
  rC2 51613 6 17212 17 23,
  rK1 51871 29 1790 19,
  rB3 52027 3 34691 13 23 29,
  rI1 52081 59 40607 31,
  rI1 52291 8 6 83,
  rO3 52361 54 36848 7 11 17,
  rI1 52711 24 50518 251,
  rL2 52837 6 26421 17 37,
  rL2 52963 8 19866 13 97,
  rC2 53197 55 29018 13 31,
  rI1 53551 30 37487 17,
  rM1 53593 38 15517 29,
  rF1 53791 78 31724 163,
  rC2 53923 20 29659 19 43,
  rF1 54121 53 25531 41,
  rI1 54181 99 7116 43,
  rB3 54367 6 27187 13 17 41,
  rM1 54517 6 18187 59,
  rI1 54601 23 18995 13,
  rM1 54979 12 22909 17,
  rI1 55021 14 31447 131,
  rL2 55147 12 18384 13 101,
  rE2 55291 12 23039 19 97,
  rG1 55381 18 46154 71,
  rI1 55441 214 3628 11,
  rO3 55511 22 32803 7 13 61,
  rO3 55931 7 47945 7 17 47,
  rL2 55987 3 9 31 43,
  rF1 56101 40 11222 17,
  rC2 56167 13 34566 23 37,
  rL2 56239 7 32140 13 103,
  rF1 56431 12 47027 19,
  rH1 56611 29 54660 37,
  rL2 56659 3 4 19 71,
  rE2 56731 3 4 31 61,
  rM1 56827 3 4 41,
  rI1 56911 7 24399 271,
  rG1 56941 22 38825 73,
  rO3 57191 29 53248 7 19 43,
  rE2 57271 7 32728 23 83,
  rI1 57331 29 27680 13,
  rC2 57487 48 25152 13 67,
  rE2 57571 14 37011 19 101,
  rI1 57751 7 8252 11,
  rG1 58111 23 42954 149,
  rI1 58171 3 4 277,
  rF1 58411 11 15932 59,
  rL2 58549 11 10647 17 41,
  rO3 58631 23 53536 11 13 41,
  rE2 58711 7 25164 19 103,
  rF1 58741 19 30918 89,
  (58787,7,50390,[2,7,13,17,19]),
  rE2 58831 48 53930 37 53,
  rI1 59011 3 19682 281,
  rL2 59053 39 49969 19 37,
  rI1 59221 30 35534 47,
  rL2 59263 7 8474 17 83,
  rG1 59281 23 25778 19,
  rE2 59341 18 3299 23 43,
  rC2 59467 3 19825 17 53,
  rG1 59671 30 1991 17,
  rI1 60271 7 8615 41,
  rL2 60607 7 34636 13 37,
  rO3 60611 11 44082 11 19 29,
  rE2 60631 7 43319 43 47,
  rB3 60763 21 34723 13 19 41,
  rI1 60901 31 55009 29,
  rC2 60919 39 53110 13 71,
  rF1 61051 11 16652 37,
  rG1 61231 29 10559 157,
  rF1 61381 7 35076 31]

def orders12 := certs12.map fstP

lemma good12 : ∀ q ∈ orders12, Good q :=
  checkAll_sound certs12

def certs20 : CertTable := [
  (424271,22,115712,[2,5,7,11,19,29]),
  rN1 426427 12 106609 71,
  rI2 426931 60 206351 19 107,
  rB4 426973 6 213492 7 13 17 23,
  rJ1 427351 12 391741 37,
  rJ1 429661 42 419432 31,
  rI2 432391 7 2 29 71,
  rF2 432631 39 66560 19 23,
  rF2 433291 3 5 13 101,
  rB4 434011 8 54253 5 17 23 37,
  rI2 435541 11 118789 17 61,
  rI2 436171 13 167762 31 67,
  rG2 437191 84 275848 19 59,
  rN1 438439 12 109611 73,
  rF2 439891 8 384906 31 43,
  rF2 440221 8 110058 23 29,
  rB4 445741 11 364706 5 17 19 23,
  rG2 447331 3 5 31 37,
  rJ1 448141 118 235465 97,
  rJ1 450451 3 16 13,
  rK1 453181 79 435973 83,
  rI2 454021 30 393486 23 47,
  rB4 455431 12 379527 5 17 19 47,
  rN1 456457 30 258661 19,
  rF2 457711 7 65389 19 73,
  rF2 459031 30 244818 13 107,
  rG2 459421 87 126738 19 31,
  rJ1 459691 18 332002 199,
  rI2 460531 3 4 17 43,
  rI2 462841 79 193341 19 29,
  rB4 463387 3 4 7 11 17 59,
  rG2 463711 39 356702 29 41,
  rJ1 464311 54 292345 67,
  rB4 464647 6 4 7 13 23 37,
  rF2 465631 12 77607 17 83,
  rF2 467611 27 346380 13 109,
  rI2 467671 29 258027 17 131,
  rK1 469561 191 378600 43,
  rG2 470731 62 296106 17 71,
  rJ1 471241 142 265489 17,
  rI2 473971 12 236987 37 61,
  rI2 474811 8 5 17 19,
  rJ1 478171 11 391232 23,
  rK1 483211 11 307499 59,
  rG2 483991 47 267741 17 73,
  rK1 485941 79 473640 89,
  rG2 486331 27 450308 29 43,
  rI2 486781 59 239267 19 61,
  rB4 486949 14 104349 7 11 17 31,
  rI2 487831 14 139382 23 101,
  rF2 489061 54 208305 13 19,
  rI2 490771 59 366000 19 41,
  rF2 493351 23 471902 13 23,
  rJ1 494341 57 346907 107,
  rI2 494761 86 299159 19 31,
  rI2 496231 24 124060 17 139,
  rG2 496471 24 124120 19 67,
  rI2 497491 3 165844 23 103,
  rB4 499423 6 83239 7 11 23 47,
  rK1 499591 7 142742 61,
  rJ1 501271 31 242552 31,
  rK1 502321 34 29550 23,
  rK1 505051 3 168362 37,
  rI2 506731 32 253367 19 127,
  rI2 506941 31 327060 17 71,
  rK1 507781 34 373370 31,
  rF2 508531 11 462302 23 67,
  rJ1 512821 30 324789 37,
  rI2 514711 27 457522 19 43,
  rN1 516517 18 3 43,
  rI2 516811 11 422848 23 107,
  rF2 520411 3 173474 19 83,
  rJ1 522061 14 186452 113,
  rN1 522523 3 174181 29,
  rI2 523741 18 378260 29 43,
  rG2 523771 3 5 17 79,
  rJ1 526681 62 424746 19,
  rF2 527671 7 301528 13 41,
  rJ1 528991 12 132249 229,
  rG2 531571 23 369790 29 47,
  rB4 532267 20 106455 7 19 23 29,
  rI2 532771 3 177602 43 59,
  rF2 532951 39 95659 17 19,
  rI2 533821 54 494280 31 41,
  rI2 534661 30 106934 19 67,
  rK1 537811 34 94909 197,
  rB4 538357 15 107673 7 13 17 29,
  rJ1 540541 42 347492 13,
  rB4 541927 24 135484 7 11 17 23,
  rG2 543661 35 201933 17 41,
  rF2 544171 11 197885 17 97,
  rJ1 545161 52 157259 59,
  rI2 545791 7 155942 23 113,
  rI2 546631 7 390455 19 137,
  rG2 547171 19 460777 23 61,
  rJ1 547471 7 156431 79,
  rB4 547639 7 469409 7 13 17 59,
  rB4 549319 12 503547 7 11 29 41,
  rI2 550621 14 117993 19 23,
  rI2 550831 13 338975 43 61]

def orders20 := certs20.map fstP

lemma good20 : ∀ q ∈ orders20, Good q :=
  checkAll_sound certs20


def certs5 : CertTable := [
  rD1 7177 30 2 23,
  rO2 7211 8 2707 7 103,
  rB2 7243 3 4835 17 71,
  rL1 7309 31 3538 29,
  rE1 7321 56 1570 61,
  rD1 7333 15 4890 47,
  rE1 7351 7 2109 7,
  rL1 7393 20 4807 11,
  rG1 7411 3 4948 19,
  rC1 7459 3 2489 113,
  rL1 7477 15 4986 89,
  rO2 7481 7 3208 11 17,
  rO2 7541 3 9 13 29,
  rB2 7549 7 5 17 37,
  rE1 7561 38 1792 7,
  rF1 7591 22 692 23,
  rL1 7603 3 2537 181,
  rE1 7621 18 848 127,
  rB2 7639 12 1911 19 67,
  rL1 7687 11 4194 61,
  rC1 7723 12 2576 13,
  rE1 7741 8 5808 43,
  rB2 7753 40 3878 17 19,
  rC1 7789 22 7436 59,
  rB2 7867 14 2811 19 23,
  rD1 7879 15 6830 101,
  rE1 7951 13 1225 53,
  rA3 8009 38 3584 7 11 13,
  rE1 8011 27 4452 89,
  rC1 8053 6 5370 61,
  rB2 8059 8 3025 17 79,
  rE1 8161 23 3905 17,
  rO2 8171 8 7151 19 43,
  rB2 8179 3 2731 29 47,
  rI1 8191 34 5542 13,
  rE1 8221 8 1030 137,
  rD1 8269 11 4512 53,
  rE1 8311 15 1112 277,
  rL1 8317 20 6243 11,
  rB2 8419 14 6616 23 61,
  rE1 8431 12 1407 281,
  rL1 8443 18 6099 67,
  rE1 8461 7 2423 47,
  rB2 8467 3 2825 17 83,
  rE1 8521 23 6301 71,
  rL1 8527 6 7107 29,
  rF1 8581 7 2456 13,
  rC1 8647 6 7207 131,
  rO2 8681 42 7442 7 31,
  rE1 8731 3 2921 97,
  rL1 8737 80 984 13,
  rO2 8741 3 4 19 23,
  rE1 8761 38 924 73,
  rM1 8779 12 734 19,
  rA3 8807 15 7047 7 17 37,
  rE1 8821 11 2407 7,
  rL1 8863 6 2960 211,
  rA3 8867 6 4 11 13 31,
  rD1 8893 6 4450 19,
  rA3 8933 3 2989 7 11 29,
  rE1 8941 23 1556 149,
  rG1 8971 3 6 23,
  rB2 9007 6 7508 19 79,
  rO2 9011 8 7887 17 53,
  rC1 9043 13 3482 137,
  rD1 9049 23 5903 29,
  rE1 9091 12 3033 101,
  rB2 9103 21 2602 37 41,
  rC1 9109 30 3341 23,
  rE1 9151 34 8076 61,
  rL1 9157 19 6267 109,
  rE1 9181 38 4350 17,
  rL1 9199 12 2301 73,
  rI1 9241 53 5755 11,
  rL2 9283 8 3485 13 17,
  rO2 9311 22 848 7 19,
  rB2 9349 14 7348 19 41,
  rE1 9391 14 4698 313,
  rE1 9421 24 3927 157,
  rO2 9431 14 8759 23 41,
  rC1 9439 23 2053 13,
  rO2 9461 19 6476 11 43,
  rB2 9463 12 3156 19 83,
  rO2 9491 11 4317 13 73,
  rE1 9511 13 734 317,
  rO2 9521 12 797 7 17,
  rB2 9547 3 6369 37 43,
  rL1 9619 3 4 229,
  rE1 9631 27 5353 107,
  rI1 9661 40 4349 23,
  rC1 9769 52 9207 37,
  rE1 9781 11 5339 163,
  rL1 9787 23 3831 233,
  rO2 9791 38 1805 11 89,
  rE1 9811 8 8589 109,
  rL1 9829 51 8481 13,
  rB2 9859 3 4 31 53,
  rI1 9871 12 5761 47,
  rE1 9901 18 7152 11,
  rD1 9907 3 3305 127]

def orders5 := certs5.map fstP

lemma good5 : ∀ q ∈ orders5, Good q :=
  checkAll_sound certs5

def certs13 : CertTable := [
  rM1 61909 38 22810 67,
  rG1 62011 11 5639 53,
  rL2 62119 14 4439 17 29,
  rE2 62131 3 20714 19 109,
  rE2 62311 7 2 31 67,
  rB3 62323 3 11 13 17 47,
  rI1 62581 31 8076 149,
  rF1 62701 38 39602 19,
  rH1 62731 11 34218 41,
  rK1 62791 15 41863 23,
  rF1 63031 12 31519 191,
  rI1 63211 12 57945 43,
  rH1 63241 22 14374 31,
  rL2 63337 20 3 13 29,
  rI1 63421 11 46126 151,
  rC2 63493 7 18142 13 37,
  rF1 63691 27 14155 193,
  rB3 63727 11 17382 13 19 43,
  rI1 63841 68 35677 19,
  rO3 64091 43 35773 13 17 29,
  rE2 64171 8 16048 23 31,
  rE2 64381 41 42399 29 37,
  rI1 64891 19 3417 103,
  rF1 65011 3 4 197,
  rI1 65101 38 39405 31,
  rL2 65437 15 17452 19 41,
  rI1 65521 74 50470 13,
  rE2 65551 13 35299 19 23,
  rI1 65731 34 50266 313,
  rM1 66067 8 6 13,
  rO3 66221 3 6 7 11 43,
  rG1 66301 23 8649 17,
  rI1 66361 62 24620 79,
  rL2 66403 3 9 17 31,
  rO3 66431 29 18327 7 13 73,
  rC2 66463 11 54380 19 53,
  rI1 66571 8 58254 317,
  rE2 66931 13 5151 23 97,
  rO3 67211 7 57611 11 13 47,
  rE2 67261 7 48048 19 59,
  rI1 67411 13 31115 107,
  rM1 67453 20 57339 73,
  rF1 67651 40 55814 41,
  rC2 67783 6 56487 13 79,
  rE2 67891 13 26113 31 73,
  rF1 68311 24 22774 23,
  rE2 68371 8 8550 43 53,
  rC2 68443 8 51336 17 61,
  rO3 68531 7 58742 7 11 89,
  rE2 68821 54 2550 31 37,
  rI1 68881 47 42503 41,
  rG1 69031 15 50625 59,
  rO3 69191 53 33944 11 17 37,
  rL2 69259 3 23089 17 97,
  rL2 69427 3 23145 19 29,
  rE2 69691 3 23254 23 101,
  rM1 69763 3 4 151,
  rI1 69931 8 8745 37,
  rE2 70111 13 21575 19 41,
  rB3 70123 3 23385 13 29 31,
  rI1 70141 14 60123 167,
  rI1 70351 7 60305 67,
  rH1 70381 31 15894 23,
  rF1 70621 7 20183 107,
  rM1 70687 6 2 17,
  rO3 70841 31 66272 7 11 23,
  rH1 70891 8 8863 139,
  rF1 70951 12 35478 43,
  rI1 70981 31 2292 13,
  rL2 71023 7 20298 19 89,
  rI1 71191 35 32546 113,
  rE2 71341 11 38915 29 41,
  rC2 71347 3 4 23 47,
  rL2 71527 11 45519 13 131,
  rB3 71707 3 47811 17 19 37,
  rG1 71761 88 66054 23,
  rI1 71821 34 19014 19,
  rF1 71941 18 15989 109,
  rM1 72073 31 53475 13,
  rE2 72211 3 5 29 83,
  rF1 72271 31 18652 73,
  rH1 72421 34 38343 71,
  rI1 72661 18 52480 173,
  rB3 72727 14 46755 17 23 31,
  rC2 72733 8 54552 19 29,
  rI1 72871 7 41648 347,
  rF2 72931 11 46415 13 17,
  rM1 72997 15 24336 79,
  rL2 73039 14 5219 37 47,
  rE2 73141 32 64001 23 53,
  rI1 73291 12 24433 349,
  rL2 73417 40 38546 19 23,
  rM1 73459 3 24489 53,
  rE2 73471 13 56518 31 79,
  rH1 73951 12 49308 29,
  rL2 74047 6 49368 41 43,
  rG1 74101 22 43790 19,
  rI1 74131 3 24724 353,
  rL2 74257 11 13504 13 17,
  rM1 74383 6 12401 23]

def orders13 := certs13.map fstP

lemma good13 : ∀ q ∈ orders13, Good q :=
  checkAll_sound certs13

def certs21 : CertTable := [
  rB4 551311 27 81678 5 17 23 47,
  rK1 551461 142 314567 101,
  rI2 551671 15 220670 37 71,
  rJ1 552091 11 501902 239,
  rN1 552553 71 15566 23,
  rI2 553351 13 255395 17 31,
  rF2 553411 3 6 13 43,
  rB4 554269 30 424941 11 13 17 19,
  rI2 554611 3 184880 19 139,
  rI2 560281 78 215494 23 29,
  rI2 560491 3 186833 17 157,
  rB4 562021 40 196709 5 17 19 29,
  rI2 562591 34 82735 19 47,
  rI2 564061 57 227606 17 79,
  rK1 565111 15 37676 23,
  rI2 567631 29 352324 17 53,
  rG2 568231 12 2 31 47,
  rG2 570181 24 166304 17 43,
  rI2 572461 44 377305 29 47,
  rJ1 572881 58 138286 31,
  rB4 573343 6 286681 7 11 17 73,
  rF2 573871 29 514507 37 47,
  rK1 576031 69 242101 211,
  rF2 577831 14 454012 17 103,
  rB4 581197 15 348723 7 11 17 37,
  rK1 581491 3 193840 71,
  rI2 582541 24 412636 19 73,
  rB4 584971 27 129995 5 17 31 37,
  rG2 585391 7 250886 19 79,
  rJ1 586741 18 4 127,
  rK1 586951 7 335405 43,
  rF2 587731 3 4 13 137,
  rG2 590071 24 565487 17 89,
  rB4 591091 3 197044 5 17 19 61,
  rI2 592621 47 353052 17 83,
  rI2 594091 51 232979 23 41,
  rI2 594511 12 495427 19 149,
  rK1 595141 11 541040 109,
  rJ1 595981 19 470513 43,
  rF2 599611 11 163532 23 79,
  rJ1 600601 87 510859 13,
  rJ1 605221 19 254832 131,
  rN1 606607 7 173322 101,
  rJ1 607531 35 486026 263,
  rF2 608191 12 2 19 97,
  rN1 612613 32 191443 17,
  rI2 614041 94 241698 17 43,
  rG2 615031 34 488408 19 83,
  rB4 616171 18 376550 5 19 23 47,
  rN1 618619 3 6 103,
  rK1 619711 12 361501 227,
  rB4 620311 24 284311 5 23 29 31,
  rG2 620491 11 112819 37 43,
  rF2 622051 11 565502 13 29,
  rI2 623071 7 89012 23 43,
  rG2 623221 30 353161 17 47,
  rF2 624031 15 582431 31 61,
  rK1 625171 3 208398 229,
  rJ1 626011 29 280627 271,
  rF2 626341 18 591546 13 73,
  rI2 627271 7 89617 29 103,
  rK1 627901 31 364589 23,
  rI2 631471 12 368360 31 97,
  rJ1 632941 18 35166 137,
  rF2 633271 7 90469 19 101,
  rF2 633931 3 4 17 113,
  rI2 635461 56 453902 17 89,
  rF2 639211 27 94700 13 149,
  rG2 640771 3 5 31 53,
  rI2 641131 3 213718 43 71,
  rK1 641551 38 270128 47,
  rJ1 644491 12 214833 31,
  rG2 644671 12 322339 19 29,
  rI2 644911 7 2 37 83,
  rK1 647011 8 80880 79,
  rF2 647131 8 566241 37 53,
  rF2 650761 14 46486 17 29,
  rF2 652081 43 394283 13 19,
  rF2 652741 8 407971 23 43,
  rI2 653311 7 559991 17 61,
  rF2 656371 3 218794 13 17,
  rI2 656671 12 164169 53 59,
  rK1 657931 32 246726 241,
  rJ1 658351 13 607714 19,
  rJ1 660661 51 440442 13,
  rF2 664621 18 480009 19 53,
  rI2 668221 19 527545 37 43,
  rB4 668611 3 4 5 17 19 23,
  rJ1 669901 32 376821 29,
  rI2 671161 116 121505 17 47,
  rK1 671581 54 198989 41,
  rF2 675511 12 168879 23 89,
  rK1 677041 77 430846 31,
  rJ1 681451 3 227153 59,
  rK1 685231 35 234938 251,
  rG2 689131 8 602991 19 31,
  rI2 690271 31 578939 19 173,
  rI2 691531 8 605091 37 89,
  rI2 692581 11 251854 17 97,
  rK1 693421 67 144895 127]

def orders21 := certs21.map fstP

lemma good21 : ∀ q ∈ orders21, Good q :=
  checkAll_sound certs21


def certs6 : CertTable := [
  rE1 9931 11 1807 331,
  rO2 9941 3 4 7 71,
  rC1 9967 6 1663 151,
  rL1 10039 15 6026 239,
  rC1 10099 3 4 17,
  rE1 10111 31 3263 337,
  rE1 10141 8 1269 13,
  rO2 10151 22 1386 7 29,
  rB2 10267 3 4 29 59,
  rO2 10271 35 588 13 79,
  rB2 10303 13 9512 17 101,
  rE1 10321 29 4985 43,
  rL1 10333 6 1730 41,
  rC1 10429 8 6521 79,
  rD1 10453 6 6974 67,
  rL1 10459 3 3490 83,
  rE1 10501 31 1356 7,
  rE1 10531 11 7660 13,
  rM1 10627 12 3545 23,
  rE1 10651 11 6779 71,
  rD1 10687 35 7940 137,
  rI1 10711 31 10367 17,
  rA3 10739 7 9206 7 13 59,
  rE1 10771 13 2487 359,
  rO2 10781 19 1136 7 11,
  rB2 10789 38 5112 29 31,
  rE1 10831 27 5216 19,
  rL1 10837 14 6195 43,
  rA3 10847 11 1974 11 17 29,
  rE1 10861 14 2329 181,
  rE1 10891 3 3641 11,
  rB2 10903 6 9087 23 79,
  rA3 10949 3 5 7 17 23,
  rC1 10957 6 1832 83,
  rL1 11047 11 7031 263,
  rB2 11059 11 8044 19 97,
  rE1 11071 7 6328 41,
  rB2 11119 22 4045 17 109,
  rI1 11131 3 7427 53,
  rE1 11161 22 8627 31,
  rL1 11173 14 7983 19,
  rA3 11243 6 5625 7 11 73,
  rL1 11257 60 564 67,
  rC1 11287 6 1883 19,
  rL1 11299 8 1414 269,
  rG1 11311 12 2 29,
  rB2 11317 8 8490 23 41,
  rC1 11353 15 2272 43,
  rL1 11383 6 1899 271,
  rO2 11411 8 1430 7 163,
  rL1 11467 8 1437 13,
  rO2 11471 53 7360 31 37,
  rE1 11491 8 4314 383,
  rB2 11527 6 4 17 113,
  rI1 11551 12 967 11,
  rL1 11593 67 10729 23,
  rO2 11621 15 9298 7 83,
  rL1 11677 6 5844 139,
  rE1 11701 11 6387 13,
  rL1 11719 7 10047 31,
  rH1 11731 11 8533 23,
  rB2 11743 20 9983 19 103,
  rD1 11779 3 4 151,
  rE1 11821 7 1695 197,
  rO2 11831 43 3028 7 13,
  rB2 11833 11 5380 17 29,
  rL1 11887 27 8366 283,
  rE1 11941 11 8686 199,
  rI1 11971 11 5450 19,
  rB2 12007 14 3433 23 29,
  rB2 12037 6 10034 17 59,
  rO2 12041 42 288 7 43,
  rO2 12071 39 8977 17 71,
  rF1 12211 3 4 37,
  rE1 12241 43 11389 17,
  rC1 12277 6 10232 31,
  rE1 12301 24 7178 41,
  rC1 12343 14 2647 17,
  rA3 12377 11 5627 7 13 17,
  rI1 12391 27 6885 59,
  rC1 12409 29 6849 47,
  rE1 12421 11 2260 23,
  rL1 12433 53 1409 37,
  rE1 12451 15 5812 83,
  rA3 12503 15 4169 7 19 47,
  rE1 12511 14 7153 139,
  rL1 12517 14 8048 149,
  rF1 12541 31 2835 19,
  rB2 12547 3 4189 17 41,
  rE1 12601 44 1433 7,
  rO2 12611 7 9009 13 97,
  rO2 12671 38 6337 7 181,
  rB2 12703 12 3178 29 73,
  rE1 12721 52 4894 53,
  rC1 12739 3 4 193,
  rE1 12781 11 8137 71,
  rE1 12841 43 10155 107,
  rL1 12853 6 6429 17,
  rA3 12923 6 3 7 13 71,
  rB2 12973 15 12111 23 47]

def orders6 := certs6.map fstP

lemma good6 : ∀ q ∈ orders6, Good q :=
  checkAll_sound certs6

def certs14 : CertTable := [
  rI1 74551 12 37278 71,
  rE2 74731 3 5 47 53,
  rI1 74761 118 54488 89,
  rE2 74821 11 54417 29 43,
  rL2 75013 15 20005 19 47,
  rI1 75181 31 29104 179,
  rE2 75211 3 25075 23 109,
  rM1 75307 12 25105 163,
  rI1 75391 67 4502 359,
  rF1 75571 3 25203 229,
  rB3 75583 6 50392 13 17 19,
  rC2 75703 6 12619 31 37,
  rH1 75991 12 12667 149,
  rB3 76039 13 64344 19 23 29,
  rI1 76231 7 54454 11,
  rE2 76261 22 62398 31 41,
  rI1 76441 67 43356 13,
  rF1 76561 38 66489 29,
  rI1 76651 11 48779 73,
  rL2 76819 8 9604 31 59,
  rG1 76831 30 58906 197,
  rO3 77141 22 66623 7 19 29,
  rE2 77191 7 33084 31 83,
  rO3 77351 113 30120 7 13 17,
  rC2 77419 3 25810 17 23,
  rE2 77431 7 66375 29 89,
  rI1 77491 8 29071 41,
  rH1 77521 14 5541 19,
  rF1 77551 13 41760 47,
  rG1 77611 3 6 199,
  rM1 78079 29 2 13,
  rI1 78121 34 39065 31,
  rJ1 78541 24 19637 17,
  rE2 78691 8 9840 43 61,
  rG1 78781 30 42018 101,
  rE2 79231 38 58382 19 139,
  rL2 79423 6 13239 31 61,
  rF1 79531 11 7233 241,
  rG1 79561 57 30709 17,
  rI1 79801 78 77756 19,
  rH1 80071 24 20019 157,
  rI1 80221 19 8446 191,
  rG1 80341 11 21915 103,
  rL2 80599 59 47814 19 101,
  rL2 80683 8 10087 17 113,
  rL2 80809 58 30654 13 37,
  rE2 80911 31 36542 29 31,
  rE2 81031 12 33764 37 73,
  rO3 81131 7 69542 7 19 61,
  rF1 81181 24 3 41,
  rB3 81283 3 4 19 23 31,
  rE2 81421 32 55978 23 59,
  rI1 81901 11 4 13,
  rF1 82171 3 27394 83,
  rM1 82237 35 75190 89,
  rI1 82531 13 44442 131,
  rE2 82651 3 27553 19 29,
  rM1 82699 8 10345 179,
  rG1 83071 29 77343 71,
  rL2 83077 15 55387 23 43,
  rE2 83221 11 60526 19 73,
  rC2 83227 8 20812 13 97,
  rH1 83641 119 18276 41,
  rI1 83791 7 11972 19,
  rE2 84181 7 12 23 61,
  rI1 84211 8 31584 401,
  rB3 84319 12 21081 13 23 47,
  rE2 84391 34 49643 29 97,
  rI1 84421 11 46050 67,
  rL2 84589 11 61523 19 53,
  rK1 84631 7 72543 31,
  rF1 84811 27 15708 257,
  rE2 84871 27 6288 23 41,
  rM1 85009 39 50135 23,
  rG1 85021 8 10632 109,
  rG1 85411 3 28473 73,
  rM1 85933 35 4912 31,
  rE2 86011 29 62285 47 61,
  rF1 86131 3 28714 29,
  rL2 86269 24 53921 13 79,
  rI1 86311 7 12338 137,
  rF1 86461 53 17946 131,
  rM1 86857 30 49221 47,
  rO3 87011 7 37292 7 11 113,
  rI1 87151 15 81343 83,
  rH1 87211 14 62299 19,
  rE2 87421 7 24980 31 47,
  rC2 87517 8 21885 13 17,
  rE2 87631 13 33706 23 127,
  rE2 87691 8 76735 37 79,
  rH1 87721 47 46662 43,
  rI1 87991 15 76262 419,
  rI1 88411 3 29473 421,
  rH1 88741 24 66558 29,
  rF1 88771 12 29593 269,
  rB3 88843 3 7 13 17 67,
  rI1 89041 34 10478 53,
  rF1 89431 12 14907 271,
  rE2 89491 3 9 19 157,
  rC2 89563 3 4 23 59]

def orders14 := certs14.map fstP

lemma good14 : ∀ q ∈ orders14, Good q :=
  checkAll_sound certs14

def certs22 : CertTable := [
  rI2 694261 11 378696 19 29,
  rF2 695641 59 11792 17 31,
  rF2 699271 12 174824 13 163,
  rJ1 699931 11 636302 101,
  rK1 701611 11 510265 257,
  rF2 703561 84 469042 13 41,
  rJ1 704551 15 563644 61,
  rI2 705181 41 34401 23 73,
  rF2 705871 22 352938 23 31,
  rK1 707071 7 303036 37,
  rI2 710221 32 421695 19 89,
  rK1 712531 8 267204 29,
  rI2 714841 89 658620 23 37,
  rJ1 718411 12 598679 311,
  rI2 718621 19 75647 29 59,
  rI2 719671 15 623718 23 149,
  rF2 721051 13 110935 19 23,
  rI2 721141 54 133546 17 101,
  rI2 722611 8 541968 31 37,
  rJ1 723031 7 413164 313,
  rK1 723451 3 241153 53,
  rJ1 725341 39 18600 157,
  rK1 726181 47 401719 19,
  rK1 728911 7 416524 89,
  rF2 729301 23 190255 13 17,
  rI2 729331 8 91168 23 151,
  rI2 731851 3 487914 17 41,
  rJ1 732271 29 75754 317,
  rF2 733591 22 433487 13 19,
  rI2 735421 14 210122 17 103,
  rI2 738151 7 210907 19 37,
  rI2 740461 54 150836 41 43,
  rI2 742981 11 472810 29 61,
  rK1 748021 11 544019 137,
  rI2 750121 53 410447 19 47,
  rJ1 755371 12 5 109,
  rK1 758941 30 733644 139,
  rI2 760411 11 483899 17 71,
  rK1 761671 24 602991 31,
  rI2 763141 43 479183 23 79,
  rJ1 764611 8 95580 331,
  rK1 767131 73 420347 281,
  rI2 767551 12 2 17 43,
  rJ1 769231 12 320514 37,
  rK1 772591 7 551855 283,
  rI2 774691 3 4 17 31,
  rK1 778051 8 5 19,
  rJ1 787711 7 675183 31,
  rK1 788971 8 295867 17,
  rJ1 790021 18 219452 19,
  rJ1 794641 103 771498 43,
  rJ1 796951 12 464890 23,
  rK1 797161 89 358277 73,
  rK1 799891 3 4 293,
  rJ1 801571 12 200395 347,
  rF2 802231 12 735385 13 17,
  rK1 808081 47 257901 37,
  rI2 813961 74 230990 17 19,
  rJ1 815431 7 116492 353,
  rK1 816271 7 233222 23,
  rJ1 820051 13 504649 71,
  rI2 821101 42 684253 17 23,
  rJ1 822361 68 495837 89,
  rJ1 824671 12 412338 17,
  rJ1 840841 58 550899 13,
  rJ1 850081 94 777735 23,
  rJ1 852391 7 2 41,
  rJ1 857011 3 285674 53,
  rJ1 859321 39 749155 31,
  rJ2 870871 12 217719 13 29,
  rJ2 903211 3 16 17 23,
  rJ2 930931 27 172398 13 31,
  rJ1 960961 62 480482 13,
  rJ2 1138831 13 438013 17 29,
  rE4 1193011 19 941852 7 13 19 23,
  rJ2 1231231 7 351782 13 41,
  rJ2 1272811 12 530339 19 29,
  rJ2 1360591 7 388742 19 31,
  rJ2 1381381 18 767440 13 23,
  rJ2 1411411 3 21 13 47,
  rJ2 1452991 52 195596 17 37,
  rJ2 1492261 24 683956 17 19,
  rE4 1504231 23 1046424 7 13 19 29,
  rJ2 1623931 18 180439 19 37,
  rJ2 1647031 23 572882 23 31,
  rJ2 1741741 18 1064399 13 29,
  rJ2 1806421 47 115305 17 23,
  rJ2 1831831 12 305311 13 61,
  rJ2 1861861 23 485706 13 31,
  (1939939,3,4,[2,3,7,11,13,17,19]),
  rE4 1967071 13 1815759 7 17 19 29,
  rJ2 2012011 3 4 13 67,
  rJ2 2081311 7 1189328 17 53,
  rE4 2114971 51 1741742 11 13 17 29,
  rE4 2134861 31 1377332 7 13 17 23,
  rE4 2181271 61 2038238 7 13 17 47,
  rE4 2230411 40 2118892 7 13 19 43,
  rJ2 2238391 15 895358 17 19,
  rJ2 2277661 93 269402 17 29,
  rJ2 2282281 139 1412060 13 19]

def orders22 := certs22.map fstP

lemma good22 : ∀ q ∈ orders22, Good q :=
  checkAll_sound certs22


def certs7 : CertTable := [
  rL1 12979 3 8657 103,
  rC1 13003 8 6504 197,
  rL1 13063 6 10897 311,
  rB2 13099 11 7146 37 59,
  rL1 13147 3 4385 313,
  rB2 13159 12 2195 17 43,
  rE1 13171 12 4394 439,
  rC1 13267 13 1022 67,
  rE1 13291 3 4434 443,
  rO2 13331 14 7619 31 43,
  rD1 13339 3 4449 19,
  rE1 13381 30 8477 223,
  rM1 13399 23 4080 29,
  rE1 13411 3 5 149,
  rD1 13417 15 12524 43,
  rO2 13421 14 2877 11 61,
  rE1 13441 77 5588 7,
  rA3 13469 3 6 7 13 37,
  rL2 13567 6 2 17 19,
  rE1 13591 7 3885 151,
  rC1 13597 6 9066 103,
  rB2 13669 7 9767 17 67,
  rE1 13681 23 6546 19,
  rL1 13693 15 1827 163,
  rE1 13711 12 2287 457,
  rC1 13729 47 2 13,
  rO2 13781 8 10343 13 53,
  rD1 13807 6 4612 59,
  rE1 13831 30 2307 461,
  rL1 13903 6 11588 331,
  rE1 13921 14 10942 29,
  rO2 13931 11 6334 7 199,
  rD1 13963 18 8534 179,
  rE1 14011 8 5257 467,
  rL1 14029 14 3009 167,
  rI1 14071 15 5630 67,
  rL1 14197 35 10142 13,
  rE1 14221 23 8039 79,
  rE1 14251 18 8710 19,
  rI1 14281 79 2532 17,
  rM1 14323 19 12063 31,
  rE1 14341 8 1794 239,
  rC1 14389 14 3085 109,
  rO2 14411 14 2060 11 131,
  rG1 14431 29 7964 37,
  rL1 14449 23 5656 43,
  rE1 14461 8 4 241,
  rB2 14479 12 8448 19 127,
  rL1 14533 15 1940 173,
  rE1 14551 12 3641 97,
  rO2 14561 12 7283 7 13,
  rO2 14621 3 9751 17 43,
  rB2 14629 7 10454 23 53,
  rC1 14653 35 13817 37,
  rE1 14731 34 5634 491,
  rO2 14741 3 9 11 67,
  rB2 14767 6 2463 23 107,
  rO2 14771 7 12662 7 211,
  rG1 14821 54 14548 19,
  rL1 14827 8 1855 353,
  rE1 14851 3 4961 11,
  rL1 14869 24 1860 59,
  rB2 14947 3 4985 47 53,
  rO2 14951 83 12070 13 23,
  rC1 14983 6 2 227,
  rE1 15031 12 3759 167,
  rE1 15061 14 2154 251,
  rE1 15091 3 10065 503,
  rE1 15121 23 10523 7,
  rB2 15199 7 6516 17 149,
  rE1 15241 66 9931 127,
  rE1 15271 12 5096 509,
  rB2 15277 7 4366 19 67,
  rL1 15289 34 1351 13,
  rC1 15313 38 9673 29,
  rB2 15319 24 1916 23 37,
  rI1 15331 3 6 73,
  rL1 15373 6 7692 61,
  rE1 15391 24 3850 19,
  rO2 15401 24 3852 7 11,
  rB2 15439 7 4415 31 83,
  rE1 15451 23 10750 103,
  rF1 15511 12 2587 47,
  rI1 15541 18 1729 37,
  rL1 15583 24 8442 53,
  rE1 15601 47 7636 13,
  rB2 15619 8 5860 19 137,
  rC1 15643 12 5216 79,
  rE1 15661 31 11116 29,
  rL1 15667 3 5225 373,
  rD1 15679 12 9148 67,
  rO2 15731 7 6743 11 13,
  rB2 15733 46 15392 19 23,
  rB2 15739 3 5250 43 61,
  rE1 15901 32 6461 53,
  rC1 15907 3 10609 241,
  rD1 15913 11 8684 17,
  rL1 15919 7 2 379,
  rG1 15991 24 3335 41,
  rD1 16069 30 6429 103]

def orders7 := certs7.map fstP

lemma good7 : ∀ q ∈ orders7, Good q :=
  checkAll_sound certs7

def certs15 : CertTable := [
  rE2 89611 3 29873 29 103,
  rI1 89671 7 76865 61,
  rL2 89839 29 30981 23 31,
  rC2 89959 7 77111 29 47,
  rH1 90271 12 15047 59,
  rB3 90403 12 45203 13 19 61,
  rG1 90481 22 16453 29,
  rI1 90511 7 12932 431,
  rE2 90631 7 25900 19 53,
  rL2 90679 15 54409 17 127,
  rI1 90931 12 45469 433,
  rF1 91081 58 45542 23,
  rI1 91141 53 24076 31,
  rL2 91183 7 26054 13 167,
  rH1 91291 3 60865 179,
  rF1 91411 14 52238 277,
  rE2 91591 22 87429 43 71,
  rO3 91631 22 4167 7 11 17,
  rI2 91771 3 30593 19 23,
  rC2 91807 6 2 13 107,
  rM1 91939 3 61299 199,
  rG1 92041 127 24642 59,
  rL2 92107 3 4 17 43,
  rE2 92221 7 26350 29 53,
  rH1 92311 14 72532 181,
  rI1 92401 93 16892 11,
  rG1 92431 22 46218 79,
  rE2 92461 8 34682 23 67,
  rL2 92569 93 55742 19 29,
  rK1 92821 43 41016 17,
  rM1 92863 7 53068 67,
  rI1 93241 191 19528 37,
  rE2 93481 43 2177 19 41,
  rC2 93523 3 4 13 109,
  rL2 93703 24 54662 23 97,
  rM1 93787 8 11725 29,
  rE2 93811 8 23455 53 59,
  rI1 93871 13 28886 149,
  rL2 93913 20 9393 13 43,
  rC2 94117 19 84211 23 31,
  rI1 94291 3 31442 449,
  rH1 94351 43 2196 37,
  rE2 94531 14 60771 23 137,
  rE2 94621 24 55197 19 83,
  rB3 95083 3 31697 13 23 53,
  rI1 95131 8 83242 151,
  rE2 95191 27 77565 19 167,
  rC2 95239 30 57145 13 37,
  rE2 95461 31 33875 37 43,
  rF1 95701 23 87381 29,
  rE2 95791 12 15967 31 103,
  rH1 95881 62 38664 47,
  rE2 95911 29 9923 23 139,
  rI1 95971 13 88590 457,
  rM1 96097 38 78396 13,
  rI1 96181 53 34481 229,
  rL2 96223 6 80187 29 79,
  rG1 96331 11 70060 19,
  rC2 96493 6 32168 17 43,
  rI1 96601 74 83548 23,
  rL2 96643 3 32221 13 59,
  rB3 96799 30 77441 13 17 73,
  rI1 97021 14 6933 11,
  rE2 97171 27 61183 41 79,
  rI1 97231 7 83351 463,
  rI1 97441 52 76830 29,
  rI1 97651 3 14 31,
  rC2 97813 6 4 13 19,
  rI1 97861 23 80843 233,
  rE2 98041 14 7005 19 43,
  rM1 98407 7 42176 71,
  rI1 98491 18 54721 67,
  rL2 98533 19 72605 17 23,
  rM1 98869 24 70034 107,
  rI1 98911 13 53262 157,
  rL2 98953 11 17997 19 31,
  rB3 99139 3 33054 13 31 41,
  rE2 99181 8 61992 19 29,
  rC2 99529 42 23699 13 29,
  rF1 99661 30 19934 151,
  rC2 99859 3 66577 17 89,
  rL2 99877 20 39952 29 41,
  rI1 99961 58 3448 17,
  rF1 99991 12 25000 101,
  rI1 100591 7 57484 479,
  rG1 100621 23 26250 43,
  rE2 100741 57 77766 23 73,
  rF1 100981 24 42078 17,
  rI1 101221 11 64415 241,
  rL2 101347 3 4 19 127,
  rL2 101599 12 25401 41 59,
  rI1 101641 39 96432 11,
  rE2 102031 13 31396 19 179,
  rN1 102103 6 2 17,
  rE2 102121 39 44516 23 37,
  rG1 102181 83 50476 131,
  rB3 102259 11 46485 13 19 23,
  rF1 102301 22 69752 31,
  rL2 102397 6 3 23 53,
  rI1 102481 53 25139 61]

def orders15 := certs15.map fstP

lemma good15 : ∀ q ∈ orders15, Good q :=
  checkAll_sound certs15

def certs23 : CertTable := [
  rE4 2323231 7 1659455 7 13 23 37,
  (2348347,20,1174175,[2,3,7,11,13,17,23]),
  rJ2 2372371 11 862683 13 79,
  rE4 2381191 14 680345 7 17 23 29,
  rE4 2437891 40 426632 7 13 19 47,
  rE4 2459731 32 2305999 7 13 17 53,
  rJ2 2478631 15 1156696 29 37,
  rE4 2574391 24 643600 7 13 23 41,
  rJ2 2582581 87 771807 13 43,
  (2624623,7,1124840,[2,3,7,11,13,19,23]),
  rJ2 2631091 3 877034 17 67,
  rE4 2645371 11 240490 7 13 17 19,
  rE4 2661331 34 1330667 7 19 23 29,
  rJ2 2672671 24 668169 13 89,
  rJ2 2677291 11 1460346 19 61,
  rE4 2691781 59 1094963 7 13 17 29,
  rE4 2699971 3 899993 7 13 23 43,
  rE4 2738191 24 2624102 7 13 17 59,
  rJ2 2762761 194 1751649 13 23,
  rE4 2771341 29 191128 11 13 17 19,
  rE4 2831011 27 2726160 7 13 17 61,
  rJ2 2866711 55 2606102 17 73,
  rE4 2897311 24 2776591 13 17 19 23,
  rE4 2916691 3 972242 7 17 19 43,
  rJ2 2940631 12 2 19 67,
  rJ2 2984521 104 1434867 17 19,
  rE4 2990131 11 271834 11 13 17 41,
  rE4 3038071 15 202541 7 17 23 37,
  rE4 3091111 23 1343963 11 17 19 29,
  rJ2 3102331 8 2714542 17 79,
  rE4 3109471 7 1776844 7 13 17 67,
  rE4 3131311 7 1341996 7 13 31 37,
  rJ2 3134671 13 1687902 23 59,
  rE4 3164071 12 263675 7 13 19 61,
  rE4 3209431 15 213967 7 17 29 31,
  rE4 3245971 40 1622987 7 13 29 41,
  rE4 3295111 60 1482801 7 13 17 71,
  rE4 3304291 3 1101440 11 17 19 31,
  rE4 3327871 15 5 7 13 23 53,
  rJ2 3333331 3 1111114 13 37,
  rE4 3354781 7 479259 11 13 17 23,
  rJ2 3365671 15 2916918 31 47,
  rE4 3366511 13 776889 7 17 23 41,
  rJ2 3377221 30 1801187 17 43,
  rE4 3387931 8 2117462 7 13 17 73,
  rE4 3404311 39 2705992 7 13 29 43,
  rJ2 3453451 18 191860 13 23,
  rJ2 3483481 103 2130675 13 29,
  rE4 3530731 35 1008782 7 17 23 43,
  rJ2 3550471 12 3254603 29 53,
  rJ2 3559711 12 2076500 23 67,
  rJ2 3598981 70 3496154 19 41,
  rJ2 3663661 42 959532 13 61,
  rJ2 3675211 3 1225074 37 43,
  rJ2 3693691 3 1231233 13 41,
  rJ2 3723721 47 237688 13 31,
  rJ2 3730651 35 2771342 17 19,
  rE4 3805621 32 1189259 7 13 17 41,
  rJ2 3813811 11 346713 13 127,
  rJ2 3818431 12 3182029 19 29,
  rJ2 3873871 23 3537014 13 43,
  rJ2 3993991 7 2282284 13 19,
  rJ2 4024021 24 3688689 13 67,
  rJ2 4037881 59 1642533 19 23,
  rJ2 4084081 83 1771410 13 17,
  rJ3 13123111 7 7498924 13 19 23,
  rJ3 14804791 31 9073906 13 17 29,
  rJ3 16546531 11 7521156 13 19 29,
  rJ3 17160991 23 3730654 17 19 23,
  rJ3 18888871 30 1888889 13 17 37]

def orders23 := certs23.map fstP

lemma good23 : ∀ q ∈ orders23, Good q :=
  checkAll_sound certs23

end SunBatchPrime

namespace SunBatchPrime

/-- The prime orders of the reduced exceptional set (13 excluded). -/
def primeOrders : List ℕ :=
  orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5 ++ orders6 ++ orders7 ++ orders8 ++ orders9 ++ orders10 ++ orders11 ++ orders12 ++ orders13 ++ orders14 ++ orders15 ++ orders16 ++ orders17 ++ orders18 ++ orders19 ++ orders20 ++ orders21 ++ orders22 ++ orders23

private theorem appendGood {p : ℕ → Prop} {s t : List ℕ}
    (a : ∀ q ∈ s, p q) (b : ∀ q ∈ t, p q) : ∀ q ∈ s ++ t, p q :=
  List.forall_mem_append.2 ⟨a,b⟩

set_option maxHeartbeats 4000000 in
lemma primeOrders_good : ∀ q ∈ primeOrders, Good q :=
  appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood good0 good1) good2) good3) good4) good5) good6) good7) good8) good9) good10) good11) good12) good13) good14) good15) good16) good17) good18) good19) good20) good21) good22) good23

end SunBatchPrime

/-! Reflection lemmas copied verbatim from SunOddReflection.lean and SunEvenReflection.lean. -/

namespace SunOddReflection

/-- Alternately traverse the subgroup generated by r and its coset A times that subgroup. -/
def vertex {G : Type*} [CommGroup G] (A r : G) {d : ℕ} (i : Fin (2*d)) : G :=
  if i.val % 2 = 0 then r ^ (i.val / 2) else A / r ^ (i.val / 2)

lemma cycle {F : Type*} [Field F] [Fintype Fˣ] {d : ℕ} (hd : 0 < d)
    (hc : fCd Fˣ = 2*d) (A r : Fˣ) (hr : IsPrimitiveRoot r d)
    (hcoset : ∀ k : ℕ, A ≠ r^k)
    (hA : IsPrimitiveRoot ((A : F) - 1) (2*d))
    (hB : IsPrimitiveRoot (((A*r : Fˣ) : F) - 1) (2*d)) :
    ∃ a : Fin (2*d) ≃ Fˣ, ∀ i : Fin (2*d),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val + 1) % (2*d), nMT _ (by omega)⟩ : F) - 1) (2*d) := by
  have sep (i j : ℕ) : r^i ≠ A/r^j := by
    intro h
    exact hcoset (i+j) (by rw [pow_add]; rw [h]; simp)
  have inj : InjF (vertex A r (d := d)) := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    unfold vertex at h
    split at h <;> split at h
    · have := hr.pow_inj (by omega) (by omega) h
      exact extF (by omega)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · have he : r ^ (i.val / 2) = r ^ (j.val / 2) := by simpa using h
      have := hr.pow_inj (by omega) (by omega) he
      exact extF (by omega)
  let a := ofB (vertex A r (d := d))
    ((fBI _).mpr ⟨inj, by simp [hc]⟩)
  refine ⟨a, ?_⟩
  intro i
  let j : Fin (2*d) := ⟨(i.val+1)%(2*d), nMT _ (by omega)⟩
  change IsPrimitiveRoot (((vertex A r i : Fˣ) : F) * ((vertex A r j : Fˣ) : F) - 1) _
  rw [← Units.val_mul]
  have hi := i.isLt
  by_cases hlast : i.val+1 = 2*d
  · have hj : j.val = 0 := by simp [j, hlast]
    have ho : i.val % 2 ≠ 0 := by omega
    have he : i.val/2+1 = d := by omega
    have hpow : r^(i.val/2)*r=1 := by rw [← pow_succ, he]; exact hr.pow_eq_one
    have hprod : vertex A r i * vertex A r j = A*r := by
      simp [vertex, ho, hj]
      grind [div_eq_mul_inv, mul_eq_one_iff_inv_eq]
    rwa [hprod]
  · have hji : j.val=i.val+1 := nML (by omega)
    by_cases he : i.val%2=0
    · have ho : j.val%2≠0 := by omega
      have hdiv : j.val/2=i.val/2 := by omega
      have hp : vertex A r i * vertex A r j = A := by simp [vertex,he,ho,hdiv]
      rwa [hp]
    · have ho : j.val%2=0 := by omega
      have hdiv : j.val/2=i.val/2+1 := by omega
      have hp : vertex A r i * vertex A r j = A*r := by
        simp [vertex,he,ho,hdiv,pow_succ,← mul_assoc]
      rwa [hp]

end SunOddReflection

namespace SunOddLength
/-- The path 0,1,-1,2,-2,...,h,-h in a cyclic group of order 2h+1. -/
def slot (h : ℕ) (i : Fin (2*h+1)) : Fin (2*h+1) :=
  if h0 : i.val=0 then 0
  else if h1 : i.val%2=1 then ⟨(i.val+1)/2,by omega⟩
  else ⟨2*h+1-i.val/2,by omega⟩

lemma slot_inj (h : ℕ) : InjF (slot h) := by
  intro i j he
  have he' := congrArg Fin.val he
  apply extF
  dsimp [slot] at he'
  split at he' <;> split at he' <;> simp_all <;>
    (repeat' split at he') <;> simp_all <;> omega

lemma neighbor (h : ℕ) (i : Fin (2*h+1)) (hi : i.val+1<2*h+1) :
    ((slot h i).val + (slot h ⟨i.val+1, hi⟩).val) % (2*h+1) = if i.val%2=0 then 1 else 0 := by
  dsimp [slot]
  split_ifs <;> simp_all <;> first | (subst i; simp_all) | omega | (rw [Nat.mod_eq_sub_mod (by omega)]; rw [nML (by omega)]; omega)

lemma endpoints (h : ℕ) : (slot h 0).val=0 ∧
    (2*(slot h ⟨2*h,by omega⟩).val) % (2*h+1) = 1 % (2*h+1) := by
  constructor
  · simp [slot]
  · by_cases hh : h=0
    · subst h; decide
    · simp [slot, hh]
      rw [show 2*(2*h+1-h) = 1+(2*h+1) by omega, Nat.add_mod_right]
end SunOddLength

namespace SunEvenReflection
open SunOddLength

lemma cycle {F : Type*} [Field F] [CharP F 2] [Fintype Fˣ]
    {h : ℕ} (hh : 0 < h) (hc : fCd Fˣ = 2*h+1)
    (A B : Fˣ) (hr : IsPrimitiveRoot (B/A) (2*h+1))
    (hA : IsPrimitiveRoot ((A : F)-1) (2*h+1))
    (hB : IsPrimitiveRoot ((B : F)-1) (2*h+1))
    (hAB : IsPrimitiveRoot (((A*B : Fˣ) : F)-1) (2*h+1)) :
    ∃ a : Fin (2*h+1) ≃ Fˣ, ∀ i : Fin (2*h+1),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val+1)%(2*h+1),nMT _ (by omega)⟩ : F)-1) (2*h+1) := by
  let r := B/A
  let s := A^(h+1)
  have hs : s*s=A := by
    dsimp [s]
    rw [← pow_add, show h+1+(h+1)= (2*h+1)+1 by omega, pow_succ, ← hc,
      pow_card_eq_one, one_mul]
  have hmod (z : ℕ) : r^(z%(2*h+1)) = r^z := by
    rw [hr.eq_orderOf]; exact pow_mod_orderOf r z
  let v (i : Fin (2*h+1)) := s*r^(slot h i).val
  have inj : InjF v := by
    intro i j eq
    have hpow : r^(slot h i).val = r^(slot h j).val := mul_left_cancel eq
    exact slot_inj h (extF (hr.pow_inj (slot h i).isLt (slot h j).isLt hpow))
  let a := ofB v ((fBI _).mpr ⟨inj,by simp [hc]⟩)
  refine ⟨a,?_⟩
  intro i
  let j : Fin (2*h+1) := ⟨(i.val+1)%(2*h+1),nMT _ (by omega)⟩
  change IsPrimitiveRoot (((v i : Fˣ) : F)*((v j : Fˣ) : F)-1) _
  rw [← Units.val_mul]
  have hp : v i * v j = A*r^((slot h i).val+(slot h j).val) := by
    dsimp [v]; rw [pow_add,← hs]; ac_rfl
  by_cases hi : i.val+1 < 2*h+1
  · have hj : j=⟨i.val+1,hi⟩ := extF (nML hi)
    rw [hp, ← hmod, hj, neighbor h i hi]
    split
    · simpa [r] using hB
    · simpa using hA
  · have hi' : i=⟨2*h,by omega⟩ := extF (show i.val=2*h by omega)
    have hj : j=0 := by apply extF; simp [j,show i.val+1=2*h+1 by omega]
    let c := v i*v j
    have hc2 : c^2 = A*B := by
      dsimp [c]; rw [hp,hj, (endpoints h).1, add_zero, mul_pow, ← pow_mul, mul_comm _ 2,
        ← hmod,hi',(endpoints h).2,nML (by omega),pow_one]
      dsimp [r]; simp [sq,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    apply IsPrimitiveRoot.of_map_of_injective (f := frobenius F 2) _ (frobenius_inj F 2)
    change IsPrimitiveRoot (frobenius F 2 ((c : F)-1)) _
    rwa [map_sub, map_one, frobenius_def, ← Units.val_pow_eq_pow_val, hc2]
end SunEvenReflection

/-!
Kernel-checkable replay for prime-power field orders `q = p^k`, `k ≥ 1`.

Elements of `F_p[x]/(x^k - c(x))` are coefficient lists over `ℕ` (low degree first); `c` is the
list with `x^k = Σ c_i x^i`. All arithmetic is structural recursion on lists with GMP-accelerated
`ℕ` operations, so `decide +kernel` evaluates it. Nothing about `c` is assumed: the quotient ring
`AdjoinRoot (X^k - c)` has `p^k` elements and the certificate exhibits an element of order
`p^k - 1` in it, which forces it to be a field. Uniqueness of finite fields then transports the
cyclic ordering to every field of that cardinality.
-/

namespace SunBatchExtension

open Polynomial

universe u

/-! ### Coefficient-list arithmetic -/

def addL (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => ((x + y) % p) :: addL p a b

def smulL (p x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: b => (x * y % p) :: smulL p x b

def mulL (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: a, b => addL p (smulL p x b) (0 :: mulL p a b)

/-- One reduction step: replace `l = lo + x^k * hi` by `lo + c * hi`. -/
def red1 (p k : ℕ) (c l : List ℕ) : List ℕ := addL p (l.take k) (mulL p c (l.drop k))

/-- Identity on lists; forces the kernel to evaluate every entry to a literal. -/
def strict : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 0 :: strict t
  | (m+1) :: t => (m+1) :: strict t

lemma strict_eq (l : List ℕ) : strict l = l := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [strict, ih]

/-- Multiplication modulo `x^k - c`. -/
def mulR (p k : ℕ) (c a b : List ℕ) : List ℕ := strict ((red1 p k c)^[k-1] (mulL p a b))

/-- Binary exponentiation; the first numeric argument is fuel. -/
def powL (p k : ℕ) (c x : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | f+1, e =>
    if e = 0 then [1]
    else if e % 2 = 1 then
      mulR p k c (mulR p k c (powL p k c x f (e/2)) (powL p k c x f (e/2))) x
    else mulR p k c (powL p k c x f (e/2)) (powL p k c x f (e/2))

def subOne (p : ℕ) (l : List ℕ) : List ℕ := addL p l [p-1]

def oneL (k : ℕ) : List ℕ := 1 :: List.replicate (k-1) 0

def zeroL (k : ℕ) : List ℕ := List.replicate k 0

/-- Canonical form: exactly `k` coefficients, each below `p`. -/
def normB (p k : ℕ) (l : List ℕ) : Bool := (l.length == k) && l.all (fun x => decide (x < p))

def notOneB (p k : ℕ) (l : List ℕ) : Bool := normB p k l && (l != oneL k)

/-- `x` has multiplicative order `n`, tested on the primes in `ps`. -/
def orderB (p k : ℕ) (c x : List ℕ) (n : ℕ) (ps : List ℕ) : Bool :=
  (powL p k c x 64 n == oneL k) &&
    ps.all (fun q => decide (n % q ≠ 0) || notOneB p k (powL p k c x 64 (n/q)))

/-! ### Evaluation in a commutative ring of characteristic `p` -/

def ev {S : Type*} [CommRing S] (α : S) : List ℕ → S
  | [] => 0
  | x :: l => (x : S) + α * ev α l

lemma cast_mod {S : Type*} [CommRing S] {p : ℕ} (hp : (p : S) = 0) (n : ℕ) :
    ((n % p : ℕ) : S) = n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  push_cast
  rw [hp]; simp

lemma ev_addL {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (a b : List ℕ) :
    ev α (addL p a b) = ev α a + ev α b := by
  induction a generalizing b with
  | nil => simp [addL, ev]
  | cons x a ih =>
    cases b with
    | nil => simp [addL, ev]
    | cons y b =>
      simp only [addL, ev, ih, cast_mod hp]
      push_cast; ring

lemma ev_smulL {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (x : ℕ)
    (b : List ℕ) : ev α (smulL p x b) = x * ev α b := by
  induction b with
  | nil => simp [smulL, ev]
  | cons y b ih =>
    simp only [smulL, ev, ih, cast_mod hp]
    push_cast; ring

lemma ev_mulL {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (a b : List ℕ) :
    ev α (mulL p a b) = ev α a * ev α b := by
  induction a with
  | nil => simp [mulL, ev]
  | cons x a ih =>
    simp only [mulL, ev_addL α hp, ev_smulL α hp, ev, ih]
    push_cast; ring

lemma ev_take_drop {S : Type*} [CommRing S] (α : S) (k : ℕ) (l : List ℕ) :
    ev α (l.take k) + α^k * ev α (l.drop k) = ev α l := by
  induction k generalizing l with
  | zero => simp [ev]
  | succ k ih =>
    cases l with
    | nil => simp [ev]
    | cons x l =>
      simp only [List.take_succ_cons, List.drop_succ_cons, ev]
      rw [← ih l]; ring

lemma ev_red1 {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (l : List ℕ) : ev α (red1 p k c l) = ev α l := by
  rw [red1, ev_addL α hp, ev_mulL α hp, hc, ev_take_drop]

lemma ev_iter {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (m : ℕ) (l : List ℕ) : ev α ((red1 p k c)^[m] l) = ev α l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, ev_red1 α hp hc]

lemma ev_mulR {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (a b : List ℕ) : ev α (mulR p k c a b) = ev α a * ev α b := by
  rw [mulR, strict_eq, ev_iter α hp hc, ev_mulL α hp]

lemma ev_powL {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (x : List ℕ) :
    ∀ f e, e < 2^f → ev α (powL p k c x f e) = ev α x ^ e := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [powL, ev]
  | succ f ih =>
    intro e he
    rw [powL]
    by_cases h0 : e = 0
    · simp [h0, ev]
    · have hlt : e/2 < 2^f := by rw [pow_succ] at he; omega
      rw [if_neg h0]
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1, ev_mulR α hp hc, ev_mulR α hp hc, ih _ hlt, ← pow_add, ← pow_succ]
        congr 1; omega
      · rw [if_neg h1, ev_mulR α hp hc, ih _ hlt, ← pow_add]
        congr 1; omega

lemma ev_subOne {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (hp0 : 0 < p)
    (l : List ℕ) : ev α (subOne p l) = ev α l - 1 := by
  have h1 : ((p - 1 : ℕ) : S) = -1 := by rw [castS hp0, hp]; simp
  rw [subOne, ev_addL α hp]
  simp only [ev, h1]; ring

lemma ev_replicate {S : Type*} [CommRing S] (α : S) (m : ℕ) :
    ev α (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ev, ih]

lemma ev_oneL {S : Type*} [CommRing S] (α : S) (k : ℕ) : ev α (oneL k) = 1 := by
  simp [oneL, ev, ev_replicate]

lemma normB_oneL {p k : ℕ} (hp : 1 < p) (hk : 0 < k) : normB p k (oneL k) = true := by
  simp only [normB, oneL, bAT, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.length_cons, List.length_replicate, List.mem_cons, List.mem_replicate]
  refine ⟨by omega, ?_⟩
  rintro x (rfl | ⟨-, rfl⟩) <;> omega

lemma normB_zeroL {p k : ℕ} (hp : 0 < p) : normB p k (zeroL k) = true := by
  simp only [normB, zeroL, bAT, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.length_replicate, List.mem_replicate, true_and]
  rintro x ⟨-, rfl⟩
  exact hp

lemma orderB_sound {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ}
    (hp : (p : S) = 0) (hc : ev α c = α^k)
    (hone : ∀ l, normB p k l = true → ev α l = 1 → l = oneL k)
    {x : List ℕ} {n : ℕ} {ps : List ℕ} (hn : 0 < n) (hn' : n < 2^64)
    (hps : ∀ q, q.Prime → q ∣ n → q ∈ ps) (h : orderB p k c x n ps = true) :
    IsPrimitiveRoot (ev α x) n := by
  simp only [orderB, notOneB, bAT, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  refine IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime hn ?_ ?_)
  · rw [← ev_powL α hp hc x 64 n hn', h.1, ev_oneL]
  · intro q hq hqn hx
    rcases h.2 q (hps q hq hqn) with h1 | ⟨h1, h2⟩
    · exact h1 (nMZ hqn)
    · refine h2 (hone _ h1 ?_)
      rw [ev_powL α hp hc x 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn')]
      exact hx

/-! ### Trial-division primality -/

/-- Trial division from `k` upwards; arguments are fuel and `k`. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, k => if p < k*k then true else if p % k = 0 then false else noDiv p f (k+1)

lemma noDiv_sound (p : ℕ) :
    ∀ f k, noDiv p f k = true → ∀ m, k ≤ m → m*m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro k h; simp [noDiv] at h
  | succ f ih =>
    intro k h m hkm hmp hdvd
    unfold noDiv at h
    by_cases h1 : p < k*k
    · have := Nat.mul_le_mul hkm hkm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % k = 0
      · simp [h2] at h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
        · exact h2 (nMZ hdvd)
        · exact ih _ h m hlt hmp hdvd

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p p 2

lemma primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, bAT, decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hs =>
    noDiv_sound p p 2 h.2 m hm (Nat.le_sqrt.mp hs)⟩

lemma mem_of_prime_dvd {ps : List ℕ} {n q : ℕ} (hps : ∀ x ∈ ps, x.Prime)
    (hn : ps.prod ^ 64 % n = 0) (hq : q.Prime) (hqn : q ∣ n) : q ∈ ps := by
  have h1 : q ∣ ps.prod := hq.dvd_of_dvd_pow (hqn.trans (Nat.dvd_of_mod_eq_zero hn))
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h1
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hps a ha)).mp hqa]

/-! ### The quotient ring is a field -/

lemma isField_of_primitive {R : Type*} [CommRing R] [Finite R] {x : R} {n : ℕ}
    (hcard : nCd R = n + 1) (hn : 0 < n) (hx : IsPrimitiveRoot x n) : IsField R := by
  classical
  haveI : Fintype R := fF R
  haveI : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hunit : ∀ i, i < n → x^i * x^(n-i) = 1 := fun i hi => by
    rw [← pow_add, Nat.add_sub_cancel' hi.le, hx.pow_eq_one]
  let T : Finset R := (Finset.range n).image (fun i => x^i)
  have hT : T.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hx.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have hsub : T ⊆ Finset.univ.erase 0 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_erase.mpr ⟨fun h0 => ?_, inU _⟩
    have := hunit i (Finset.mem_range.mp hi)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hEq : T = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_erase_of_mem (inU _), Finset.card_univ,
      ← nCf, hcard, hT]
    simp)
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  have : a ∈ T := by rw [hEq]; exact Finset.mem_erase.mpr ⟨ha, inU _⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp this
  exact ⟨_, hunit i (Finset.mem_range.mp hi)⟩

lemma coeff_ev (p : ℕ) (l : List ℕ) (i : ℕ) :
    (ev (X : (ZMod p)[X]) l).coeff i = ((l.getD i 0 : ℕ) : ZMod p) := by
  induction l generalizing i with
  | nil => simp [ev]
  | cons x l ih =>
    cases i with
    | zero => simp [ev, coeff_natCast_ite]
    | succ i => simp [ev, coeff_natCast_ite, ih]

lemma degree_ev_lt (p : ℕ) {k : ℕ} (l : List ℕ) (hl : l.length ≤ k) :
    (ev (X : (ZMod p)[X]) l).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_ev, List.getD_eq_default _ _ (hl.trans hm), Nat.cast_zero]

lemma ev_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) (l : List ℕ) :
    φ (ev a l) = ev (φ a) l := by
  induction l with
  | nil => simp [ev]
  | cons x l ih => simp [ev, ih]

/-- A field of `p^k` elements with a root `α` of `x^k - c` over which coefficient lists in
canonical form are faithful. -/
structure Model (p k : ℕ) (c : List ℕ) (K : Type) [Field K] (α : K) : Prop where
  finite : Finite K
  hp : (p : K) = 0
  hc : ev α c = α^k
  card : nCd K = p^k
  inj : ∀ l l', normB p k l = true → normB p k l' = true → ev α l = ev α l' → l = l'

lemma Model.one {p k : ℕ} {c : List ℕ} {K : Type} [Field K] {α : K} (M : Model p k c K α)
    (hp : 1 < p) (hk : 0 < k) : ∀ l, normB p k l = true → ev α l = 1 → l = oneL k :=
  fun l hl h1 => M.inj l (oneL k) hl (normB_oneL hp hk) (by rw [h1, ev_oneL])

lemma exists_model {p k : ℕ} {c : List ℕ} (hp : p.Prime) (hk : 0 < k) (hck : c.length = k)
    (x ps : List ℕ) {n : ℕ} (hn : p^k = n + 1) (hn0 : 0 < n) (hn' : n < 2^64)
    (hps : ∀ q, q.Prime → q ∣ n → q ∈ ps) (h : orderB p k c x n ps = true) :
    ∃ (K : Type) (_ : Field K) (α : K), Model p k c K α := by
  haveI : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := X^k - ev (X : (ZMod p)[X]) c
  have hdeg : (ev (X : (ZMod p)[X]) c).degree < k := degree_ev_lt p c hck.le
  have hmonic : f.Monic := monic_X_pow_sub hdeg
  have hfdeg : f.degree = k := by
    change (X^k - ev (X : (ZMod p)[X]) c).degree = (k : WithBot ℕ)
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hpS : ((p : ℕ) : AdjoinRoot f) = 0 := by
    rw [← map_natCast (AdjoinRoot.of f), ZMod.natCast_self, map_zero]
  have hmk : ∀ l, ev α l = AdjoinRoot.mk f (ev X l) := fun l => by
    rw [ev_map, AdjoinRoot.mk_X]
  have hcS : ev α c = α^k := by
    have h0 : AdjoinRoot.mk f (X^k - ev (X : (ZMod p)[X]) c) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, ← hmk, sub_eq_zero] at h0
    exact h0.symm
  have hinj : ∀ l l', normB p k l = true → normB p k l' = true → ev α l = ev α l' → l = l' := by
    intro l l' hl hl' h
    simp only [normB, bAT, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
      at hl hl'
    rw [hmk, hmk, AdjoinRoot.mk_eq_mk] at h
    have hlt : (ev X l - ev X l' : (ZMod p)[X]).degree < f.degree := by
      rw [hfdeg]
      exact (degree_sub_le _ _).trans_lt
        (max_lt (degree_ev_lt p l hl.1.le) (degree_ev_lt p l' hl'.1.le))
    have hz := eq_zero_of_dvd_of_degree_lt h hlt
    apply List.ext_getElem (hl.1.trans hl'.1.symm)
    intro i h1 h2
    have hco := congrArg (fun g => Polynomial.coeff g i) hz
    simp only [coeff_sub, coeff_ev, coeff_zero, sub_eq_zero] at hco
    rw [getE _ _ h1, getE _ _ h2, ZMod.natCast_eq_natCast_iff',
      nML (hl.2 _ (List.getElem_mem h1)),
      nML (hl'.2 _ (List.getElem_mem h2))] at hco
    exact hco
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = k := natDegree_eq_of_degree_eq_some hfdeg
  let e := pb.basis.equivFun
  haveI : Finite (AdjoinRoot f) := Finite.of_equiv _ e.toEquiv.symm
  have hcard : nCd (AdjoinRoot f) = p^k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hdim]
  have hone : ∀ l, normB p k l = true → ev α l = 1 → l = oneL k :=
    fun l hl h1 => hinj l (oneL k) hl (normB_oneL hp.one_lt hk) (by rw [h1, ev_oneL])
  have hprim := orderB_sound α hpS hcS hone hn0 hn' hps h
  have hF : IsField (AdjoinRoot f) := isField_of_primitive (by rw [hcard, hn]) hn0 hprim
  letI : Field (AdjoinRoot f) := hF.toField
  exact ⟨AdjoinRoot f, inferInstance, α, ⟨inferInstance, hpS, hcS, hcard, hinj⟩⟩

/-! ### Conclusions -/

/-- The units of `F` have a cyclic ordering of length `n` in which every product of neighbours,
minus one, is a primitive `n`-th root of unity. -/
def Good (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∃ h : 0 < n, ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n,
    IsPrimitiveRoot ((a i : F) * (a ⟨(i.val + 1) % n, nMT _ h⟩ : F) - 1) n

lemma Good.transport {K F : Type*} [Field K] [Field F] (e : K ≃+* F) {n : ℕ}
    (h : Good K n) : Good F n := by
  obtain ⟨hn, a, ha⟩ := h
  refine ⟨hn, a.trans (Units.mapEquiv e.toMulEquiv).toEquiv, fun i => ?_⟩
  have := (ha i).map_of_injective e.injective
  simpa using this

/-- Every field with `q` elements is `Good` with cycle length `q-1`. -/
def GoodOrder (q : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F], fCd F = q → Good F (q-1)

lemma goodOrder_of_model {q : ℕ} {K : Type} [Field K] [Finite K] (hcard : nCd K = q)
    (h : Good K (q-1)) : GoodOrder.{u} q := by
  intro F _ _ hF
  haveI := fF K
  exact h.transport (FiniteField.ringEquivOfCardEq
    (by rw [← nCf, hcard, hF]))

/-- Shared side conditions: `p` prime, modulus of degree `k`, `ps` contains every prime
dividing `p^k - 1`. -/
def baseB (p k : ℕ) (c ps : List ℕ) : Bool :=
  primeB p && decide (0 < k) && (c.length == k) && decide (p^k < 2^64) && decide (3 < p^k) &&
    ps.all primeB && decide (ps.prod ^ 64 % (p^k-1) = 0)

lemma baseB_sound {p k : ℕ} {c ps : List ℕ} (h : baseB p k c ps = true) :
    p.Prime ∧ 0 < k ∧ c.length = k ∧ p^k < 2^64 ∧ 3 < p^k ∧
      ∀ q, q.Prime → q ∣ p^k-1 → q ∈ ps := by
  simp only [baseB, bAT, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hk⟩, hck⟩, h64⟩, h3⟩, hprime⟩, hprod⟩ := h
  exact ⟨primeB_sound hp, hk, hck, h64, h3, fun q hq hqn =>
    mem_of_prime_dvd (fun x hx => primeB_sound (hprime x hx)) hprod hq hqn⟩

lemma not_primitive_neg_one {K : Type*} [Field K] {n : ℕ} (hn : 2 < n) :
    ¬ IsPrimitiveRoot (-1 : K) n := fun h => by
  have := nLD (by norm_num) (h.dvd_of_pow_eq_one 2 (by simp))
  omega

/-! ### Odd characteristic: reflection certificate -/

/-- `a` is a non-square, `r = b/a` generates the squares, and `a-1`, `b-1` are primitive. -/
def checkOdd (p k : ℕ) (c a r b ps : List ℕ) : Bool :=
  baseB p k c ps && decide ((p^k-1) % 2 = 0) &&
    (mulR p k c a r == b) &&
    notOneB p k (powL p k c a 64 ((p^k-1)/2)) &&
    orderB p k c r ((p^k-1)/2) ps &&
    orderB p k c (subOne p a) (p^k-1) ps &&
    orderB p k c (subOne p b) (p^k-1) ps

lemma checkOdd_sound {p k : ℕ} {c a r b ps : List ℕ} (h : checkOdd p k c a r b ps = true) :
    GoodOrder.{u} (p^k) := by
  simp only [checkOdd, bAT, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hbase, heven⟩, hab⟩, hAd⟩, hr⟩, hA⟩, hB⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨d, hd⟩ : ∃ d, p^k - 1 = 2*d := ⟨(p^k-1)/2, by omega⟩
  have hdiv : (p^k-1)/2 = d := by omega
  rw [hdiv] at hAd hr
  have hpsd : ∀ q, q.Prime → q ∣ d → q ∈ ps := fun q hq hqd =>
    hps q hq (hd ▸ Dvd.dvd.mul_left hqd 2)
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck (subOne p a) ps (n := p^k-1)
    (by omega) (by omega) (by omega) hps hA
  haveI := M.finite
  have hone := M.one hp.one_lt hk
  have pA := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hA
  have pB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hB
  have pr := orderB_sound α M.hp M.hc hone (n := d) (by omega) (by omega) hpsd hr
  rw [ev_subOne α M.hp hp.pos] at pA pB
  have hmul : ev α a * ev α r = ev α b := by rw [← ev_mulR α M.hp M.hc, hab]
  simp only [notOneB, bAT, bne_iff_ne] at hAd
  have hAd' : ev α a ^ d ≠ 1 := fun hx =>
    hAd.2 (hone _ hAd.1 (by rw [ev_powL α M.hp M.hc a 64 d (by omega)]; exact hx))
  have hA0 : ev α a ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at pA
    exact not_primitive_neg_one (by omega) pA
  have hr0 : ev α r ≠ 0 := by
    intro h0
    have := pr.pow_eq_one
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  refine goodOrder_of_model M.card ?_
  let A' : Kˣ := uM _ hA0
  let r' : Kˣ := uM _ hr0
  haveI : Fintype Kˣ := fF _
  have key : ∀ m, m = 2*d → Good K m := by
    rintro m rfl
    refine ⟨by omega, ?_⟩
    refine SunOddReflection.cycle (by omega) ?_ A' r' ?_ ?_ ?_ ?_
    · rw [← nCf, Nat.card_units, M.card]; omega
    · exact IsPrimitiveRoot.coe_units_iff.mp pr
    · intro j he
      apply hAd'
      have : ev α a = ev α r ^ j := by
        simpa [A', r'] using congrArg (fun u : Kˣ => (u : K)) he
      rw [this, ← pow_mul, Nat.mul_comm, pow_mul, pr.pow_eq_one, one_pow]
    · rw [← hd]; exact pA
    · rw [← hd]; simpa [A', r', hmul] using pB
  exact key _ hd

/-! ### Characteristic two: reflection certificate -/

/-- `r = b/a`, and `r`, `a-1`, `b-1`, `ab-1` are all primitive. -/
def checkEven (k : ℕ) (c a r b ps : List ℕ) : Bool :=
  baseB 2 k c ps &&
    (mulR 2 k c a r == b) &&
    orderB 2 k c r (2^k-1) ps &&
    orderB 2 k c (subOne 2 a) (2^k-1) ps &&
    orderB 2 k c (subOne 2 b) (2^k-1) ps &&
    orderB 2 k c (subOne 2 (mulR 2 k c a b)) (2^k-1) ps

lemma checkEven_sound {k : ℕ} {c a r b ps : List ℕ} (h : checkEven k c a r b ps = true) :
    GoodOrder.{u} (2^k) := by
  simp only [checkEven, bAT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hbase, hab⟩, hr⟩, hA⟩, hB⟩, hAB⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨m, hm⟩ : ∃ m, 2^k - 1 = 2*m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have : 0 < 2^j := by positivity
    exact ⟨2^j - 1, by rw [pow_succ]; omega⟩
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck (subOne 2 a) ps (n := 2^k-1)
    (by omega) (by omega) (by omega) hps hA
  haveI := M.finite
  have hone := M.one hp.one_lt hk
  have pA := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hA
  have pB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hB
  have pr := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hr
  have pAB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hAB
  rw [ev_subOne α M.hp hp.pos] at pA pB pAB
  rw [ev_mulR α M.hp M.hc] at pAB
  have hmul : ev α a * ev α r = ev α b := by rw [← ev_mulR α M.hp M.hc, hab]
  have hA0 : ev α a ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at pA
    exact not_primitive_neg_one (by omega) pA
  have hr0 : ev α r ≠ 0 := by
    intro h0
    have := pr.pow_eq_one
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  refine goodOrder_of_model M.card ?_
  let A' : Kˣ := uM _ hA0
  let r' : Kˣ := uM _ hr0
  haveI : Fintype Kˣ := fF _
  haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr M.hp
  have key : ∀ n, n = 2*m + 1 → Good K n := by
    rintro n rfl
    refine ⟨by omega, ?_⟩
    refine SunEvenReflection.cycle (by omega) ?_ A' (A' * r') ?_ ?_ ?_ ?_
    · rw [← nCf, Nat.card_units, M.card]; omega
    · rw [mul_div_cancel_left, ← hm]
      exact IsPrimitiveRoot.coe_units_iff.mp pr
    · rw [← hm]; exact pA
    · rw [← hm]; simpa [A', r', hmul] using pB
    · rw [← hm]; simpa [A', r', hmul] using pAB
  exact key _ hm

/-! ### Explicit Hamiltonian cycle -/

/-- `L` lists all nonzero elements once and every cyclic neighbour product minus one is
primitive. -/
def checkCycle (p k : ℕ) (c : List ℕ) (L : List (List ℕ)) (ps : List ℕ) : Bool :=
  baseB p k c ps && (L.length == p^k-1) && L.all (normB p k) && L.all (· != zeroL k) &&
    decide L.Nodup &&
    (List.range (p^k-1)).all (fun i =>
      orderB p k c (subOne p (mulR p k c (L.getD i []) (L.getD ((i+1) % (p^k-1)) [])))
        (p^k-1) ps)

lemma checkCycle_sound {p k : ℕ} {c : List ℕ} {L : List (List ℕ)} {ps : List ℕ}
    (h : checkCycle p k c L ps = true) : GoodOrder.{u} (p^k) := by
  simp only [checkCycle, bAT, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hbase, hlen⟩, hnorm⟩, hnz⟩, hnodup⟩, hedge⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck _ ps (n := p^k-1)
    (by omega) (by omega) (by omega) hps (hedge 0 (by omega))
  haveI := M.finite
  have hone := M.one hp.one_lt hk
  have hmem : ∀ i, i < p^k-1 → L.getD i [] ∈ L := fun i hi => by
    rw [getE _ _ (by omega)]
    exact List.getElem_mem _
  have h0 : ∀ i : Fin (p^k-1), ev α (L.getD i.val []) ≠ 0 := by
    intro i hz
    refine hnz _ (hmem i.val i.isLt) (M.inj _ _ (hnorm _ (hmem i.val i.isLt))
      (normB_zeroL hp.pos) ?_)
    rw [hz, zeroL, ev_replicate]
  let v : Fin (p^k-1) → Kˣ := fun i => uM _ (h0 i)
  haveI : Fintype Kˣ := fF _
  have hinj : InjF v := by
    intro i j hij
    have h1 : ev α (L.getD i.val []) = ev α (L.getD j.val []) :=
      congrArg (fun u : Kˣ => (u : K)) hij
    have h2 := M.inj _ _ (hnorm _ (hmem i.val i.isLt)) (hnorm _ (hmem j.val j.isLt)) h1
    rw [getE _ _ (by omega), getE _ _ (by omega)] at h2
    exact extF ((hnodup.getElem_inj_iff).mp h2)
  have hcard : fCd (Fin (p^k-1)) = fCd Kˣ := by
    rw [Fintype.card_fin, ← nCf, Nat.card_units, M.card]
  refine goodOrder_of_model M.card ⟨by omega,
    ofB v ((fBI v).mpr ⟨hinj, hcard⟩), ?_⟩
  intro i
  have := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps (hedge i.val i.isLt)
  rw [ev_subOne α M.hp hp.pos, ev_mulR α M.hp M.hc] at this
  exact this

/-! ### Batches -/

/-- A certificate for one prime-power order. -/
inductive Cert where
  | odd (p k : ℕ) (c a r b ps : List ℕ)
  | even (k : ℕ) (c a r b ps : List ℕ)
  | cycle (p k : ℕ) (c : List ℕ) (L : List (List ℕ)) (ps : List ℕ)

def Cert.order : Cert → ℕ
  | .odd p k _ _ _ _ _ => p^k
  | .even k _ _ _ _ _ => 2^k
  | .cycle p k _ _ _ => p^k

def Cert.check : Cert → Bool
  | .odd p k c a r b ps => checkOdd p k c a r b ps
  | .even k c a r b ps => checkEven k c a r b ps
  | .cycle p k c L ps => checkCycle p k c L ps

lemma Cert.sound : ∀ {x : Cert}, x.check = true → GoodOrder.{u} x.order
  | .odd _ _ _ _ _ _ _, h => checkOdd_sound h
  | .even _ _ _ _ _ _, h => checkEven_sound h
  | .cycle _ _ _ _ _, h => checkCycle_sound h

def checkAll (l : List Cert) : Bool := l.all Cert.check

lemma checkAll_sound {l : List Cert} (h : checkAll l = true) :
    ∀ q ∈ l.map Cert.order, GoodOrder.{u} q := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact Cert.sound (List.all_eq_true.mp h x hx)

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs0 : List Cert := [
  .even 3 [1,1,0] [0,1,0] [0,0,1] [1,1,0] [7],
  .even 6 [1,1,0,0,0,0] [0,1,1,0,0,0] [1,0,1,1,1,1] [0,0,0,1,0,0] [3,7],
  .even 8 [1,0,1,1,1,0,0,0] [1,1,0,0,0,0,0,0] [1,1,0,0,1,1,1,1] [0,0,0,1,0,0,0,0] [3,5,17],
  .odd 3 6 [1,2,0,0,0,0] [1,1,0,0,0,0] [2,1,0,0,0,0] [2,0,1,0,0,0] [2,7,13],
  .odd 41 2 [29,40] [1,1] [1,17] [2,1] [2,3,5,7],
  .odd 59 2 [57,58] [8,1] [49,10] [18,1] [2,3,5,29],
  .odd 83 2 [81,82] [1,1] [1,81] [5,1] [2,3,7,41],
  .odd 113 2 [103,112] [1,1] [1,55] [16,1] [2,3,7,19],
  .odd 149 2 [146,148] [9,1] [65,141] [13,1] [2,3,5,37],
  .odd 239 2 [226,238] [1,1] [1,72] [21,1] [2,3,5,7,17],
  .odd 379 2 [369,378] [17,1] [112,301] [31,1] [2,3,5,7,19],
  .odd 911 2 [874,910] [1,1] [1,664] [30,1] [2,3,5,7,13,19]]

def orders0 : List ℕ := [8,64,256,729,1681,3481,6889,12769,22201,57121,143641,829921]

lemma certs0_ok : checkAll certs0 = true := by decide +kernel

lemma certs0_orders : certs0.map Cert.order = orders0 := by decide +kernel

lemma good0 : ∀ q ∈ orders0, GoodOrder.{u} q :=
  certs0_orders ▸ checkAll_sound certs0_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs1 : List Cert := [
  .odd 3 2 [1,2] [1,1] [2,1] [0,2] [2],
  .odd 3 4 [1,2,0,0] [1,1,0,0] [1,2,1,0] [1,0,0,1] [2,5],
  .odd 17 2 [14,16] [0,1] [13,11] [1,2] [2,3],
  .odd 29 2 [26,28] [9,2] [14,17] [24,2] [2,3,5,7],
  .odd 43 2 [40,42] [0,1] [13,12] [7,1] [2,3,7,11],
  .odd 61 2 [59,60] [11,1] [44,14] [29,1] [2,3,5,31],
  .odd 89 2 [83,88] [1,1] [1,73] [8,1] [2,3,5,11],
  .odd 11 4 [9,10,0,0] [1,1,0,0] [2,1,10,1] [0,2,0,0] [2,3,5,61],
  .odd 151 2 [139,150] [1,1] [1,125] [11,1] [2,3,5,19],
  .odd 281 2 [278,280] [1,1] [1,278] [10,1] [2,3,5,7,47],
  .odd 419 2 [417,418] [1,1] [1,377] [85,1] [2,3,5,7,11,19],
  .odd 1429 2 [1396,1428] [1,1] [1,86] [21,1] [2,3,5,7,11,13,17]]

def orders1 : List ℕ := [9,81,289,841,1849,3721,7921,14641,22801,78961,175561,2042041]

lemma certs1_ok : checkAll certs1 = true := by decide +kernel

lemma certs1_orders : certs1.map Cert.order = orders1 := by decide +kernel

lemma good1 : ∀ q ∈ orders1, GoodOrder.{u} q :=
  certs1_orders ▸ checkAll_sound certs1_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs2 : List Cert := [
  .even 4 [1,1,0,0] [0,1,0,0] [0,1,0,0] [0,0,1,0] [3,5],
  .odd 11 2 [4,10] [1,1] [1,9] [4,1] [2,3,5],
  .odd 7 3 [5,4,0] [3,1,0] [5,1,2] [4,2,0] [2,3,19],
  .odd 31 2 [19,30] [7,1] [27,6] [24,1] [2,3,5],
  .odd 13 3 [7,12,0] [6,1,0] [7,2,4] [5,2,0] [2,3,61],
  .even 12 [1,1,0,0,1,0,1,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0,0,0] [0,0,1,0,0,0,0,0,0,0,0,0] [3,5,7,13],
  .odd 101 2 [98,100] [9,1] [70,4] [12,1] [2,3,5,17],
  .odd 5 6 [3,4,0,0,0,0] [1,1,0,0,0,0] [4,2,4,1,4,1] [2,0,1,0,0,0] [2,3,7,31],
  .odd 13 4 [11,12,12,0] [3,1,0,0] [5,4,4,3] [9,1,0,0] [2,3,5,7,17],
  .odd 307 2 [302,306] [13,1] [175,139] [45,1] [2,3,7,11,17],
  .odd 461 2 [459,460] [31,1] [73,182] [55,1] [2,3,5,7,11,23]]

def orders2 : List ℕ := [16,121,343,961,2197,4096,10201,15625,28561,94249,212521]

lemma certs2_ok : checkAll certs2 = true := by decide +kernel

lemma certs2_orders : certs2.map Cert.order = orders2 := by decide +kernel

lemma good2 : ∀ q ∈ orders2, GoodOrder.{u} q :=
  certs2_orders ▸ checkAll_sound certs2_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs3 : List Cert := [
  .cycle 5 2 [3,4] [[1,0],[3,2],[1,1],[1,2],[4,2],[0,1],[4,0],[2,3],[0,4],[1,3],[4,4],[4,3],[0,2],[2,0],[3,1],[3,4],[3,3],[4,1],[2,2],[1,4],[3,0],[0,3],[2,4],[2,1]] [2,3],
  .odd 5 3 [3,2,0] [2,1,0] [0,4,3] [4,4,0] [2,31],
  .odd 19 2 [17,18] [1,1] [1,7] [6,1] [2,3,5],
  .even 10 [1,0,0,1,0,0,0,0,0,0] [1,1,0,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0] [0,1,1,0,0,0,0,0,0,0] [3,11,31],
  .odd 47 2 [34,46] [1,1] [1,36] [3,1] [2,3,23],
  .odd 67 2 [55,66] [28,1] [62,30] [36,1] [2,3,11,17],
  .odd 103 2 [98,102] [1,1] [1,60] [10,1] [2,3,13,17],
  .odd 131 2 [117,130] [1,1] [1,65] [8,1] [2,3,5,11,13],
  .odd 181 2 [163,180] [16,1] [47,9] [47,1] [2,3,5,7,13],
  .odd 311 2 [294,310] [2,1] [263,49] [4,1] [2,3,5,13,31],
  .odd 571 2 [568,570] [11,1] [183,96] [12,1] [2,3,5,11,13,19]]

def orders3 : List ℕ := [25,125,361,1024,2209,4489,10609,17161,32761,96721,326041]

lemma certs3_ok : checkAll certs3 = true := by decide +kernel

lemma certs3_orders : certs3.map Cert.order = orders3 := by decide +kernel

lemma good3 : ∀ q ∈ orders3, GoodOrder.{u} q :=
  certs3_orders ▸ checkAll_sound certs3_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs4 : List Cert := [
  .odd 3 3 [2,1,0] [0,1,0] [2,0,2] [1,1,0] [2,13],
  .odd 13 2 [11,12] [1,1] [2,1] [0,2] [2,3,7],
  .odd 23 2 [16,22] [1,1] [1,11] [16,1] [2,3,11],
  .odd 11 3 [7,10,0] [9,2,0] [5,7,7] [0,4,0] [2,5,7,19],
  .odd 7 4 [2,4,6,0] [0,1,0,0] [3,3,0,3] [6,1,0,0] [2,3,5],
  .odd 71 2 [60,70] [0,1] [33,32] [3,1] [2,3,5,7],
  .odd 109 2 [103,108] [1,1] [1,34] [15,1] [2,3,5,11],
  .odd 137 2 [131,136] [1,1] [1,89] [15,1] [2,3,17,23],
  .odd 211 2 [208,210] [16,1] [210,183] [68,1] [2,3,5,7,53],
  .odd 331 2 [320,330] [1,1] [1,30] [2,1] [2,3,5,11,83],
  .odd 659 2 [649,658] [32,1] [461,219] [41,1] [2,3,5,7,11,47]]

def orders4 : List ℕ := [27,169,529,1331,2401,5041,11881,18769,44521,109561,434281]

lemma certs4_ok : checkAll certs4 = true := by decide +kernel

lemma certs4_orders : certs4.map Cert.order = orders4 := by decide +kernel

lemma good4 : ∀ q ∈ orders4, GoodOrder.{u} q :=
  certs4_orders ▸ checkAll_sound certs4_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs5 : List Cert := [
  .odd 7 2 [4,6] [0,1] [5,4] [2,1] [2,3],
  .odd 3 5 [2,1,0,0,0] [0,1,0,0,0] [2,0,0,0,2] [1,1,0,0,0] [2,11],
  .odd 5 4 [3,3,4,0] [1,1,0,0] [1,4,3,2] [2,1,0,0] [2,3,13],
  .odd 37 2 [32,36] [1,1] [1,27] [14,1] [2,3,19],
  .odd 53 2 [48,52] [16,1] [50,25] [39,1] [2,3,13],
  .odd 79 2 [76,78] [1,1] [1,50] [9,1] [2,3,5,13],
  .odd 23 3 [20,22,0] [1,1,0] [13,17,6] [18,1,0] [2,7,11,79],
  .odd 139 2 [137,138] [1,1] [1,67] [6,1] [2,3,5,7,23],
  .odd 229 2 [223,228] [1,1] [1,38] [2,1] [2,3,5,19,23],
  .odd 349 2 [347,348] [15,1] [248,107] [16,1] [2,3,5,7,29],
  .odd 859 2 [857,858] [20,1] [858,407] [25,1] [2,3,5,11,13,43]]

def orders5 : List ℕ := [49,243,625,1369,2809,6241,12167,19321,52441,121801,737881]

lemma certs5_ok : checkAll certs5 = true := by decide +kernel

lemma certs5_orders : certs5.map Cert.order = orders5 := by decide +kernel

lemma good5 : ∀ q ∈ orders5, GoodOrder.{u} q :=
  certs5_orders ▸ checkAll_sound certs5_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

/-- The nonprime prime-power orders of the reduced exceptional set. -/
def extensionOrders : List ℕ := [8,9,16,25,27,49,64,81,121,125,169,243,256,289,343,361,529,625,729,841,961,1024,1331,1369,1681,1849,2197,2209,2401,2809,3481,3721,4096,4489,5041,6241,6889,7921,10201,10609,11881,12167,12769,14641,15625,17161,18769,19321,22201,22801,28561,32761,44521,52441,57121,78961,94249,96721,109561,121801,143641,175561,212521,326041,434281,737881,829921,2042041]

lemma extensionOrders_perm : extensionOrders.Perm (orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5) := by decide +kernel

lemma extensionOrders_good : ∀ q ∈ extensionOrders, GoodOrder.{u} q := by
  intro q h
  have allGood : ∀ x ∈ orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5, GoodOrder.{u} x := by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨good0, good1⟩, good2⟩, good3⟩, good4⟩, good5⟩
  exact allGood q (extensionOrders_perm.mem_iff.mp h)

end SunBatchExtension

namespace SunSieve
open Finset

def localFactor (p : ℕ) : ℚ := (p-1 : ℕ)^2 / (4*(p : ℚ))
def smallPart (p : ℕ) : ℚ := (if p=2 then 1/8 else 1) *
  (if p=3 then 1/3 else 1) * (if p=5 then 4/5 else 1)
def step (p e : ℕ) : ℚ := (p:ℚ)^(e-1) * (if p≤5 then 1 else localFactor p)
def cost (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, step p (n.factorization p)
def ratio (n : ℕ) : ℚ := (n.totient:ℚ)^2 / (4^n.primeFactors.card * n)

lemma local_ge_one {p : ℕ} (hp : p.Prime) (h : 5<p) : 1 ≤ localFactor p := by
  have h7 : 7 ≤ p := by
    by_contra! hh; have : p=6 := by omega
    subst p; exact (by decide : ¬ nPr 6) hp
  have hq : (7:ℚ) ≤ p := by exact_mod_cast h7
  unfold localFactor
  rw [castS (by omega : 1≤p),nC1,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq)]

lemma step_ge_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : (p:ℚ)^(e-1) ≤ step p e := by
  unfold step; split_ifs with h
  · simp
  · exact le_mul_of_one_le_right (by positivity) (local_ge_one hp (by omega))

lemma step_ge_one {p : ℕ} (hp : p.Prime) (e : ℕ) : 1 ≤ step p e :=
  (one_le_pow₀ (by exact_mod_cast hp.one_le)).trans (step_ge_pow hp e)

lemma local_split {p : ℕ} (hp : p.Prime) (e : ℕ) :
    smallPart p * step p e = (p:ℚ)^(e-1)*localFactor p := by
  by_cases h : p≤5
  · interval_cases p <;> norm_num [smallPart,step,localFactor] at *
    all_goals ring
  · simp [step,smallPart,h,show p≠2 by omega,show p≠3 by omega,show p≠5 by omega]

lemma min_small (s : Finset ℕ) : (1:ℚ)/30 ≤ ∏ p ∈ s, smallPart p := by
  simp only [smallPart, prod_mul_distrib, prod_ite_eq']
  split_ifs <;> norm_num

lemma ratio_eq {n : ℕ} (hn : n≠0) :
    ratio n = (∏ p ∈ n.primeFactors, smallPart p) * cost n := by
  have hf : (n.totient:ℚ) = ∏ p ∈ n.primeFactors,
      ((p:ℚ)^(n.factorization p-1) * (p-1 : ℕ)) := by
    exact_mod_cast (Nat.totient_eq_prod_factorization hn)
  have hd : (n:ℚ) = ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn)
  unfold ratio cost
  rw [hf, ← prod_pow]
  nth_rw 1 [hd]
  rw [← Finset.prod_const (s := n.primeFactors) (b := (4:ℚ)), ← prod_mul_distrib,
    ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [local_split (primeF hp)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((primeF hp).factorization_pos_of_dvd hn (dvdF hp)).ne'
  rw [hk, Nat.succ_sub_one, pow_succ (p:ℚ) k]
  unfold localFactor
  have h₀ : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  field_simp

lemma cost_lt {n : ℕ} (hn : 0<n) (hbad : n.totient^2 < 16*4^n.primeFactors.card*n) :
    cost n < 480 := by
  have hr : ratio n < 16 := by
    apply (div_lt_iff₀ (show 0 < (4:ℚ)^n.primeFactors.card*n by positivity)).mpr
    exact_mod_cast (by simpa [mul_assoc] using hbad : n.totient^2 < 16*(4^n.primeFactors.card*n))
  rw [ratio_eq hn.ne'] at hr
  have hc : 0 ≤ cost n := Finset.prod_nonneg fun p hp =>
    (step_ge_one (primeF hp) _).trans' (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr (min_small n.primeFactors)) hc]

lemma step_le_cost {n p : ℕ} (hp : p ∈ n.primeFactors) :
    step p (n.factorization p) ≤ cost n := by
  have hs : {p} ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr hp
  simpa [cost] using Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q => step q (n.factorization q)) hs
    (fun q hq => (show 0 ≤ (1:ℚ) by norm_num).trans
      (step_ge_one (primeF (hs hq)) _))
    (fun q hq _ => step_ge_one (primeF hq) _)

lemma factor_bounds {n p : ℕ} (hp : p ∈ n.primeFactors) (hcost : cost n < 480) :
    p < 1922 ∧ n.factorization p < 10 := by
  have hs := (step_le_cost hp).trans_lt hcost
  have hprime := primeF hp
  have hpow := (step_ge_pow hprime (n.factorization p)).trans_lt hs
  constructor
  · by_contra! hh
    have hq : (1922:ℚ) ≤ p := by exact_mod_cast hh
    have hp0 : 0 < (p:ℚ) := by linarith
    have hge : 480 ≤ localFactor p := by
      unfold localFactor
      rw [castS (by omega : 1≤p),nC1,le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hq)]
    have hle : localFactor p ≤ step p (n.factorization p) := by
      rw [step,if_neg (by omega : ¬p≤5)]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by exact_mod_cast hprime.one_le))
    linarith
  · by_contra! hh
    have h₁ : (2:ℚ)^9 ≤ (p:ℚ)^9 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hprime.two_le) _
    have h₂ : (p:ℚ)^9 ≤ (p:ℚ)^(n.factorization p-1) :=
      pow_le_pow_right₀ (by exact_mod_cast hprime.one_le) (by omega)
    norm_num at h₁
    linarith

def budgetFactor (p e : ℕ) : ℚ := if e=0 then 1 else step p e

def graphM (n : ℕ) : ℕ := 1+Nat.sqrt ((2^n.primeFactors.card-1)^2*(n+1))

lemma floor_graphM (n : ℕ) : ⌊1+((2:ℝ)^n.primeFactors.card-1)*sqR (n+1:ℕ)⌋₊ = graphM n := by
  let w : ℕ := 2^n.primeFactors.card-1
  have hw₁ : 1≤(2:ℕ)^n.primeFactors.card := Nat.one_le_pow _ _ (by decide)
  have hw : (w : ℝ) = (2:ℝ)^n.primeFactors.card-1 := by
    simp [w,castS hw₁]
  rw [← hw, show (w:ℝ)*sqR (n+1:ℕ) = sqR ((w^2*(n+1):ℕ):ℝ) by
    rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]]
  rw [add_comm,Nat.floor_add_one (by positivity), Real.nat_floor_real_sqrt_eq_nat_sqrt]
  simp [w,graphM,Nat.add_comm]

lemma graph_bad_implies_bad {n : ℕ} (hn : 2≤n) (h : n.totient < 3*graphM n+1) :
    n.totient^2 < 16*4^n.primeFactors.card*n := by
  let W := (2:ℕ)^n.primeFactors.card
  let w := W-1
  let s := Nat.sqrt (w^2*(n+1))
  have hW : 1 ≤ W := Nat.one_le_pow _ _ (by decide)
  have hcast : (w:ℝ) = W-1 := by simp [w,castS hW]
  have hs : (s:ℝ)^2 ≤ (w:ℝ)^2*((n:ℝ)+1) := by exact_mod_cast (Nat.sqrt_le' (w^2*(n+1)))
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hroot := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
  have hroot₁ : 1 ≤ sqR n := by nlinarith [sqN (n:ℝ)]
  have hh : (3*(s:ℝ))^2 ≤ (4*(w:ℝ)*sqR n)^2 := by
    simp only [mul_pow,hroot]
    nlinarith [mul_nonneg (sq_nonneg (w:ℝ)) (show 0≤7*(n:ℝ)-9 by linarith)]
  have hbound := (sq_le_sq₀ (by positivity) (by positivity)).mp hh
  have hnum : n.totient < 3*s+4 := by change n.totient < 3*(1+s)+1 at h; omega
  have hr : (n.totient:ℝ) < 4*(W:ℝ)*sqR n := by
    have hh' : (n.totient:ℝ) < 3*(s:ℝ)+4 := by exact_mod_cast hnum
    rw [hcast] at hbound
    nlinarith
  have hsq := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hr
  have hWsq : W^2 = 4^n.primeFactors.card := by
    dsimp [W]; rw [← pow_mul,Nat.mul_comm, pow_mul]; norm_num
  simp only [mul_pow,hroot] at hsq
  have hWreal : (W:ℝ)^2 = 4^n.primeFactors.card := by exact_mod_cast hWsq
  rw [hWreal] at hsq
  norm_num at hsq
  exact_mod_cast hsq

def fieldExceptions : Set ℕ := {q | 7<q ∧ (q-1).totient < 3*graphM (q-1)+1 ∧ IsPrimePow q}

lemma fieldExceptions_iff (n : ℕ) : n+1 ∈ fieldExceptions ↔
    7<n+1 ∧ n.totient < 3*graphM n+1 ∧ IsPrimePow (n+1) := by
  simp [fieldExceptions]

end SunSieve

namespace SunSieve
open Finset
/-- Integer numerator and denominator of the relaxed local factor. -/
def up (p e : Nat) : Nat :=
  if e=0 then 1 else p^(e-1)*(if p≤5 then 1 else (p-1)^2)
def down (p e : Nat) : Nat := if e=0 ∨ p≤5 then 1 else 4*p
def phiPart (p e : Nat) : Nat := if e=0 then 1 else p^(e-1)*(p-1)
def wPart (e : Nat) : Nat := if e=0 then 1 else 2

lemma down_pos {p e : Nat} : 0<down p e := by unfold down; split_ifs <;> omega
lemma budget_eq (p e : Nat) : budgetFactor p e = (up p e : ℚ)/(down p e : ℚ) := by
  by_cases he : e=0 <;> by_cases hp : p≤5 <;> simp [budgetFactor,step,localFactor,up,down,he,hp,mul_div_assoc]

lemma cutoff {p q e : Nat} (hp : 5<p) (hle : p≤q) (he : e≠0) :
    ((p-2:ℕ):ℚ)/4 ≤ budgetFactor q e := by
  have hq : ¬q≤5 := by omega
  have hq₀ : 0<(q:ℚ) := by exact_mod_cast (by omega : 0<q)
  have hq₁ : 1≤(q:ℚ) := by exact_mod_cast (by omega : 1≤q)
  have hlocal : ((p-2:ℕ):ℚ)/4 ≤ localFactor q := by
    unfold localFactor
    rw [castS (by omega : 2≤p),castS (by omega : 1≤q),le_div_iff₀ (by positivity)]
    push_cast
    have hle' : (p:ℚ)≤q := by exact_mod_cast hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle') hq₀.le]
  exact hlocal.trans (by simp only [budgetFactor,he,if_false,step,hq]
                         exact le_mul_of_one_le_left (by unfold localFactor; positivity) (one_le_pow₀ hq₁))

structure Node where
  value : Nat
  phi : Nat
  w : Nat
deriving DecidableEq, Repr

def Node.take (s : Node) (p e : Nat) : Node :=
  ⟨s.value*p^e,s.phi*phiPart p e,s.w*wPart e⟩

def visit (leaf : Node → Bool) : List Nat → Nat → Nat → Node → Bool
  | [], _, _, s => leaf s
  | p::ps, u,v,s =>
    if 5<p ∧ 4*u ≤ (p-2)*v then leaf s else
      (List.range 10).all fun e =>
        if up p e*v < u*down p e then
          visit leaf ps (u*down p e) (v*up p e) (s.take p e)
        else true

def finish (s : Node) (ps : List Nat) (e : Nat → Nat) : Node :=
  ⟨s.value * (ps.map fun q => q^(e q)).prod,
   s.phi * (ps.map fun q => phiPart q (e q)).prod,
   s.w * (ps.map fun q => wPart (e q)).prod⟩

lemma finish_cons (s : Node) (p : Nat) (ps : List Nat) (e : Nat → Nat) :
    finish s (p::ps) e = finish (s.take p (e p)) ps e := by
  simp [finish,Node.take,Nat.mul_assoc]

lemma finish_zero (s : Node) (ps : List Nat) (e : Nat → Nat) (hz : ∀ q∈ps,e q=0) :
    finish s ps e = s := by
  induction ps generalizing s with
  | nil => simp [finish]
  | cons p ps ih =>
    rw [finish_cons,ih _ (fun q hq => hz q (by simp [hq]))]
    simp [Node.take,hz p (by simp),phiPart,wPart]

lemma single_weight (ps : List Nat) (e : Nat → Nat)
    (hpos : ∀ q∈ps,1≤budgetFactor q (e q)) {p : Nat} (hp : p∈ps) :
    budgetFactor p (e p) ≤ (ps.map (fun q => budgetFactor q (e q))).prod := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    have ht : 1 ≤ (ps.map (fun r => budgetFactor r (e r))).prod := by
      apply List.one_le_prod; intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz; exact hpos r (by simp [hr])
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_mul_of_one_le_right (by linarith [hpos p (by simp)]) ht
    · exact (ih (fun r hr => hpos r (by simp [hr])) hp).trans
        (le_mul_of_one_le_left (by linarith) (hpos q (by simp)))

lemma visit_sound (leaf : Node → Bool) (ps : List Nat) (u v : Nat) (s : Node) (e : Nat → Nat)
    (hsort : ps.Pairwise (·≤·)) (hpos : ∀ q∈ps,1≤budgetFactor q (e q))
    (he : ∀ q∈ps,e q<10) (hv : 0<v)
    (hb : (ps.map (fun q => budgetFactor q (e q))).prod * (v:ℚ) < u)
    (hcheck : visit leaf ps u v s = true) : leaf (finish s ps e) = true := by
  induction ps generalizing s u v with
  | nil => simpa [visit,finish] using hcheck
  | cons p ps ih =>
    by_cases hstop : 5<p ∧ 4*u ≤ (p-2)*v
    · have hz : ∀ q∈p::ps,e q=0 := by
        intro q hq
        by_contra hne
        have hle : p≤q := by rcases List.mem_cons.mp hq with rfl | ht; exact le_rfl; exact (List.pairwise_cons.mp hsort).1 q ht
        have hl := (cutoff hstop.1 hle hne).trans (single_weight _ _ hpos hq)
        have hstop' : (4:ℚ)*u ≤ (p-2:ℕ)*(v:ℚ) := by exact_mod_cast hstop.2
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤(v:ℚ) by positivity)]
      rw [finish_zero _ _ _ hz]
      simpa [visit,hstop] using hcheck
    · simp only [visit,if_neg hstop,List.all_eq_true] at hcheck
      have hw := single_weight _ _ hpos (lMS ..)
      have hw' := (mul_le_mul_of_nonneg_right hw (show 0≤(v:ℚ) by positivity)).trans_lt hb
      rw [budget_eq] at hw'
      have hd : 0<(down p (e p):ℚ) := by exact_mod_cast (@down_pos p (e p))
      have htest : up p (e p)*v < u*down p (e p) := by
        exact_mod_cast ((div_lt_iff₀ hd).mp (by simpa [div_mul_eq_mul_div] using hw' :
          ((up p (e p):ℚ)*v)/down p (e p)<u))
      have hrun := hcheck (e p) (List.mem_range.mpr (he p (by simp)))
      rw [if_pos htest] at hrun
      rw [finish_cons]
      apply ih _ _ _ (List.pairwise_cons.mp hsort).2 (fun q hq => hpos q (by simp [hq]))
        (fun q hq => he q (by simp [hq])) _ _ hrun
      · have hp' := hpos p (by simp)
        rw [budget_eq] at hp'
        have : (0:ℚ)<up p (e p) := (div_pos_iff_of_pos_right hd).mp (by linarith)
        exact Nat.mul_pos hv (by exact_mod_cast this)
      · simp only [List.map_cons,List.prod_cons,budget_eq p (e p)] at hb
        push_cast
        field_simp [hd.ne'] at hb
        linarith only [show (up p (e p):ℚ) * (ps.map (fun q => budgetFactor q (e q))).prod * v <
          u*down p (e p) by linarith only [hb]]

inductive KeyTree where
  | nil
  | node (k : Nat) (l r : KeyTree)
deriving Inhabited

def KeyTree.has : KeyTree → Nat → Bool
  | .nil,_ => false
  | .node k l r,q => if q<k then l.has q else if k<q then r.has q else true

def KeyTree.keys : KeyTree → List Nat
  | .nil => []
  | .node k l r => l.keys ++ k::r.keys

lemma KeyTree.mem_of_has (t : KeyTree) (q : Nat) (h : t.has q) : q∈t.keys := by
  induction t with
  | nil => simp [has] at h
  | node k l r hl hr =>
    simp only [has] at h
    simp only [keys,lMA,List.mem_cons]
    split at h
    · exact inL (hl h)
    · split at h
      · exact inR (inR (hr h))
      · exact inR (inL (by omega))

def seekDiv (q : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | f+1,d => if q%d=0 then d else if q<d*d then 1 else seekDiv q f (d+1)

def splitWitness (q : Nat) : Bool :=
  let d := Nat.gcd q ((seekDiv q 6000 2)^32)
  let c := q/d
  decide (1<d ∧ 1<c ∧ d*c=q ∧ Nat.gcd d c=1)

lemma splitWitness_sound {q : Nat} (hs : splitWitness q) : ¬IsPrimePow q := by
  intro hpow
  let d := Nat.gcd q ((seekDiv q 6000 2)^32)
  let c := q/d
  have hh : 1<d ∧ 1<c ∧ d*c=q ∧ d.Coprime c := of_decide_eq_true hs
  have hd := hh.2.2.2.isPrimePow_dvd_mul hpow
  obtain h|h := hd.mp (hh.2.2.1 ▸ dvd_rfl)
  · have hle := nLD (by omega : 0<d) h
    have hlt : d < d*c := by simpa using Nat.mul_lt_mul_of_pos_left hh.2.1 (by omega : 0<d)
    omega
  · have hle := nLD (by omega : 0<c) h
    have hlt : c < d*c := by simpa using Nat.mul_lt_mul_of_pos_right hh.1 (by omega : 0<c)
    omega

def leafTest (t : KeyTree) (s : Node) : Bool :=
  let q := s.value+1
  let cutoff := (s.phi - 4)/3+1
  decide (q≤7) || (decide (4 ≤ s.phi) && decide ((s.w-1)^2*q < cutoff^2)) || t.has q || splitWitness q

lemma leafTest_sound {t : KeyTree} {n : Nat} (h : leafTest t ⟨n,n.totient,2^n.primeFactors.card⟩)
    (hb : 7<n+1 ∧ n.totient < 3*graphM n+1 ∧ IsPrimePow (n+1)) : n+1 ∈ t.keys := by
  simp only [leafTest,Bool.or_eq_true,bAT,decide_eq_true_eq] at h
  rcases h with ((h|⟨hφ,hs⟩)|h)|h
  · omega
  · have hlt : Nat.sqrt ((2^n.primeFactors.card-1)^2*(n+1)) < (n.totient-4)/3+1 := Nat.sqrt_lt.mpr (by simpa only [← pow_two] using hs)
    unfold graphM at hb
    omega
  · exact t.mem_of_has _ h
  · exact (splitWitness_sound h hb.2.2).elim

end SunSieve

namespace SunSieve
lemma visit_small (p : Nat) (hp : p≤5) (leaf : Node → Bool) (ps : List Nat)
    (u v : Nat) (s : Node)
    (h : ∀ i : Fin 10, up p i.val*v < u*down p i.val →
      visit leaf ps (u*down p i.val) (v*up p i.val) (s.take p i.val)) :
    visit leaf (p::ps) u v s := by
  rw [visit,if_neg (by omega),List.all_eq_true]
  intro i hi
  split_ifs with he
  · exact h ⟨i,List.mem_range.mp hi⟩ he
  · rfl

end SunSieve

open SunSieve
namespace SunSieveLiteral
-- Split at the first key of each certificate block and distribute the extra orders among
-- those blocks. keys_eq checks the ordered list of all 2439 entries against the certificates.
def balanced : Nat → List Nat → KeyTree
  | 0, _ => .nil
  | h+1, xs =>
    let m := xs.length / 2
    match xs[m]? with
    | none => .nil
    | some x => .node x (balanced h (xs.take m)) (balanced h (xs.drop (m+1)))

def weave : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | d+1, x::xs, y::ys => if x < y then x::weave d xs (y::ys) else y::weave d (x::xs) ys

open SunBatchPrime in
def table : KeyTree :=
  (.node 47059
    (.node 9931
      (.node 2731
        (.node 673
          (balanced 8 (weave 170 orders0 [8,9,13,16,25,27,49,64,81,121,125,169,243,256,289,343,361,529,625]))
          (.node 1663
            (balanced 8 (weave 170 orders1.tail [729,841,961,1024,1331,1369]))
            (balanced 8 (weave 170 orders2.tail [1681,1849,2197,2209,2401]))))
        (.node 4271
          (balanced 8 (weave 170 orders3.tail [2809,3481,3721,4096]))
          (.node 7177
            (balanced 8 (weave 170 orders4.tail [4489,5041,6241,6889]))
            (balanced 8 (weave 170 orders5.tail [7921])))))
      (.node 19231
        (.node 12979
          (balanced 8 (weave 170 orders6.tail [10201,10609,11881,12167,12769]))
          (.node 16087
            (balanced 8 (weave 170 orders7.tail [14641,15625]))
            (balanced 8 (weave 170 orders8.tail [17161,18769]))))
        (.node 23371
          (balanced 8 (weave 170 orders9.tail [19321,22201,22801]))
          (.node 30091
            (balanced 8 (weave 170 orders10.tail [28561]))
            (balanced 8 (weave 170 orders11.tail [32761,44521]))))))
    (.node 139921
      (.node 89611
        (.node 61909
          (balanced 8 (weave 170 orders12.tail [52441,57121]))
          (.node 74551
            (balanced 8 orders13.tail)
            (balanced 8 (weave 170 orders14.tail [78961]))))
        (.node 102811
          (balanced 8 (weave 170 orders15.tail [94249,96721]))
          (.node 119311
            (balanced 8 (weave 170 orders16.tail [109561]))
            (balanced 8 (weave 170 orders17.tail [121801])))))
      (.node 551311
        (.node 242971
          (balanced 8 (weave 170 orders18.tail [143641,175561,212521]))
          (.node 424271
            (balanced 8 (weave 170 orders19.tail [326041]))
            (balanced 8 (weave 170 orders20.tail [434281]))))
        (.node 694261
          (balanced 8 orders21.tail)
          (.node 2323231
            (balanced 8 (weave 170 orders22.tail [737881,829921,2042041]))
            (balanced 8 orders23.tail))))))


def rest : List Nat := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913]
def primes := 2::3::5::rest
end SunSieveLiteral

open SunSieve Finset
namespace SunSieveLiteral
def divisorsToTry : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
def primeScreen (n : Nat) := decide (2≤n) && divisorsToTry.all fun d => decide (n=d ∨ n%d ≠ 0)

lemma primeScreen_of_prime {p : Nat} (hp : p.Prime) : primeScreen p := by
  simp only [primeScreen,bAT,decide_eq_true_eq,List.all_eq_true]
  refine ⟨hp.two_le,?_⟩
  intro d hd
  by_cases h : p=d
  · exact inL h
  · refine inR fun hm => ?_
    have hh : divisorsToTry.all (fun d => decide (1<d)) = true := by decide
    have hd' : 1<d := of_decide_eq_true (List.all_eq_true.mp hh d hd)
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with he|he <;> omega

lemma quick_primes : primes = (List.range 1922).filter primeScreen := by decide +kernel
lemma prime_contains (p : Nat) (h : p<1922) (hp : p.Prime) : p∈primes := by
  rw [quick_primes]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h,primeScreen_of_prime hp⟩

lemma primes_sorted_lt : primes.Pairwise (·<·) := by
  rw [← List.isChain_iff_pairwise]
  decide +kernel
lemma primes_sorted : primes.Pairwise (·≤·) := primes_sorted_lt.imp (fun h => Nat.le_of_lt h)
lemma primes_nodup : primes.Nodup := primes_sorted_lt.imp (fun h => Nat.ne_of_lt h)
end SunSieveLiteral
namespace SunSieve
open Finset
lemma universal_quick_coverage (t : KeyTree) (ps : List Nat)
    (hdu : ps.Nodup) (hcontains : ∀ p, p<1922 → p.Prime → p∈ps) (hsort : ps.Pairwise (·≤·))
    (test : visit (leafTest t) ps 480 1 ⟨1,1,1⟩)
    {n : Nat} (hb : n+1 ∈ fieldExceptions) : n+1 ∈ t.keys := by
  have hfield := (fieldExceptions_iff n).mp hb
  have hn : 0<n := by omega
  have hc := cost_lt hn (graph_bad_implies_bad (by omega) hfield.2.1)
  have hsub : n.primeFactors ⊆ ps.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (hcontains p (factor_bounds hp hc).1 (primeF hp))
  have hz {p : Nat} (h : p ∉ n.primeFactors) : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from h)
  have hpos {p : Nat} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((primeF hp).factorization_pos_of_dvd hn.ne' (dvdF hp)).ne'
  have reduce (f : Nat → Nat → Nat) (h₀ : ∀ q, f q 0=1) :
      (ps.map (fun p => f p (n.factorization p))).prod =
      ∏ p ∈ n.primeFactors,f p (n.factorization p) := by
    rw [← List.prod_toFinset _ hdu,← Finset.prod_subset hsub (fun x _ hx => by rw [hz hx,h₀])]
  have result := visit_sound (leafTest t) ps 480 1 ⟨1,1,1⟩ (fun p => n.factorization p) hsort
    (fun p _ => by
      by_cases hp : p ∈ n.primeFactors
      · simp [budgetFactor,hpos hp,step_ge_one (primeF hp)]
      · simp [budgetFactor,hz hp])
    (fun p hp => by by_cases h : p∈n.primeFactors; exact (factor_bounds h hc).2; simp [hz h])
    (by decide) (by
      simp only [nC1,mul_one,Nat.cast_ofNat]
      rw [← List.prod_toFinset _ hdu, ← Finset.prod_subset hsub (fun x _ hx => by simp [budgetFactor,hz hx])]
      convert hc using 1
      unfold cost; apply prod_congr rfl; intro p hp; simp [budgetFactor,hpos hp]) test
  have hv := reduce (fun p e => p^e) (by simp)
  have hφ := reduce phiPart (by simp [phiPart])
  have hw := reduce (fun _ e => wPart e) (by simp [wPart])
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hv
  have hφ' : (ps.map (fun p => phiPart p (n.factorization p))).prod = n.totient := by
    rw [hφ,Nat.totient_eq_prod_factorization hn.ne',Nat.prod_factorization_eq_prod_primeFactors]
    apply prod_congr rfl; intro p hp; simp [phiPart,hpos hp]
  have hw' : (ps.map (fun p => wPart (n.factorization p))).prod = 2^n.primeFactors.card := by
    rw [hw,← Finset.prod_const (s:=n.primeFactors) (b:=2)]
    apply prod_congr rfl; intro p hp; simp [wPart,hpos hp]
  apply leafTest_sound _ hfield
  simpa only [finish,one_mul,hv,hφ',hw'] using result

end SunSieve

open SunSieve
namespace SunSieveLiteral

def gone {α : Sort _} {P : Prop} (hP : P) (hn : ¬ P := by decide) : α := False.elim (hn hP)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b0 : visit (leafTest table) (3::5::rest) 480 1 ⟨1,1,1⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b1 : visit (leafTest table) (3::5::rest) 480 1 ⟨2,1,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b2 : visit (leafTest table) (3::5::rest) 480 2 ⟨4,2,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b3 : visit (leafTest table) (3::5::rest) 480 4 ⟨8,4,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b4 : visit (leafTest table) (3::5::rest) 480 8 ⟨16,8,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b5 : visit (leafTest table) (3::5::rest) 480 16 ⟨32,16,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b6 : visit (leafTest table) (3::5::rest) 480 32 ⟨64,32,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b7 : visit (leafTest table) (3::5::rest) 480 64 ⟨128,64,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b8 : visit (leafTest table) (3::5::rest) 480 128 ⟨256,128,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b9 : visit (leafTest table) (3::5::rest) 480 256 ⟨512,256,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
lemma b : visit (leafTest table) (2::3::5::rest) 480 1 ⟨1,1,1⟩ = true := by
  apply visit_small 2 (by decide)
  intro i hi
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
end SunSieveLiteral

namespace SunSieveLiteral
open SunSieve
lemma coverage {n : Nat} (h : n+1 ∈ fieldExceptions) : n+1 ∈ table.keys :=
  universal_quick_coverage table primes primes_nodup prime_contains primes_sorted b h
end SunSieveLiteral

open SunSieve
namespace SunSieveLiteral
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma keys_eq : table.keys = weave 2439 SunBatchPrime.primeOrders (weave 69 SunBatchExtension.extensionOrders [13]) := by decide +kernel

lemma mem_weave (d : Nat) (xs ys : List Nat) {q : Nat} (hq : q ∈ weave d xs ys) : q ∈ xs ∨ q ∈ ys := by
  induction d generalizing xs ys with
  | zero => simp [weave] at hq
  | succ d ih =>
    cases xs with
    | nil => exact inR hq
    | cons x xs =>
      cases ys with
      | nil => exact inL hq
      | cons y ys =>
        rw [weave] at hq
        split at hq
        · rcases List.mem_cons.mp hq with rfl|h
          · exact inL lMS
          · exact (ih _ _ h).imp_left (lMC _)
        · rcases List.mem_cons.mp hq with rfl|h
          · exact inR lMS
          · exact (ih _ _ h).imp_right (lMC _)

lemma keys_split : ∀ q ∈ table.keys, q ∈ SunBatchPrime.primeOrders ∨ q ∈ SunBatchExtension.extensionOrders ∨ q=13 := by
  intro q h
  rw [keys_eq] at h
  exact (mem_weave _ _ _ h).imp_right fun hx =>
    (mem_weave _ _ _ hx).imp_right List.mem_singleton.mp

lemma fieldOrders {n : Nat} (h : n+1 ∈ SunSieve.fieldExceptions) :
    n+1 ∈ SunBatchPrime.primeOrders ∨ n+1 ∈ SunBatchExtension.extensionOrders ∨ n+1=13 := by
  exact keys_split _ (coverage h)
end SunSieveLiteral

namespace SunFieldGraph
lemma outside_exceptions (F : Type*) [Field F] [Fintype F]
    (hF : fCd F > 7) (hout : fCd F ∉ SunSieve.fieldExceptions) :
    let m := fCd F - 1
    ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m, IsPrimitiveRoot
      ((a i : F) * (a ⟨(i.val + 1) % m, nMT _ (by omega)⟩ : F) - 1) m := by
  classical
  apply SunGraph.conjecture_of_hamiltonian F hF
  have hq : fCd Fˣ + 1 = fCd F := by rw [Fintype.card_units]; omega
  have hb : ⌊budget F⌋₊ = SunSieve.graphM (fCd Fˣ) := by
    unfold budget
    conv_lhs => rw [← hq]
    exact SunSieve.floor_graphM _
  apply hamiltonian F (by omega)
  rw [hb]
  by_contra! bad
  apply hout
  rw [← hq]
  exact (SunSieve.fieldExceptions_iff _).mpr
    ⟨by omega,bad, hq.symm ▸ FiniteField.isPrimePow_card F⟩
end SunFieldGraph

theorem OMA.solution : type_of% @OeisA229232.conjecture_4 := by
  intro F _ _ hF
  classical
  by_cases he : fCd F ∈ SunSieve.fieldExceptions
  · have hq : (fCd F - 1) + 1 = fCd F := by omega
    have h := SunSieveLiteral.fieldOrders (n := fCd F - 1) (hq.symm ▸ he)
    rw [hq] at h
    rcases h with hp | hx | h13
    · exact SunFinish.of_prime_certificate F rfl (SunBatchPrime.primeOrders_good _ hp)
    · obtain ⟨_,a,ha⟩ := SunBatchExtension.extensionOrders_good _ hx F rfl
      exact ⟨a,ha⟩
    · exact SunFinish.thirteen F h13
  · exact SunFieldGraph.outside_exceptions F hF he
