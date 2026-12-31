import FormalConjectures.OEIS.«229232»
import Mathlib

/-! Circular orderings of the nonzero elements of a finite field with primitive adjacent
products shifted by +1. The large-field graph argument follows Xin-Qi Luo and Yue-Feng She
(arXiv:2610.06289). We check concrete cycles or reflection certificates in every remaining
field order. For a prior computational classification including other shifts, see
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
    ‖∑ x ∈ X, ∑ y ∈ Y, χ (x*y+1)‖^2 ≤
      (X.card : ℝ)*((fCd F : ℝ)*Y.card) := by
  classical
  let w (u : F) : ℂ := if -u⁻¹∈Y then χ (-u⁻¹) else 0
  let e : F ≃ F := ⟨fun u => -u⁻¹, fun u => -u⁻¹, by intro u; simp, by intro u; simp⟩
  have row (x : F) : (∑ u : F, w u * χ (x-u)) = ∑ y ∈ Y, χ (x*y+1) := by
    rw [← e.sum_comp (fun u : F => w u * χ (x-u))]
    calc
      _ = ∑ y : F, if y∈Y then χ (x*y+1) else 0 := by
        apply sum_congr rfl; intro y _
        change w (-y⁻¹) * χ (x-(-y⁻¹)) = _
        by_cases hy : y∈Y
        · have hy0 : y ≠ 0 := by rintro rfl; exact hY hy
          simp only [w, inv_neg, inv_inv, neg_neg, if_pos hy,← map_mul]
          congr 1
          rw [sub_neg_eq_add,mul_add,mul_inv_cancel₀ hy0,mul_comm]
        · simp [w,hy]
      _ = _ := by simp
  have mass : (∑ u : F, ‖w u‖^2) = (Y.card : ℝ) := by
    rw [← e.sum_comp (fun u : F => ‖w u‖^2)]
    calc
      _ = ∑ y : F, if y∈Y then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro y _
        change ‖w (-y⁻¹)‖^2 = _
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
    (∑ x ∈ X, ∑ y ∈ Y, (1 : MulChar F ℂ) (x*y+1)) =
      (X.card:ℂ)*Y.card - (X.filter (fun x => -x⁻¹∈Y)).card := by
  classical
  have single (x : F) (hx : x∈X) (y : F) :
      (1 : MulChar F ℂ) (x*y+1) = 1 - (if y= -x⁻¹ then 1 else 0) := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX hx
    by_cases he : y= -x⁻¹
    · subst y; simp [hx0, MulChar.map_zero]
    · have hn : x*y+1 ≠ 0 := by intro h; apply he; field_simp; linear_combination h
      simp [he,MulChar.one_apply,isUnit_iff_ne_zero,hn]
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, (1-(if y= -x⁻¹ then 1 else 0) : ℂ) :=
      sum_congr rfl (fun x hx => sum_congr rfl (fun y _ => single x hx y))
    _ = _ := by simp [sum_sub_distrib, Finset.sum_boole]
end SunCorrelation

namespace SunEdges
open Finset
variable {F : Type*} [Field F] [Fintype F]

noncomputable def hits (n : ℕ) (X Y : Finset F) : ℕ := by
  classical exact ∑ x ∈ X, (Y.filter (fun y => orderOf (x*y+1)=n)).card

/-- Count ordered pairs using a generator-indicator expansion on nonzero elements.
The principal term counts every pair except those with xy=−1. -/
lemma estimate [DecidableEq F] {ι : Type*} (T : Finset ι) (ψ : ι → MulChar F ℂ)
    (c : ℂ) (weight : ι → ℂ) (n : ℕ) (hn : n ≠ 0)
    (nontriv : ∀ i∈T, ψ i ≠ 1)
    (expansion : ∀ z : F, z ≠ 0 →
      (if orderOf z = n then (1:ℂ) else 0) = c + ∑ i ∈ T, weight i * ψ i z)
    (X Y : Finset F) (hX : 0∉X) (hY : 0∉Y) :
    ‖(hits n X Y : ℂ) -
      c*((X.card:ℂ)*Y.card - (X.filter (fun x => -x⁻¹∈Y)).card)‖ ≤
      (∑ i ∈ T, ‖weight i‖) *
        sqR ((X.card:ℝ)*((fCd F:ℝ)*Y.card)) := by
  classical
  have allz (z : F) : (if orderOf z = n then (1:ℂ) else 0) =
      c * (1 : MulChar F ℂ) z + ∑ i ∈ T, weight i * ψ i z := by
    by_cases h : z=0
    · subst z; simp [orderOf_zero,hn.symm,MulChar.map_zero]
    · rw [expansion z h,MulChar.one_apply (isUnit_iff_ne_zero.mpr h),mul_one]
  let s (i : ι) := ∑ x ∈ X, ∑ y ∈ Y, ψ i (x*y+1)
  have count : (hits n X Y : ℂ) =
      ∑ x ∈ X, ∑ y ∈ Y, (if orderOf (x*y+1)=n then 1 else 0) := by
    simp [hits, Finset.sum_boole]
  have ident : (hits n X Y : ℂ) =
      c*((X.card:ℂ)*Y.card-(X.filter (fun x => -x⁻¹∈Y)).card) +
      ∑ i ∈ T, weight i*s i := by
    rw [count,← SunCorrelation.principal X Y hX]
    simp_rw [allz,sumA]
    congr 1
    · simp [mSum]
    · calc
        _ = ∑ x ∈ X, ∑ i ∈ T, ∑ y ∈ Y, weight i * ψ i (x*y+1) := by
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
  let bad := X.filter (fun x => -x⁻¹∈Y)
  let t := sqR ((X.card:ℝ)*Y.card)
  let L := ∑ i∈T, ‖weight i‖
  have hx : bad.card ≤ X.card := card_filter_le ..
  have hy : bad.card ≤ Y.card := card_le_card_of_injOn (fun x : F => -x⁻¹)
    (fun _ ha => (mem_filter.mp ha).2) (neg_injective.comp inv_injective).injOn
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
  Adj x y := x ≠ y ∧ IsPrimitiveRoot ((x : F)*(y : F)+1) (fCd Fˣ)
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
  have notneg (w : T) : (w:F)-1 ≠ 0 := by
    intro he
    have eq : (w:F) = 1 := by linear_combination he
    exact (hroot w).pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) hn (by rw [eq]; ring)
  let f (w : T) : Fˣ := uM ((w:F)-1) (notneg w) / x
  have invert (w : T) : (x:F)*(f w:F)+1 = (w:F) := by
    simp only [f,Units.val_div_eq_div_val,Units.val_mk0]
    field_simp <;> ring
  have inject : InjF f := by
    intro a b eq
    exact Subtype.ext <| (invert a).symm.trans ((congrArg (fun y : Fˣ => (x:F)*(y:F)+1) eq).trans (invert b))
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
        ((a i : F) * (a ⟨(i.val + 1) % m, nMT _ (by omega)⟩ : F) + 1) m := by
  let P (n : ℕ) := ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n, IsPrimitiveRoot
    ((a i : F) * (a ⟨(i.val + 1) % n, nMT _ (by have := i.isLt; omega)⟩ : F) + 1) n
  change P (fCd F - 1)
  rw [← Fintype.card_units]
  obtain ⟨a,ha⟩ := SunHamilton.cycle_index (graph F) (by rw [Fintype.card_units]; omega) hG
  exact ⟨a,fun i => (ha i).2⟩

end SunGraph

/-
Kernel-checkable batch replay for prime field orders, offset +1.

For a prime `q = 2d+1`, a certificate is `(q, A, r, ps)` where `ps` lists the primes dividing `q-1`.
The cycle `1, A, r, A/r, r^2, A/r^2, ...` has neighbour products `A` and `A*r` alternately, so it
suffices that `A` is a non-square, `r` generates the squares, and `A+1`, `A*r+1` are primitive
roots. The checker works on `ℕ` literals only. Primality of `q` follows from Lucas' criterion
applied to `A+1`, whose order is `q-1`.
-/

namespace SunBatchPrime

/-- Alternately traverse the subgroup generated by r and its coset A times that subgroup. -/
def vertex {G : Type*} [CommGroup G] (A r : G) {d : ℕ} (i : Fin (2*d)) : G :=
  if i.val % 2 = 0 then r ^ (i.val / 2) else A / r ^ (i.val / 2)

lemma cycle {F : Type*} [Field F] [Fintype Fˣ] {d : ℕ} (hd : 0 < d)
    (hc : fCd Fˣ = 2*d) (A r : Fˣ) (hr : IsPrimitiveRoot r d)
    (hcoset : ∀ k : ℕ, A ≠ r^k)
    (hA : IsPrimitiveRoot ((A : F) + 1) (2*d))
    (hB : IsPrimitiveRoot (((A*r : Fˣ) : F) + 1) (2*d)) :
    ∃ a : Fin (2*d) ≃ Fˣ, ∀ i : Fin (2*d),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val + 1) % (2*d), nMT _ (by omega)⟩ : F) + 1) (2*d) := by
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
  change IsPrimitiveRoot (((vertex A r i : Fˣ) : F) * ((vertex A r j : Fˣ) : F) + 1) _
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

/- Nat-level arithmetic -/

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
    orderB q (A+1) (q-1) ps &&
    orderB q (A*r+1) (q-1) ps

/-- The conclusion: `q` is prime and the units of `ZMod q` have a cyclic ordering in which
every product of neighbours, plus one, is a primitive root. -/
def Good (q : ℕ) : Prop :=
  q.Prime ∧ ∃ h : 0 < q-1, ∃ a : Fin (q-1) ≃ (ZMod q)ˣ, ∀ i : Fin (q-1),
    IsPrimitiveRoot ((a i : ZMod q) *
      (a ⟨(i.val + 1) % (q-1), nMT _ h⟩ : ZMod q) + 1) (q-1)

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
    have h2 := oA.2 2 Nat.prime_two (by omega)
    simp [h0] at h2
  let A' : (ZMod q)ˣ := uM _ hA0
  let r' : (ZMod q)ˣ := uM _ hr0
  have key : ∀ n, n = 2*d → ∀ h : 0 < n, ∃ a : Fin n ≃ (ZMod q)ˣ, ∀ i : Fin n,
      IsPrimitiveRoot ((a i : ZMod q) *
        (a ⟨(i.val + 1) % n, nMT _ h⟩ : ZMod q) + 1) n := by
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
    · have := isPrimitiveRoot_of (x := ((A + 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oA
      rw [hd] at this
      convert this using 1
      simp [A']
    · have := isPrimitiveRoot_of (x := ((A*r + 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oB
      rw [hd] at this
      convert this using 1
      simp [A', r']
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
  rA1 11 6 3 5,
  (17,5,2,[2]),
  rA1 19 2 6 3,
  rA1 23 10 2 11,
  rA1 29 2 5 7,
  rB1 31 11 18 5,
  rA1 37 14 4 3,
  rA1 41 6 2 5,
  rB1 43 2 9 7,
  rA1 47 10 3 23,
  rA1 53 2 9 13,
  rA1 59 10 3 29,
  rB1 61 6 5 5,
  rB1 67 11 10 11,
  rA2 71 21 6 5 7,
  rA1 73 10 19 3,
  rB1 79 6 31 13,
  rA1 83 5 9 41,
  rA1 89 6 5 11,
  rA1 97 13 3 3,
  rA1 101 2 13 5,
  rB1 103 5 2 17,
  rA1 107 5 4 53,
  rA1 109 10 60 3,
  rA1 113 5 9 7,
  rB1 127 5 9 7,
  rA2 131 22 3 5 13,
  rA1 137 5 9 17,
  rB1 139 2 7 23,
  rA1 149 2 7 37,
  rB1 151 6 10 5,
  rB1 157 5 36 13,
  rA1 163 2 9 3,
  rA1 167 34 2 83,
  rA1 173 2 9 43,
  rA1 179 6 9 89,
  rB1 181 17 4 5,
  rA2 191 21 12 5 19,
  rA1 193 29 65 3,
  rA1 197 2 10 7,
  rB1 199 21 7 11,
  rE1 211 2 20 7,
  rB1 223 5 9 37,
  rA1 227 5 9 113,
  rB1 229 6 5 19,
  rA1 233 5 30 29,
  rA2 239 13 4 7 17,
  rB1 241 13 12 5,
  rA1 251 10 7 5,
  rA1 263 14 2 131,
  rA1 269 2 9 67,
  rB1 271 42 18 5,
  rB1 277 5 22 23,
  rA2 281 11 18 5 7,
  rB1 283 2 23 47,
  rA1 293 2 6 73,
  rB1 307 12 7 17,
  rA2 311 22 5 5 31,
  rB1 313 14 13 13,
  rA1 317 2 6 79,
  rE1 331 2 5 11,
  rB1 337 19 14 7,
  rB1 349 6 29 29,
  rA1 353 12 19 11,
  rB1 367 5 2 61,
  rB1 373 5 37 31,
  rB1 379 2 21 7,
  rB1 397 5 42 11,
  rA1 401 12 7 5,
  rB1 409 21 10 17,
  rA2 419 10 3 11 19,
  rE1 421 13 4 7,
  rA2 431 13 10 5 43,
  rA1 433 14 6 3,
  rB1 439 30 10 73,
  rA2 443 5 4 13 17,
  rA1 449 12 9 7,
  rB1 457 22 38 19,
  rA2 461 2 17 5 23,
  rL1 463 10 4 11,
  rA1 487 5 2 3,
  rA2 491 6 11 5 7,
  rB1 499 10 14 83,
  rA2 521 6 11 5 13,
  rB1 523 20 16 29,
  rB1 541 13 19 5,
  rL1 547 17 34 13,
  rE1 571 2 9 19,
  rA1 577 14 22 3,
  rA2 599 21 2 13 23,
  rB1 601 21 49 5,
  rB1 607 20 11 101,
  rB1 613 5 25 17,
  rA2 617 12 9 7 11,
  rB1 619 10 25 103,
  rE1 631 6 10 7,
  rB1 643 12 22 107,
  rA2 647 10 6 17 19,
  rA2 659 6 11 7 47,
  rE1 661 22 5 11]

def orders0 := certs0.map fstP

lemma good0 : ∀ q ∈ orders0, Good q :=
  checkAll_sound certs0

def certs1 : CertTable := [
  rB1 673 10 6 7,
  rA2 683 5 10 11 31,
  rE1 691 2 6 23,
  rA2 701 2 5 5 7,
  rB1 709 13 35 59,
  rB1 727 19 13 11,
  rB1 733 5 14 61,
  rB1 739 2 9 41,
  rA2 743 13 3 7 53,
  rB1 751 11 16 5,
  rB1 757 5 19 7,
  rA2 761 6 21 5 19,
  rB1 787 12 15 131,
  rB1 811 2 6 5,
  rA2 821 2 5 5 41,
  rB1 823 5 15 137,
  rA2 827 5 4 7 59,
  rB1 829 18 4 23,
  rB1 853 5 19 71,
  rC1 859 2 25 13,
  rB1 877 13 25 73,
  rA2 881 14 9 5 11,
  rB1 883 18 10 7,
  rB1 907 2 22 151,
  rO2 911 28 3 7 13,
  rB1 919 6 5 17,
  rB1 937 10 19 13,
  rA2 941 2 9 5 47,
  rA2 947 5 4 11 43,
  rA2 953 5 9 7 17,
  rL1 967 5 34 23,
  rA2 971 10 3 5 97,
  rE1 991 6 53 11,
  rB1 997 6 35 83,
  rB1 1009 33 5 7,
  rA2 1013 2 13 11 23,
  rE1 1021 21 17 17,
  rA2 1031 34 5 5 103,
  rB1 1033 10 24 43,
  rB1 1039 21 17 173,
  rE1 1051 12 6 7,
  rA2 1061 2 45 5 53,
  rB1 1063 5 4 59,
  rB1 1069 6 15 89,
  rB1 1087 11 4 181,
  rA2 1091 17 7 5 109,
  rL1 1093 14 40 13,
  rA2 1103 10 3 19 29,
  rB1 1117 5 10 31,
  rC1 1123 2 10 17,
  rB1 1129 37 7 47,
  rA2 1151 38 3 5 23,
  rA2 1163 5 14 7 83,
  rE1 1171 11 19 13,
  rA2 1181 12 23 5 59,
  rB1 1201 33 5 5,
  rB1 1213 5 11 101,
  rA2 1223 19 7 13 47,
  rE1 1231 23 2 41,
  rB1 1237 5 4 103,
  rB1 1249 28 54 13,
  rA2 1259 10 3 17 37,
  rA2 1277 2 15 11 29,
  rB1 1279 12 5 71,
  rA2 1289 11 18 7 23,
  rE1 1291 2 7 43,
  rA2 1301 2 19 5 13,
  rL1 1303 5 18 31,
  rE1 1321 34 5 11,
  rD1 1327 5 9 17,
  rA2 1361 6 9 5 17,
  rE1 1381 10 52 23,
  rB1 1399 12 7 233,
  rB1 1423 5 15 79,
  rA2 1427 5 11 23 31,
  rL1 1429 10 13 17,
  rB1 1447 20 2 241,
  rA2 1451 6 3 5 29,
  rB1 1453 31 19 11,
  rE1 1471 6 22 7,
  rA2 1481 11 125 5 37,
  rD1 1483 2 33 19,
  rB1 1489 13 44 31,
  rA2 1499 7 12 7 107,
  rA2 1511 22 5 5 151,
  rE1 1531 21 16 17,
  rB1 1543 5 15 257,
  rB1 1549 13 26 43,
  rA2 1559 37 5 19 41,
  rB1 1567 5 2 29,
  rA2 1571 10 5 5 157,
  rB1 1579 2 6 263,
  rA2 1583 14 2 7 113,
  rL1 1597 32 21 19,
  rA2 1607 10 6 11 73,
  rB1 1609 28 12 67,
  rA2 1613 2 13 13 31,
  rB1 1621 17 37 5,
  rB1 1627 2 34 271,
  rB1 1657 10 18 23]

def orders1 := certs1.map fstP

lemma good1 : ∀ q ∈ orders1, Good q :=
  checkAll_sound certs1

def certs2 : CertTable := [
  rB1 1663 5 21 277,
  rA2 1667 5 4 7 17,
  rB1 1669 6 5 139,
  rB1 1693 6 3 47,
  rB1 1699 2 7 283,
  rA2 1709 2 7 7 61,
  rA2 1721 6 18 5 43,
  rL1 1723 2 37 41,
  rE1 1741 17 65 29,
  rB1 1747 2 23 97,
  rB1 1753 13 12 73,
  rB1 1759 6 11 293,
  rB1 1777 19 3 37,
  rB1 1783 10 7 11,
  rA2 1787 6 3 19 47,
  rB1 1789 13 3 149,
  rB1 1801 38 5 5,
  rA2 1811 40 12 5 181,
  rE1 1831 6 23 61,
  rA2 1847 19 6 13 71,
  rE1 1861 10 31 31,
  rB1 1867 12 6 311,
  rO2 1871 22 16 11 17,
  rB1 1873 29 2 13,
  rA2 1877 11 4 7 67,
  rB1 1879 11 2 313,
  rA2 1901 2 7 5 19,
  rA2 1931 13 3 5 193,
  rL1 1933 14 37 23,
  rE1 1951 41 16 13,
  rA2 1973 2 19 17 29,
  rA2 1979 17 4 23 43,
  rB1 1987 2 6 331,
  rB1 1993 20 24 83,
  rB1 1999 14 9 37,
  rA3 2003 6 10 7 11 13,
  rE1 2011 2 5 67,
  rB1 2017 19 25 7,
  rB1 2029 17 4 13,
  rB1 2053 5 22 19,
  rA2 2069 2 6 11 47,
  rA2 2081 22 8 5 13,
  rB1 2083 2 19 347,
  rA2 2087 13 3 7 149,
  rB1 2089 21 6 29,
  rA2 2111 13 8 5 211,
  rB1 2113 13 3 11,
  rA2 2129 21 28 7 19,
  rE1 2131 14 4 71,
  rB1 2137 30 2 89,
  rA2 2141 2 5 5 107,
  rL1 2143 5 17 17,
  rB1 2161 37 5 5,
  rB1 2179 12 21 11,
  rB1 2203 13 7 367,
  rA2 2213 2 13 7 79,
  rE1 2221 10 4 37,
  rB1 2239 23 10 373,
  rB1 2251 27 20 5,
  rB1 2269 13 36 7,
  rE1 2281 13 6 19,
  rB1 2287 20 7 127,
  rB1 2293 5 25 191,
  rA2 2297 5 13 7 41,
  rI1 2311 27 9 11,
  rA2 2339 6 5 7 167,
  rE1 2341 6 11 13,
  rB2 2347 2 21 17 23,
  rA2 2351 51 10 5 47,
  rE1 2371 2 11 79,
  rB1 2377 19 14 11,
  rO2 2381 2 6 7 17,
  rB1 2383 33 23 397,
  rB1 2389 10 4 199,
  rA2 2411 13 3 5 241,
  rA2 2423 10 2 7 173,
  rL1 2437 5 10 29,
  rA2 2441 11 33 5 61,
  rB1 2467 2 22 137,
  rB1 2473 29 11 103,
  rB1 2503 5 11 139,
  rE1 2521 22 103 7,
  rO2 2531 6 9 11 23,
  rB1 2539 2 42 47,
  rA2 2549 2 7 7 13,
  rE1 2551 30 2 17,
  rB1 2557 5 25 71,
  rO2 2591 28 2 7 37,
  rB1 2617 14 18 109,
  rA2 2621 7 20 5 131,
  rB1 2647 6 2 7,
  rB1 2659 2 16 443,
  rE1 2671 6 5 89,
  rB1 2677 6 13 223,
  rB1 2683 2 16 149,
  rB1 2689 38 6 7,
  rC1 2707 2 9 41,
  rA2 2711 28 5 5 271,
  rB1 2713 10 32 113,
  rB1 2719 12 16 151]

def orders2 := certs2.map fstP

lemma good2 : ∀ q ∈ orders2, Good q :=
  checkAll_sound certs2

def certs3 : CertTable := [
  rI1 2731 2 5 13,
  rA2 2741 2 23 5 137,
  rB1 2749 17 3 229,
  rB1 2767 5 25 461,
  rE1 2791 23 35 31,
  rB1 2797 5 25 233,
  rA2 2801 11 10 5 7,
  rB1 2803 11 6 467,
  rB1 2833 19 39 59,
  rE1 2851 17 13 19,
  rL1 2857 10 24 17,
  rO2 2861 2 30 11 13,
  rD1 2887 5 4 37,
  rA3 2927 10 18 7 11 19,
  rB1 2953 14 22 41,
  rE1 2971 10 17 11,
  rB1 3001 13 10 5,
  rO2 3011 7 3 7 43,
  rB1 3019 10 4 503,
  rC1 3037 20 26 23,
  rA2 3041 6 5 5 19,
  rB1 3049 33 19 127,
  rE1 3061 13 55 17,
  rL1 3067 17 34 73,
  rB1 3079 12 39 19,
  rL1 3109 10 15 37,
  rE1 3121 33 15 13,
  rB2 3163 2 9 17 31,
  rB1 3169 28 2 11,
  rE1 3181 6 49 53,
  rB1 3187 12 16 59,
  rO2 3191 43 7 11 29,
  rB1 3217 39 6 67,
  rO2 3221 14 5 7 23,
  rB1 3229 10 17 269,
  rA2 3251 22 3 5 13,
  rB1 3253 5 4 271,
  rB1 3259 2 36 181,
  rE1 3271 6 5 109,
  rE1 3301 18 35 11,
  rB2 3307 2 10 19 29,
  rB1 3313 10 3 23,
  rL1 3319 14 25 79,
  rE1 3331 2 29 37,
  rB1 3343 6 22 557,
  rE1 3361 33 73 7,
  rB1 3373 18 22 281,
  rE1 3391 11 18 113,
  rC1 3433 28 2 13,
  rB1 3463 5 9 577,
  rB1 3469 22 15 17,
  rC1 3499 10 4 53,
  rE1 3511 6 5 13,
  rB1 3517 5 4 293,
  rB1 3529 51 29 7,
  rE1 3541 6 66 59,
  rB1 3547 2 10 197,
  rB1 3559 29 2 593,
  rI1 3571 2 25 17,
  rB1 3583 5 4 199,
  rB1 3607 6 11 601,
  rL1 3613 14 89 43,
  rE1 3631 30 13 11,
  rB1 3637 14 13 101,
  rB1 3643 2 10 607,
  rB1 3673 10 19 17,
  rE1 3691 18 5 41,
  rL1 3697 29 54 11,
  rB1 3709 29 19 103,
  rB1 3727 10 2 23,
  rB1 3733 5 28 311,
  rL1 3739 22 6 89,
  rB1 3769 22 6 157,
  rB1 3793 19 26 79,
  rL1 3823 5 13 13,
  rB1 3847 5 13 641,
  rO2 3851 7 17 7 11,
  rB1 3853 5 4 107,
  rB2 3877 45 4 17 19,
  rL1 3907 17 4 31,
  rO2 3911 78 5 17 23,
  rB1 3919 11 17 653,
  rE1 3931 2 25 131,
  rB1 3943 5 18 73,
  rB1 3967 5 4 661,
  rB2 4003 2 16 23 29,
  rE1 4021 10 4 67,
  rC1 4027 2 19 61,
  rB1 4051 11 30 5,
  rB1 4057 19 14 13,
  rC1 4093 5 4 31,
  rE1 4111 27 5 137,
  rB1 4129 28 17 43,
  rL1 4159 28 9 11,
  rB1 4177 10 37 29,
  rE1 4201 22 54 7,
  rB2 4219 2 7 19 37,
  rE1 4231 12 16 47,
  rL1 4243 2 16 101,
  rE1 4261 6 49 71]

def orders3 := certs3.map fstP

lemma good3 : ∀ q ∈ orders3, Good q :=
  checkAll_sound certs3

def certs4 : CertTable := [
  rO2 4271 13 24 7 61,
  rL1 4327 5 9 103,
  rB1 4357 17 4 11,
  rO2 4421 2 7 13 17,
  rC1 4423 5 28 67,
  rE1 4441 38 18 37,
  rD1 4447 5 2 19,
  rA3 4523 5 13 7 17 19,
  rE1 4561 22 35 19,
  rE1 4591 47 20 17,
  rD1 4603 2 9 59,
  rI1 4621 13 3 11,
  rE1 4651 2 5 31,
  rL1 4663 5 11 37,
  rO2 4691 6 3 7 67,
  rD1 4759 29 5 61,
  rL1 4789 23 3 19,
  rB1 4801 34 5 5,
  rI1 4831 6 16 23,
  rB1 4861 10 60 5,
  rB2 4903 12 9 19 43,
  rO2 4931 10 3 17 29,
  rE1 4951 6 2 11,
  rL1 4957 5 25 59,
  rL1 4999 6 17 17,
  rE1 5011 13 37 167,
  rE1 5101 10 22 17,
  rB2 5107 11 4 23 37,
  rL1 5167 5 19 41,
  rO2 5171 10 21 11 47,
  rL1 5209 22 5 31,
  rD1 5227 21 4 67,
  rA3 5237 2 6 7 11 17,
  rA3 5279 56 5 7 13 29,
  rE1 5281 28 43 11,
  rB2 5407 5 4 17 53,
  rC1 5413 5 19 41,
  rL1 5419 2 9 43,
  rE1 5431 23 4 181,
  rC1 5479 12 7 83,
  rL1 5503 6 18 131,
  rE1 5521 21 18 23,
  rO2 5531 28 5 7 79,
  rE1 5581 17 45 31,
  rO2 5591 22 8 13 43,
  rE1 5641 34 30 47,
  rB2 5659 11 5 23 41,
  rE1 5701 21 4 19,
  rO2 5741 2 7 7 41,
  rC1 5743 10 4 29,
  rE1 5791 6 2 193,
  rE1 5821 17 5 97,
  rL1 5839 11 23 139,
  rE1 5851 14 25 13,
  rE1 5881 37 46 7,
  rL1 5923 2 37 47,
  rO2 5981 2 47 13 23,
  rM1 6007 5 9 13,
  rB2 6043 11 15 19 53,
  rC1 6073 19 2 23,
  rI1 6091 12 34 29,
  rE1 6121 28 10 17,
  rL1 6133 5 25 73,
  rE1 6151 12 9 41,
  rD1 6163 2 9 79,
  rE1 6211 17 13 23,
  rL1 6217 22 12 37,
  rF1 6271 12 53 19,
  rE1 6301 22 28 7,
  rL1 6343 6 9 151,
  rE1 6361 28 47 53,
  rD1 6397 6 3 41,
  rE1 6421 17 7 107,
  rL1 6427 2 6 17,
  rE1 6451 2 17 43,
  rL1 6469 29 41 11,
  rO2 6491 6 9 11 59,
  rL1 6553 10 7 13,
  rE1 6571 2 7 73,
  rO2 6581 21 7 7 47,
  rL1 6637 5 25 79,
  rE1 6661 10 20 37,
  rL1 6679 6 10 53,
  rE1 6691 2 5 223,
  rD1 6709 6 5 43,
  rC1 6733 6 12 17,
  rL1 6763 2 19 23,
  rE1 6781 6 5 113,
  rO2 6791 21 6 7 97,
  rE1 6841 46 84 19,
  rE1 6871 14 9 229,
  rB2 6883 18 14 31 37,
  rA3 6917 2 10 7 13 19,
  rE1 6961 46 10 29,
  rO2 6971 18 15 17 41,
  rE1 6991 29 2 233,
  rC1 6997 14 33 53,
  rB2 7039 6 37 17 23,
  rB2 7069 6 36 19 31,
  rO2 7151 21 9 11 13]

def orders4 := certs4.map fstP

lemma good4 : ∀ q ∈ orders4, Good q :=
  checkAll_sound certs4

def certs5 : CertTable := [
  rD1 7177 19 6 23,
  rO2 7211 6 5 7 103,
  rB2 7243 2 17 17 71,
  rL1 7309 18 67 29,
  rE1 7321 13 6 61,
  rD1 7333 5 36 47,
  rE1 7351 6 5 7,
  rL1 7393 29 21 11,
  rG1 7411 2 23 19,
  rC1 7459 2 9 113,
  rL1 7477 5 10 89,
  rO2 7481 6 23 11 17,
  rO2 7541 2 28 13 29,
  rB2 7549 6 37 17 37,
  rE1 7561 38 12 7,
  rF1 7591 11 18 23,
  rL1 7603 2 29 181,
  rE1 7621 21 4 127,
  rB2 7639 6 21 19 67,
  rL1 7687 5 2 61,
  rC1 7723 2 9 13,
  rE1 7741 6 69 43,
  rB2 7753 30 6 17 19,
  rC1 7789 6 46 59,
  rB2 7867 2 6 19 23,
  rD1 7879 6 10 101,
  rE1 7951 11 51 53,
  rA3 8009 30 2 7 11 13,
  rE1 8011 37 17 89,
  rC1 8053 6 29 61,
  rB2 8059 2 11 17 79,
  rE1 8161 21 6 17,
  rO2 8171 6 3 19 43,
  rB2 8179 2 6 29 47,
  rI1 8191 30 21 13,
  rE1 8221 6 86 137,
  rD1 8269 17 29 53,
  rE1 8311 23 4 277,
  rL1 8317 5 13 11,
  rB2 8419 2 6 23 61,
  rE1 8431 11 34 281,
  rL1 8443 2 37 67,
  rE1 8461 17 76 47,
  rB2 8467 2 11 17 83,
  rE1 8521 22 21 71,
  rL1 8527 5 18 29,
  rF1 8581 6 36 13,
  rC1 8647 5 2 131,
  rO2 8681 29 45 7 31,
  rE1 8731 2 14 97,
  rL1 8737 30 13 13,
  rO2 8741 2 6 19 23,
  rE1 8761 37 20 73,
  rM1 8779 10 33 19,
  rA3 8807 13 9 7 17 37,
  rE1 8821 32 73 7,
  rL1 8863 5 11 211,
  rA3 8867 14 3 11 13 31,
  rD1 8893 6 25 19,
  rA3 8933 12 17 7 11 29,
  rE1 8941 22 3 149,
  rG1 8971 2 41 23,
  rB2 9007 11 16 19 79,
  rO2 9011 6 11 17 53,
  rC1 9043 2 28 137,
  rD1 9049 21 2 29,
  rE1 9091 2 5 101,
  rB2 9103 5 4 37 41,
  rC1 9109 29 21 23,
  rE1 9151 6 22 61,
  rL1 9157 5 74 109,
  rE1 9181 10 4 17,
  rL1 9199 11 16 73,
  rI1 9241 51 14 11,
  rL2 9283 2 9 13 17,
  rO2 9311 21 2 7 19,
  rB2 9349 23 3 19 41,
  rE1 9391 12 9 313,
  rE1 9421 17 4 157,
  rO2 9431 13 24 23 41,
  rC1 9439 21 37 13,
  rO2 9461 2 13 11 43,
  rB2 9463 5 15 19 83,
  rO2 9491 10 3 13 73,
  rE1 9511 23 36 317,
  rO2 9521 11 18 7 17,
  rB2 9547 2 10 37 43,
  rL1 9619 10 16 229,
  rE1 9631 12 9 107,
  rI1 9661 38 60 23,
  rC1 9769 38 48 37,
  rE1 9781 17 66 163,
  rL1 9787 2 26 233,
  rO2 9791 38 3 11 89,
  rE1 9811 2 17 109,
  rL1 9829 10 92 13,
  rB2 9859 10 4 31 53,
  rI1 9871 6 10 47,
  rE1 9901 18 44 11,
  rD1 9907 2 14 127]

def orders5 := certs5.map fstP

lemma good5 : ∀ q ∈ orders5, Good q :=
  checkAll_sound certs5

def certs6 : CertTable := [
  rE1 9931 14 13 331,
  rO2 9941 10 4 7 71,
  rC1 9967 5 2 151,
  rL1 10039 6 10 239,
  rC1 10099 2 5 17,
  rE1 10111 29 13 337,
  rE1 10141 6 36 13,
  rO2 10151 22 5 7 29,
  rB2 10267 11 4 29 59,
  rO2 10271 34 2 13 79,
  rB2 10303 20 7 17 101,
  rE1 10321 28 19 43,
  rL1 10333 14 23 41,
  rC1 10429 6 5 79,
  rD1 10453 22 25 67,
  rL1 10459 10 6 83,
  rE1 10501 17 23 7,
  rE1 10531 2 5 13,
  rM1 10627 12 6 23,
  rE1 10651 10 21 71,
  rD1 10687 5 4 137,
  rI1 10711 6 72 17,
  rA3 10739 6 9 7 13 59,
  rE1 10771 2 20 359,
  rO2 10781 17 13 7 11,
  rB2 10789 53 5 29 31,
  rE1 10831 6 21 19,
  rL1 10837 5 36 43,
  rA3 10847 10 2 11 17 29,
  rE1 10861 18 26 181,
  rE1 10891 11 45 11,
  rB2 10903 5 9 23 79,
  rA3 10949 2 13 7 17 23,
  rC1 10957 13 44 83,
  rL1 11047 6 15 263,
  rB2 11059 10 5 19 97,
  rE1 11071 6 9 41,
  rB2 11119 11 25 17 109,
  rI1 11131 2 9 53,
  rE1 11161 38 12 31,
  rL1 11173 13 63 19,
  rA3 11243 6 19 7 11 73,
  rL1 11257 34 12 67,
  rC1 11287 5 15 19,
  rL1 11299 2 20 269,
  rG1 11311 22 26 29,
  rB2 11317 6 38 23 41,
  rC1 11353 19 3 43,
  rL1 11383 5 19 271,
  rO2 11411 6 15 7 163,
  rL1 11467 27 6 13,
  rO2 11471 52 7 31 37,
  rE1 11491 2 19 383,
  rB2 11527 5 4 17 113,
  rI1 11551 6 39 11,
  rL1 11593 44 2 23,
  rO2 11621 17 4 7 83,
  rL1 11677 14 7 139,
  rE1 11701 23 7 13,
  rL1 11719 11 2 31,
  rH1 11731 2 7 23,
  rB2 11743 5 9 19 103,
  rD1 11779 2 5 151,
  rE1 11821 29 48 197,
  rO2 11831 42 13 7 13,
  rB2 11833 10 18 17 29,
  rL1 11887 13 17 283,
  rE1 11941 10 45 199,
  rI1 11971 43 30 19,
  rB2 12007 12 11 23 29,
  rB2 12037 34 13 17 59,
  rO2 12041 21 18 7 43,
  rO2 12071 38 2 17 71,
  rF1 12211 2 34 37,
  rE1 12241 13 17 17,
  rC1 12277 5 4 31,
  rE1 12301 18 38 41,
  rC1 12343 6 19 17,
  rA3 12377 5 15 7 13 17,
  rI1 12391 28 62 59,
  rC1 12409 28 15 47,
  rE1 12421 6 42 23,
  rL1 12433 29 69 37,
  rE1 12451 2 11 83,
  rA3 12503 14 6 7 19 47,
  rE1 12511 6 2 139,
  rL1 12517 5 36 149,
  rF1 12541 17 20 19,
  rB2 12547 2 9 17 41,
  rE1 12601 22 3 7,
  rO2 12611 6 9 13 97,
  rO2 12671 28 2 7 181,
  rB2 12703 5 18 29 73,
  rE1 12721 61 7 53,
  rC1 12739 10 4 193,
  rE1 12781 10 75 71,
  rE1 12841 34 33 107,
  rL1 12853 14 11 17,
  rA3 12923 5 4 7 13 71,
  rB2 12973 34 21 23 47]

def orders6 := certs6.map fstP

lemma good6 : ∀ q ∈ orders6, Good q :=
  checkAll_sound certs6

def certs7 : CertTable := [
  rL1 12979 12 26 103,
  rC1 13003 18 17 197,
  rL1 13063 56 22 311,
  rB2 13099 2 26 37 59,
  rL1 13147 2 51 313,
  rB2 13159 11 7 17 43,
  rE1 13171 10 22 439,
  rC1 13267 2 6 67,
  rE1 13291 10 4 443,
  rO2 13331 17 16 31 43,
  rD1 13339 17 13 19,
  rE1 13381 37 17 223,
  rM1 13399 11 5 29,
  rE1 13411 2 11 149,
  rD1 13417 10 69 43,
  rO2 13421 12 17 11 61,
  rE1 13441 66 10 7,
  rA3 13469 2 13 7 13 37,
  rL2 13567 6 2 17 19,
  rE1 13591 6 36 151,
  rC1 13597 5 36 103,
  rB2 13669 6 49 17 67,
  rE1 13681 21 2 19,
  rL1 13693 5 13 163,
  rE1 13711 11 2 457,
  rC1 13729 46 2 13,
  rO2 13781 27 11 13 53,
  rD1 13807 5 26 59,
  rE1 13831 11 20 461,
  rL1 13903 12 11 331,
  rE1 13921 13 6 29,
  rO2 13931 7 4 7 199,
  rD1 13963 2 9 179,
  rE1 14011 17 29 467,
  rL1 14029 13 3 167,
  rI1 14071 6 5 67,
  rL1 14197 33 7 13,
  rE1 14221 22 4 79,
  rE1 14251 2 30 19,
  rI1 14281 38 71 17,
  rM1 14323 11 25 31,
  rE1 14341 6 59 239,
  rC1 14389 22 4 109,
  rO2 14411 10 16 11 131,
  rG1 14431 27 9 37,
  rL1 14449 46 57 43,
  rE1 14461 6 5 241,
  rB2 14479 11 10 19 127,
  rL1 14533 32 17 173,
  rE1 14551 11 16 97,
  rO2 14561 11 8 7 13,
  rO2 14621 2 9 17 43,
  rB2 14629 10 13 23 53,
  rC1 14653 14 53 37,
  rE1 14731 14 29 491,
  rO2 14741 2 43 11 67,
  rB2 14767 5 42 23 107,
  rO2 14771 6 15 7 211,
  rG1 14821 70 11 19,
  rL1 14827 12 16 353,
  rE1 14851 2 14 11,
  rL1 14869 10 4 59,
  rB2 14947 2 15 47 53,
  rO2 14951 61 3 13 23,
  rC1 14983 5 2 227,
  rE1 15031 23 4 167,
  rE1 15061 13 3 251,
  rE1 15091 12 7 503,
  rE1 15121 86 34 7,
  rB2 15199 6 5 17 149,
  rE1 15241 43 29 127,
  rE1 15271 14 5 509,
  rB2 15277 5 49 19 67,
  rL1 15289 22 28 13,
  rC1 15313 19 6 29,
  rB2 15319 23 11 23 37,
  rI1 15331 18 11 73,
  rL1 15373 5 25 61,
  rE1 15391 29 2 19,
  rO2 15401 23 5 7 11,
  rB2 15439 6 5 31 83,
  rE1 15451 2 6 103,
  rF1 15511 11 2 47,
  rI1 15541 13 20 37,
  rL1 15583 23 18 53,
  rE1 15601 34 13 13,
  rB2 15619 12 20 19 137,
  rC1 15643 18 15 79,
  rE1 15661 10 3 29,
  rL1 15667 2 6 373,
  rD1 15679 21 51 67,
  rO2 15731 6 9 11 13,
  rB2 15733 5 13 19 23,
  rB2 15739 10 20 43 61,
  rE1 15901 10 3 53,
  rC1 15907 11 57 241,
  rD1 15913 19 74 17,
  rL1 15919 6 2 379,
  rG1 15991 33 41 41,
  rD1 16069 23 4 103]

def orders7 := certs7.map fstP

lemma good7 : ∀ q ∈ orders7, Good q :=
  checkAll_sound certs7

def certs8 : CertTable := [
  rL1 16087 5 25 383,
  rE1 16111 6 26 179,
  rE1 16141 6 37 269,
  rB2 16183 5 17 29 31,
  rB2 16189 6 12 19 71,
  rE1 16231 12 11 541,
  rL1 16339 2 5 389,
  rC1 16369 13 24 31,
  rI1 16381 10 65 13,
  rE1 16411 2 6 547,
  rO2 16451 6 42 7 47,
  rE1 16561 28 3 23,
  rC1 16567 11 28 251,
  rL1 16633 19 46 11,
  rE1 16651 2 9 37,
  rO2 16661 10 37 7 17,
  rD1 16693 5 19 107,
  rC1 16699 2 5 23,
  rB2 16729 42 3 17 41,
  rE1 16741 10 53 31,
  rL1 16759 12 20 19,
  rF1 16831 11 35 17,
  rL1 16843 2 9 401,
  rO2 16871 34 9 7 241,
  rB2 16879 6 9 29 97,
  rE1 16921 61 5 47,
  rL2 16927 5 57 13 31,
  rC1 16963 2 21 257,
  rE1 16981 10 60 283,
  rB2 16987 2 9 19 149,
  rE1 17011 2 14 7,
  rC1 17029 21 11 43,
  rE1 17041 13 12 71,
  rL1 17053 5 13 29,
  rL1 17137 10 79 17,
  rE1 17191 12 23 191,
  rB2 17203 2 16 47 61,
  rD1 17239 46 5 17,
  rO3 17291 6 12 7 13 19,
  rC1 17293 6 14 131,
  rD1 17317 17 4 37,
  rE1 17341 18 41 17,
  rC1 17359 11 17 263,
  rL1 17389 13 58 23,
  rE1 17401 21 121 29,
  rI1 17431 6 2 83,
  rB2 17443 2 16 17 19,
  rB2 17467 2 21 41 71,
  rF1 17491 2 6 53,
  rB2 17539 2 5 37 79,
  rE1 17551 6 11 13,
  rE1 17581 13 60 293,
  rL1 17599 14 20 419,
  rC1 17623 5 2 89,
  rL1 17683 32 25 421,
  rD1 17707 2 37 227,
  rB2 17749 10 7 17 29,
  rE1 17761 22 37 37,
  rE1 17791 6 9 593,
  rI1 17851 10 14 17,
  rD1 17863 5 13 229,
  rE1 17881 13 97 149,
  rE1 17911 21 4 199,
  rB2 17923 11 55 29 103,
  rB2 17959 6 2 41 73,
  rE1 17971 2 6 599,
  rL1 17977 19 2 107,
  rB2 18013 14 3 19 79,
  rB2 18043 2 22 31 97,
  rI1 18061 10 52 43,
  rD1 18097 10 3 29,
  rE1 18121 56 11 151,
  rB2 18127 5 15 19 53,
  rO2 18131 6 13 7 37,
  rE1 18181 23 4 101,
  rE1 18211 12 5 607,
  rC1 18217 14 3 23,
  rL1 18229 10 15 31,
  rE1 18301 10 48 61,
  rL1 18313 29 2 109,
  rL1 18397 5 10 73,
  rB2 18427 12 6 37 83,
  rL1 18439 6 5 439,
  rE1 18451 2 5 41,
  rI1 18481 38 5 11,
  rB2 18493 6 37 23 67,
  rE1 18541 28 41 103,
  rB2 18583 5 18 19 163,
  rE1 18661 21 33 311,
  rC1 18679 11 18 283,
  rI1 18691 2 54 89,
  rB2 18787 2 6 31 101,
  rL1 18859 2 5 449,
  rB2 18973 20 25 17 31,
  rE1 19051 2 16 127,
  rL1 19069 13 3 227,
  rE1 19081 33 30 53,
  rF1 19141 6 36 29,
  rB2 19183 5 18 23 139,
  rC1 19207 10 2 97]

def orders8 := certs8.map fstP

lemma good8 : ∀ q ∈ orders8, Good q :=
  checkAll_sound certs8

def certs9 : CertTable := [
  rE1 19231 22 4 641,
  rL1 19237 31 21 229,
  rD1 19267 2 9 19,
  rC1 19273 29 7 73,
  rH1 19381 6 91 19,
  rD1 19423 20 25 83,
  rL1 19447 5 9 463,
  rF1 19471 14 41 59,
  rB2 19483 2 11 17 191,
  rL1 19489 33 18 29,
  rE1 19501 6 29 13,
  rI1 19531 12 21 31,
  rB2 19597 5 25 23 71,
  rB2 19609 61 2 19 43,
  rE1 19681 33 14 41,
  rB2 19687 12 19 17 193,
  rL1 19699 10 21 67,
  rB2 19717 6 31 31 53,
  rE1 19801 13 66 11,
  rD1 19813 5 4 127,
  rE1 19861 10 21 331,
  rM1 19867 2 14 43,
  rG1 19891 2 9 17,
  rL1 19993 29 50 17,
  rE2 20011 14 17 23 29,
  rO3 20021 2 11 7 11 13,
  rD1 20047 11 4 257,
  rE1 20071 14 2 223,
  rE1 20101 17 34 67,
  rB2 20149 30 41 23 73,
  rE1 20161 52 7 7,
  rL1 20287 5 19 23,
  rE1 20341 10 113 113,
  rD1 20359 21 14 29,
  rB2 20407 6 13 19 179,
  rE1 20431 11 14 227,
  rE1 20521 46 3 19,
  rE1 20551 21 10 137,
  rC1 20593 20 25 13,
  rE1 20611 2 7 229,
  rE1 20641 34 52 43,
  rL2 20707 12 21 17 29,
  rE1 20731 2 16 691,
  rL2 20749 46 4 13 19,
  rC1 20857 19 14 79,
  rL1 20959 6 21 499,
  rD1 20983 5 11 269,
  rE1 21001 51 12 7,
  rE1 21031 23 4 701,
  rE1 21061 6 62 13,
  rE1 21121 68 3 11,
  rD1 21139 14 11 271,
  rC1 21187 11 4 107,
  rI1 21211 2 5 101,
  rC2 21319 27 2 17 19,
  rL1 21379 17 16 509,
  rE2 21391 23 16 23 31,
  rE1 21481 34 15 179,
  rC1 21517 6 19 163,
  rD1 21529 33 47 23,
  rL1 21589 31 36 257,
  rC1 21649 42 24 41,
  rE1 21661 6 14 19,
  rL1 21673 38 17 43,
  rE1 21751 6 2 29,
  rL1 21757 5 10 37,
  rL1 21799 6 25 173,
  rI1 21841 22 65 13,
  rE1 21961 58 5 61,
  rE1 21991 6 11 733,
  rD1 21997 6 14 47,
  rE1 22051 2 9 7,
  rL1 22093 5 12 263,
  rF1 22111 11 14 67,
  rE1 22171 17 4 739,
  rE1 22291 2 5 743,
  rL1 22303 5 11 59,
  rE1 22381 18 28 373,
  rF1 22441 73 15 17,
  rE1 22531 10 25 751,
  rD1 22543 5 2 17,
  rC1 22573 5 46 19,
  rG1 22621 30 87 29,
  rL1 22639 11 21 11,
  rE1 22651 2 6 151,
  rE1 22741 6 126 379,
  rL1 22807 5 15 181,
  rE1 22861 22 4 127,
  rE1 22921 33 57 191,
  rG1 23011 27 23 59,
  rL1 23017 19 12 137,
  rL1 23059 2 5 61,
  rE1 23071 21 9 769,
  rE1 23131 2 5 257,
  rL2 23143 33 29 19 29,
  rC1 23167 11 15 13,
  rL1 23227 2 9 79,
  rE1 23251 2 16 31,
  rL1 23269 29 5 277,
  rI1 23311 6 11 37]

def orders9 := certs9.map fstP

lemma good9 : ∀ q ∈ orders9, Good q :=
  checkAll_sound certs9

def certs10 : CertTable := [
  rE2 23371 18 4 19 41,
  rF1 23431 11 5 71,
  rM1 23563 11 56 17,
  rE1 23581 6 5 131,
  rE1 23671 6 5 263,
  rL1 23689 22 60 47,
  rE1 23761 28 5 11,
  rL1 23773 14 7 283,
  rC1 23827 11 90 19,
  rL1 23857 19 25 71,
  rD1 23869 6 67 17,
  rL1 23899 2 16 569,
  rE1 23911 38 34 797,
  rH1 23971 32 65 47,
  rE1 24061 17 3 401,
  rF1 24091 10 5 73,
  rL1 24109 10 74 41,
  rE1 24121 13 29 67,
  rI1 24151 6 21 23,
  rG1 24181 17 132 31,
  rE1 24391 11 19 271,
  rF1 24421 6 49 37,
  rE1 24481 73 30 17,
  rI1 24571 18 57 13,
  rE1 24631 29 5 821,
  rE1 24691 2 11 823,
  rI1 24781 30 63 59,
  rE1 24841 13 10 23,
  rL1 24907 11 77 593,
  rL1 25033 19 7 149,
  rE1 25111 6 10 31,
  rL2 25117 18 23 13 23,
  rE1 25171 2 7 839,
  rE1 25261 6 73 421,
  rE1 25321 43 39 211,
  rI1 25411 10 5 11,
  rE1 25471 30 16 283,
  rL1 25537 10 47 19,
  rE1 25561 33 15 71,
  rL1 25579 10 14 29,
  rI1 25621 10 68 61,
  rF1 25741 17 140 13,
  rE1 25771 2 9 859,
  rE1 25801 33 23 43,
  rL1 25873 46 3 11,
  rE1 25951 27 9 173,
  rE1 25981 10 21 433,
  rI1 26041 51 6 31,
  rL1 26083 22 46 23,
  rE1 26161 46 34 109,
  rL1 26209 76 13 13,
  rE1 26251 38 4 7,
  rE1 26371 2 6 293,
  rE1 26431 11 34 881,
  rE1 26641 28 2 37,
  rE1 26701 21 101 89,
  rE1 26731 2 5 11,
  rE1 26821 13 84 149,
  rE1 26881 22 14 7,
  rH1 27031 11 17 53,
  rF1 27061 6 29 41,
  rI1 27091 11 20 43,
  rE1 27211 17 6 907,
  rE1 27241 38 12 227,
  rM1 27259 10 4 59,
  rE1 27271 37 5 101,
  rE1 27361 58 5 19,
  rE1 27481 28 12 229,
  rE1 27541 18 89 17,
  rE1 27631 6 40 307,
  rG1 27691 2 7 71,
  rE1 27751 11 7 37,
  rL2 27847 5 19 13 17,
  rE1 27901 6 37 31,
  rE1 27961 38 23 233,
  rF1 28051 10 17 17,
  rE1 28081 46 13 13,
  rE1 28111 12 9 937,
  rM1 28183 6 25 61,
  rE1 28201 21 39 47,
  rO3 28211 6 5 7 13 31,
  rE1 28351 11 10 7,
  rL1 28393 22 82 13,
  rE1 28411 11 30 947,
  rE1 28621 28 34 53,
  rF1 28711 6 9 29,
  rI1 28771 18 45 137,
  rC2 28843 19 4 19 23,
  rC2 29173 5 30 13 17,
  rI1 29191 6 39 139,
  rE1 29251 17 51 13,
  rE1 29401 91 15 7,
  rL2 29527 5 25 19 37,
  rL1 29569 52 3 11,
  rH1 29581 32 164 29,
  rI1 29611 2 30 47,
  rG1 29641 28 15 19,
  rE2 29671 11 10 23 43,
  rE1 29761 22 5 31,
  rL2 29947 2 76 23 31]

def orders10 := certs10.map fstP

lemma good10 : ∀ q ∈ orders10, Good q :=
  checkAll_sound certs10

def certs11 : CertTable := [
  rH1 30091 32 67 59,
  rE2 30211 2 29 19 53,
  rE1 30241 94 17 7,
  rI1 30661 17 60 73,
  rL2 30703 5 17 17 43,
  rE1 30781 23 11 19,
  rE1 30871 6 9 7,
  rO3 30941 2 52 7 13 17,
  rE1 31051 10 7 23,
  rI1 31081 51 23 37,
  rL2 31123 2 9 13 19,
  rG1 31981 21 11 41,
  rE2 32191 21 4 29 37,
  rI1 32341 17 41 11,
  rG1 32371 10 19 83,
  rL2 32719 13 4 19 41,
  rM1 32803 19 24 71,
  rI1 32971 10 65 157,
  rG1 33151 42 50 17,
  rI1 33181 17 11 79,
  rF1 33331 2 9 101,
  rI1 33391 12 11 53,
  rE1 33601 73 38 7,
  rI1 33811 22 44 23,
  rG1 33931 32 52 29,
  rH1 34171 2 5 67,
  rI1 34231 12 19 163,
  rO3 34511 42 30 7 17 29,
  rI1 34651 37 21 11,
  rF1 34981 13 36 53,
  rE1 35281 58 10 7,
  rF1 35311 21 17 107,
  rI1 35491 10 21 13,
  rO3 35531 10 25 11 17 19,
  rE2 35671 21 2 29 41,
  rI1 35911 13 119 19,
  rM1 36037 5 25 13,
  rO3 36191 22 9 7 11 47,
  rI1 36541 13 29 29,
  rE2 36571 2 16 23 53,
  rL2 36583 6 17 13 67,
  rL2 36709 10 34 19 23,
  rI1 37171 2 9 59,
  rL2 37507 28 38 19 47,
  rI1 37591 6 18 179,
  rG1 37831 57 19 97,
  rF1 37951 14 2 23,
  rI1 38011 18 11 181,
  (38039,34,3,[2,7,11,13,19]),
  rF1 38281 62 12 29,
  rI1 38431 6 11 61,
  rF1 38611 2 20 13,
  rL2 38767 6 33 13 71,
  rI1 38851 2 81 37,
  rL2 39607 5 9 23 41,
  rM1 39733 5 23 43,
  rI1 39901 53 5 19,
  rI1 40111 11 10 191,
  rE2 40471 12 9 19 71,
  rI1 40531 2 14 193,
  rF1 40591 12 73 41,
  rL2 40699 2 9 17 19,
  rO3 41231 13 4 7 19 31,
  rG1 41341 6 33 53,
  rL2 41413 5 11 17 29,
  rL2 41539 2 9 23 43,
  rE2 41611 10 16 19 73,
  rF1 41911 11 57 127,
  rM1 42043 11 15 13,
  rE2 42181 10 20 19 37,
  rH1 42331 2 5 83,
  rF1 42571 11 14 43,
  rI1 42841 22 6 17,
  rF1 42901 6 36 13,
  rM1 42967 6 2 31,
  rB3 42979 2 9 13 19 29,
  rI1 43051 2 11 41,
  rI1 43261 37 5 103,
  rG1 43291 2 9 37,
  rE2 43711 12 11 31 47,
  rC2 43759 11 10 13 17,
  rJ1 43891 2 73 19,
  rG1 44071 11 10 113,
  rF1 44221 13 3 67,
  rL2 44269 29 3 17 31,
  rH1 44371 12 16 29,
  rL2 44773 5 11 13 41,
  rG1 44851 18 5 23,
  rL2 45319 23 22 13 83,
  rL2 45403 2 6 23 47,
  rF1 45541 21 60 23,
  rB3 45943 5 18 13 19 31,
  rG1 46021 10 107 59,
  rC2 46399 21 4 19 37,
  rK1 46411 2 66 17,
  rM1 46663 11 4 101,
  rO3 46691 7 3 7 23 29,
  rI1 46831 6 10 223,
  rF1 46861 23 36 71,
  rL2 46957 17 21 13 43]

def orders11 := certs11.map fstP

lemma good11 : ∀ q ∈ orders11, Good q :=
  checkAll_sound certs11

def certs12 : CertTable := [
  rC2 47059 2 7 23 31,
  rH1 47431 12 16 31,
  rG1 47581 10 75 61,
  rO3 47741 2 148 7 11 31,
  rI1 47881 78 22 19,
  rM1 48049 85 24 13,
  rI1 48091 27 14 229,
  rC2 48247 10 13 17 43,
  rL2 48679 6 2 19 61,
  rC2 48907 11 4 13 19,
  rM1 48973 5 21 53,
  rE2 48991 12 22 23 71,
  rF1 49171 14 22 149,
  rO3 49211 6 3 7 19 37,
  rL2 49477 14 19 19 31,
  rG1 49531 10 20 127,
  rF1 49831 11 2 151,
  rL2 49939 17 36 29 41,
  rO3 50051 6 3 7 11 13,
  rG1 50311 14 5 43,
  rM1 50359 6 9 109,
  rI1 50821 30 176 11,
  rE2 51061 6 65 23 37,
  rF1 51151 11 18 31,
  rL2 51199 11 18 23 53,
  rI1 51241 67 40 61,
  rM1 51283 11 4 37,
  rF1 51481 37 18 13,
  rH1 51511 11 19 101,
  rC2 51613 31 19 17 23,
  rK1 51871 6 53 19,
  rB3 52027 17 10 13 23 29,
  rI1 52081 57 3 31,
  rI1 52291 27 6 83,
  rO3 52361 42 10 7 11 17,
  rI1 52711 34 26 251,
  rL2 52837 13 26 17 37,
  rL2 52963 2 19 13 97,
  rC2 53197 54 41 13 31,
  rI1 53551 6 9 17,
  rM1 53593 19 2 29,
  rF1 53791 21 4 163,
  rC2 53923 18 14 19 43,
  rF1 54121 51 18 41,
  rI1 54181 33 4 43,
  rB3 54367 20 7 13 17 41,
  rM1 54517 14 25 59,
  rI1 54601 67 30 13,
  rM1 54979 2 21 17,
  rI1 55021 10 3 131,
  rL2 55147 18 10 13 101,
  rE2 55291 10 39 19 97,
  rG1 55381 10 48 71,
  rI1 55441 37 5 11,
  rO3 55511 21 2 7 13 61,
  rO3 55931 29 3 7 17 47,
  rL2 55987 2 47 31 43,
  rF1 56101 6 99 17,
  rC2 56167 5 14 23 37,
  rL2 56239 14 42 13 103,
  rF1 56431 6 9 19,
  rH1 56611 27 59 37,
  rL2 56659 2 5 19 71,
  rE2 56731 2 5 31 61,
  rM1 56827 2 21 41,
  rI1 56911 6 31 271,
  rG1 56941 29 3 73,
  rO3 57191 28 12 7 19 43,
  rE2 57271 11 17 23 83,
  rI1 57331 2 20 13,
  rC2 57487 5 14 13 67,
  rE2 57571 12 17 19 101,
  rI1 57751 6 31 11,
  rG1 58111 11 16 149,
  rI1 58171 2 5 277,
  rF1 58411 11 6 59,
  rL2 58549 10 74 17 41,
  rO3 58631 37 5 11 13 41,
  rE2 58711 6 5 19 103,
  rF1 58741 17 3 89,
  (58787,5,4,[2,7,13,17,19]),
  rE2 58831 21 43 37 53,
  rI1 59011 18 5 281,
  rL2 59053 14 28 19 37,
  rI1 59221 17 3 47,
  rL2 59263 5 17 17 83,
  rG1 59281 21 34 19,
  rE2 59341 17 13 23 43,
  rC2 59467 2 22 17 53,
  rG1 59671 38 17 17,
  rI1 60271 6 29 41,
  rL2 60607 5 9 13 37,
  rO3 60611 10 7 11 19 29,
  rE2 60631 14 18 43 47,
  rB3 60763 2 37 13 19 41,
  rI1 60901 22 36 29,
  rC2 60919 11 7 13 71,
  rF1 61051 2 17 37,
  rG1 61231 6 23 157,
  rF1 61381 6 14 31]

def orders12 := certs12.map fstP

lemma good12 : ∀ q ∈ orders12, Good q :=
  checkAll_sound certs12

def certs13 : CertTable := [
  rM1 61909 17 48 67,
  rG1 62011 14 25 53,
  rL2 62119 6 11 17 29,
  rE2 62131 10 5 19 109,
  rE2 62311 6 2 31 67,
  rB3 62323 22 15 13 17 47,
  rI1 62581 10 28 149,
  rF1 62701 13 78 19,
  rH1 62731 10 23 41,
  rK1 62791 14 13 23,
  rF1 63031 12 23 191,
  rI1 63211 10 21 43,
  rH1 63241 21 13 31,
  rL2 63337 10 72 13 29,
  rI1 63421 10 46 151,
  rC2 63493 5 4 13 37,
  rF1 63691 14 7 193,
  rB3 63727 5 30 13 19 43,
  rI1 63841 51 42 19,
  rO3 64091 10 20 13 17 29,
  rE2 64171 27 5 23 31,
  rE2 64381 38 5 29 37,
  rI1 64891 22 45 103,
  rF1 65011 10 59 197,
  rI1 65101 23 113 31,
  rL2 65437 5 65 19 41,
  rI1 65521 73 21 13,
  rE2 65551 12 5 19 23,
  rI1 65731 32 13 313,
  rM1 66067 2 34 13,
  rO3 66221 2 28 7 11 43,
  rG1 66301 22 39 17,
  rI1 66361 37 20 79,
  rL2 66403 2 16 17 31,
  rO3 66431 34 9 7 13 73,
  rC2 66463 11 2 19 53,
  rI1 66571 22 36 317,
  rE2 66931 2 26 23 97,
  rO3 67211 6 16 11 13 47,
  rE2 67261 10 19 19 59,
  rI1 67411 2 73 107,
  rM1 67453 5 10 73,
  rF1 67651 10 13 41,
  rC2 67783 5 18 13 79,
  rE2 67891 2 7 31 73,
  rF1 68311 11 66 23,
  rE2 68371 27 11 43 53,
  rC2 68443 28 17 17 61,
  rO3 68531 6 17 7 11 89,
  rE2 68821 18 13 31 37,
  rI1 68881 52 21 41,
  rG1 69031 14 9 59,
  rO3 69191 52 5 11 17 37,
  rL2 69259 12 26 17 97,
  rL2 69427 2 9 19 29,
  rE2 69691 12 25 23 101,
  rM1 69763 2 14 151,
  rI1 69931 2 23 37,
  rE2 70111 12 11 19 41,
  rB3 70123 2 22 13 29 31,
  rI1 70141 13 5 167,
  rI1 70351 6 10 67,
  rH1 70381 28 5 23,
  rF1 70621 23 43 107,
  rM1 70687 6 2 17,
  rO3 70841 30 10 7 11 23,
  rH1 70891 2 14 139,
  rF1 70951 11 49 43,
  rI1 70981 17 23 13,
  rL2 71023 5 11 19 89,
  rI1 71191 33 10 113,
  rE2 71341 10 20 29 41,
  rC2 71347 11 4 23 47,
  rL2 71527 19 13 13 131,
  rB3 71707 11 4 17 19 37,
  rG1 71761 43 23 23,
  rI1 71821 10 51 19,
  rF1 71941 23 4 109,
  rM1 72073 29 2 13,
  rE2 72211 2 16 29 83,
  rF1 72271 11 7 73,
  rH1 72421 10 77 71,
  rI1 72661 10 145 173,
  rB3 72727 6 29 17 23 31,
  rC2 72733 6 42 19 29,
  rI1 72871 12 5 347,
  rF2 72931 39 33 13 17,
  rM1 72997 13 77 79,
  rL2 73039 12 22 37 47,
  rE2 73141 6 49 23 53,
  rI1 73291 2 17 349,
  rL2 73417 29 61 19 23,
  rM1 73459 2 5 53,
  rE2 73471 12 18 31 79,
  rH1 73951 23 19 29,
  rL2 74047 19 2 41 43,
  rG1 74101 21 11 19,
  rI1 74131 12 56 353,
  rL2 74257 29 61 13 17,
  rM1 74383 5 17 23]

def orders13 := certs13.map fstP

lemma good13 : ∀ q ∈ orders13, Good q :=
  checkAll_sound certs13

def certs14 : CertTable := [
  rI1 74551 11 43 71,
  rE2 74731 13 16 47 53,
  rI1 74761 38 14 89,
  rE2 74821 10 17 29 43,
  rL2 75013 5 17 19 47,
  rI1 75181 17 4 179,
  rE2 75211 12 36 23 109,
  rM1 75307 2 6 163,
  rI1 75391 27 10 359,
  rF1 75571 2 6 229,
  rB3 75583 6 16 13 17 19,
  rC2 75703 10 25 31 37,
  rH1 75991 12 47 149,
  rB3 76039 23 10 19 23 29,
  rI1 76231 22 69 11,
  rE2 76261 6 68 31 41,
  rI1 76441 86 13 13,
  rF1 76561 46 40 29,
  rI1 76651 2 20 73,
  rL2 76819 12 11 31 59,
  rG1 76831 57 13 197,
  rO3 77141 2 30 7 19 29,
  rE2 77191 11 18 31 83,
  rO3 77351 46 3 7 13 17,
  rC2 77419 10 6 17 23,
  rE2 77431 6 29 29 89,
  rI1 77491 2 9 41,
  rH1 77521 61 3 19,
  rF1 77551 11 2 47,
  rG1 77611 17 11 199,
  rM1 78079 11 17 13,
  rI1 78121 37 15 31,
  rJ1 78541 13 29 17,
  rE2 78691 27 11 43 61,
  rG1 78781 28 31 101,
  rE2 79231 21 7 19 139,
  rL2 79423 5 35 31 61,
  rF1 79531 11 14 241,
  rG1 79561 28 41 17,
  rI1 79801 22 58 19,
  rH1 80071 29 5 157,
  rI1 80221 13 4 191,
  rG1 80341 29 47 103,
  rL2 80599 14 9 19 101,
  rL2 80683 2 6 17 113,
  rL2 80809 57 10 13 37,
  rE2 80911 30 9 29 31,
  rE2 81031 11 20 37 73,
  rO3 81131 6 3 7 19 61,
  rF1 81181 22 3 41,
  rB3 81283 2 9 19 23 31,
  rE2 81421 10 7 23 59,
  rI1 81901 30 22 13,
  rF1 82171 2 26 83,
  rM1 82237 5 75 89,
  rI1 82531 2 17 131,
  rE2 82651 22 4 19 29,
  rM1 82699 2 6 179,
  rG1 83071 14 19 71,
  rL2 83077 13 12 23 43,
  rE2 83221 6 49 19 73,
  rC2 83227 19 13 13 97,
  rH1 83641 55 6 41,
  rI1 83791 6 98 19,
  rE2 84181 6 36 23 61,
  rI1 84211 2 20 401,
  rB3 84319 11 2 13 23 47,
  rE2 84391 12 38 29 97,
  rI1 84421 23 3 67,
  rL2 84589 10 4 19 53,
  rK1 84631 14 10 31,
  rF1 84811 2 30 257,
  rE2 84871 23 9 23 41,
  rM1 85009 37 84 23,
  rG1 85021 6 49 109,
  rG1 85411 2 16 73,
  rM1 85933 5 11 31,
  rE2 86011 27 30 47 61,
  rF1 86131 2 6 29,
  rL2 86269 17 7 13 79,
  rI1 86311 6 52 137,
  rF1 86461 13 3 131,
  rM1 86857 19 14 47,
  rO3 87011 7 4 7 11 113,
  rI1 87151 6 29 83,
  rH1 87211 12 43 19,
  rE2 87421 17 36 31 47,
  rC2 87517 5 4 13 17,
  rE2 87631 11 39 23 127,
  rE2 87691 12 23 37 79,
  rH1 87721 22 21 43,
  rI1 87991 13 36 419,
  rI1 88411 2 5 421,
  rH1 88741 22 5 29,
  rF1 88771 10 21 269,
  rB3 88843 2 16 13 17 67,
  rI1 89041 33 18 53,
  rF1 89431 37 33 271,
  rE2 89491 2 9 19 157,
  rC2 89563 2 9 23 59]

def orders14 := certs14.map fstP

lemma good14 : ∀ q ∈ orders14, Good q :=
  checkAll_sound certs14

def certs15 : CertTable := [
  rE2 89611 2 9 29 103,
  rI1 89671 27 41 61,
  rL2 89839 6 5 23 31,
  rC2 89959 6 9 29 47,
  rH1 90271 11 10 59,
  rB3 90403 2 15 13 19 61,
  rG1 90481 21 24 29,
  rI1 90511 6 18 431,
  rE2 90631 13 16 19 53,
  rL2 90679 23 22 17 127,
  rI1 90931 10 17 433,
  rF1 91081 58 13 23,
  rI1 91141 10 89 31,
  rL2 91183 5 19 13 167,
  rH1 91291 12 53 179,
  rF1 91411 2 6 277,
  rE2 91591 12 5 43 71,
  rO3 91631 21 31 7 11 17,
  rI2 91771 10 20 19 23,
  rC2 91807 10 41 13 107,
  rM1 91939 2 9 199,
  rG1 92041 106 24 59,
  rL2 92107 2 31 17 43,
  rE2 92221 6 109 29 53,
  rH1 92311 6 29 181,
  rI1 92401 102 6 11,
  rG1 92431 11 7 79,
  rE2 92461 6 12 23 67,
  rL2 92569 46 14 19 29,
  rK1 92821 41 11 17,
  rM1 92863 5 18 67,
  rI1 93241 38 6 37,
  rE2 93481 77 68 19 41,
  rC2 93523 17 4 13 109,
  rL2 93703 22 53 23 97,
  rM1 93787 11 6 29,
  rE2 93811 2 19 53 59,
  rI1 93871 23 5 149,
  rL2 93913 10 37 13 43,
  rC2 94117 17 10 23 31,
  rI1 94291 27 11 449,
  rH1 94351 30 14 37,
  rE2 94531 12 25 23 137,
  rE2 94621 10 4 19 83,
  rB3 95083 2 9 13 23 53,
  rI1 95131 34 46 151,
  rE2 95191 12 22 19 167,
  rC2 95239 6 16 13 37,
  rE2 95461 40 55 37 43,
  rF1 95701 23 20 29,
  rE2 95791 30 19 31 103,
  rH1 95881 61 10 47,
  rE2 95911 23 37 23 139,
  rI1 95971 2 30 457,
  rM1 96097 19 23 13,
  rI1 96181 10 31 229,
  rL2 96223 5 13 29 79,
  rG1 96331 10 17 19,
  rC2 96493 20 90 17 43,
  rI1 96601 33 18 23,
  rL2 96643 2 9 13 59,
  rB3 96799 29 7 13 17 73,
  rI1 97021 23 4 11,
  rE2 97171 18 5 41 79,
  rI1 97231 6 22 463,
  rI1 97441 52 10 29,
  rI1 97651 40 5 31,
  rC2 97813 5 12 13 19,
  rI1 97861 22 19 233,
  rE2 98041 69 151 19 43,
  rM1 98407 5 36 71,
  rI1 98491 27 13 67,
  rL2 98533 14 4 17 23,
  rM1 98869 17 39 107,
  rI1 98911 13 23 157,
  rL2 98953 10 18 19 31,
  rB3 99139 2 7 13 31 41,
  rE2 99181 6 5 19 29,
  rC2 99529 34 6 13 29,
  rF1 99661 29 65 151,
  rC2 99859 11 19 17 89,
  rL2 99877 13 29 29 41,
  rI1 99961 122 65 17,
  rF1 99991 11 33 101,
  rI1 100591 14 10 479,
  rG1 100621 21 67 43,
  rE2 100741 30 52 23 73,
  rF1 100981 6 11 17,
  rI1 101221 17 58 241,
  rL2 101347 11 38 19 127,
  rL2 101599 11 2 41 59,
  rI1 101641 37 77 11,
  rE2 102031 12 18 19 179,
  rN1 102103 10 4 17,
  rE2 102121 28 23 23 37,
  rG1 102181 10 41 131,
  rB3 102259 2 9 13 19 23,
  rF1 102301 6 15 31,
  rL2 102397 5 23 23 53,
  rI1 102481 51 30 61]

def orders15 := certs15.map fstP

lemma good15 : ∀ q ∈ orders15, Good q :=
  checkAll_sound certs15

def certs16 : CertTable := [
  rE2 102811 10 6 23 149,
  rC2 102829 21 48 19 41,
  rL2 102859 2 49 31 79,
  rE2 102931 2 28 47 73,
  rE2 103171 18 6 19 181,
  rE2 103231 6 71 31 37,
  rF1 103291 2 20 313,
  rI1 103951 27 10 11,
  rB3 104053 5 36 13 23 29,
  rL2 104119 12 29 37 67,
  rI1 104161 22 10 31,
  rF1 104281 46 38 79,
  rL2 104287 5 97 13 191,
  rE2 104311 6 13 19 61,
  rC2 104347 11 19 17 31,
  rH1 104551 23 39 41,
  rL2 104623 6 11 47 53,
  rC2 104677 20 39 13 61,
  rG1 104911 11 2 269,
  rI1 105211 2 11 167,
  rM1 105337 30 18 19,
  rL2 105379 2 16 13 193,
  rL2 105673 10 17 17 37,
  rG1 105691 2 7 271,
  rJ1 106261 17 23 23,
  rE2 106531 2 20 53 67,
  rF2 106591 6 9 17 19,
  rI1 106681 106 74 127,
  rG1 106861 6 13 137,
  rE2 107071 23 10 43 83,
  rI1 107101 13 26 17,
  rL2 107227 22 44 23 37,
  rF1 107251 2 37 13,
  rL2 107563 28 17 13 197,
  rF1 107581 6 11 163,
  rG1 107641 33 38 23,
  rM1 107647 12 25 233,
  rE2 107671 11 2 37 97,
  rE2 107881 38 18 29 31,
  rI1 107941 13 67 257,
  rE2 107971 2 7 59 61,
  rM1 108109 18 77 13,
  rG1 108421 17 12 139,
  rL2 108529 73 30 17 19,
  rJ1 108571 2 9 47,
  rH1 108631 29 26 71,
  rC2 108967 5 9 13 127,
  rI1 108991 6 17 173,
  rH1 109141 29 4 107,
  rL2 109159 12 40 23 113,
  rI1 109201 67 18 13,
  rE2 109471 42 5 41 89,
  rI1 109621 10 21 29,
  rE2 109741 39 48 31 59,
  rI1 109831 6 18 523,
  rF1 109891 10 4 37,
  rF1 110221 6 31 167,
  rM1 110419 2 19 239,
  rE2 110491 14 5 29 127,
  rE2 110581 23 15 19 97,
  rI1 110881 68 71 11,
  rL2 110923 2 6 19 139,
  rI1 111091 18 26 23,
  rF1 111211 17 22 337,
  rI1 111301 13 63 53,
  rI1 111721 67 15 19,
  rF1 111871 6 45 113,
  rL2 111973 5 28 31 43,
  rE2 112111 23 10 37 101,
  rE2 112291 2 5 19 197,
  rI1 112771 17 51 179,
  rL2 113023 5 9 13 23,
  rE2 113161 86 10 23 41,
  rH1 113731 2 6 223,
  rL2 113989 10 69 23 59,
  rI1 114031 11 10 181,
  rI1 114451 22 5 109,
  rL2 114493 13 44 29 47,
  rE2 114571 22 14 19 67,
  rM1 114577 29 99 31,
  rI1 114661 33 22 13,
  rH1 115771 14 24 227,
  rF1 115831 11 31 13,
  rM1 115963 11 4 251,
  rI1 116131 11 20 79,
  rI1 116341 17 7 277,
  rF1 116491 10 16 353,
  rC2 116689 41 10 13 17,
  rH1 116791 53 14 229,
  rJ1 117811 10 5 17,
  rE2 117991 22 7 19 23,
  rG1 118171 10 19 101,
  rF1 118471 11 10 359,
  rE2 118681 21 45 23 43,
  rL2 118819 2 16 23 41,
  rH1 118831 21 35 233,
  rI1 118861 10 197 283,
  rL2 118903 5 2 19 149,
  rF1 119131 2 9 19,
  rE2 119191 6 11 29 137]

def orders16 := certs16.map fstP

lemma good16 : ∀ q ∈ orders16, Good q :=
  checkAll_sound certs16

def certs17 : CertTable := [
  rE2 119311 11 7 41 97,
  rM1 119659 2 5 37,
  rI1 119701 33 28 19,
  rH1 119851 2 36 47,
  rE2 119971 2 5 31 43,
  rJ1 120121 37 88 13,
  rI1 120331 2 55 191,
  rG1 120511 30 16 103,
  rH1 120871 22 17 79,
  rI1 121171 17 39 577,
  rG1 121291 10 6 311,
  rF1 121441 51 15 23,
  rM1 121507 2 19 263,
  rI1 121591 6 40 193,
  rI1 122011 2 16 83,
  rE2 122131 37 31 23 59,
  rE2 122611 11 25 61 67,
  rF1 122761 37 6 31,
  rF1 123091 10 16 373,
  rL2 123397 14 21 13 113,
  rG1 123631 14 5 317,
  rM1 123817 37 11 67,
  rG1 124021 17 46 53,
  rE2 124231 23 22 41 101,
  rL2 124489 87 28 13 19,
  rI1 124951 12 36 17,
  rE2 125131 2 29 43 97,
  rI1 125371 18 36 199,
  rF1 125731 10 5 127,
  rI1 125791 6 13 599,
  rM1 126127 6 15 13,
  rI1 126211 17 11 601,
  rE2 126271 23 44 23 61,
  rI1 126421 70 28 43,
  rH1 126481 28 33 31,
  rE2 126541 17 5 19 37,
  rI1 126631 12 11 67,
  rE2 126691 2 7 41 103,
  rI1 127051 17 4 11,
  rI1 127261 32 101 101,
  rI1 127681 78 6 19,
  rF1 127711 11 20 43,
  rG1 127921 21 51 41,
  rK1 128311 6 16 47,
  rE2 128341 18 33 23 31,
  rM1 128437 5 184 139,
  rI1 128521 22 30 17,
  rE2 128761 43 20 29 37,
  rI1 128941 32 23 307,
  rI1 129361 52 3 11,
  rE2 129631 12 5 29 149,
  rF1 130021 21 15 197,
  rI1 130201 38 17 31,
  rG1 130261 6 5 167,
  rI1 130411 2 6 23,
  rE2 130531 10 34 19 229,
  rI1 130621 17 20 311,
  rG1 130651 2 29 67,
  rE2 130981 13 3 37 59,
  rF1 131011 11 45 397,
  rI1 131041 46 14 13,
  rH1 131071 51 14 257,
  rE2 131101 17 55 19 23,
  rE2 131371 2 5 29 151,
  rG1 131431 11 26 337,
  rH1 131581 23 36 43,
  rJ1 131671 12 33 19,
  rE2 132241 61 7 19 29,
  rF1 132331 10 22 401,
  rI1 132511 11 31 631,
  rF1 132661 17 37 67,
  rI1 132721 66 30 79,
  rF1 133321 41 182 101,
  rI1 133351 27 26 127,
  rM1 133519 6 10 17,
  rJ1 133981 30 91 29,
  rG1 134161 62 49 43,
  rI1 134191 6 67 71,
  rE2 134851 2 28 29 31,
  rH1 135151 22 81 53,
  rI1 135241 37 46 23,
  rF1 135301 22 55 41,
  rI2 135661 13 29 17 19,
  rG1 135721 34 75 29,
  rG1 136111 29 5 349,
  rI1 136501 41 4 13,
  rF1 136621 66 19 23,
  rI1 136711 14 29 31,
  rF1 136951 11 7 83,
  rI1 137131 2 5 653,
  rH1 137191 12 18 269,
  rI1 137341 29 12 109,
  rF1 137941 6 49 19,
  rN1 138139 18 13 23,
  rI1 138181 10 48 47,
  rG1 138451 2 7 71,
  rG1 138841 37 18 89,
  rI1 139021 17 48 331,
  rF1 139591 6 9 47,
  rI1 139861 10 60 37]

def orders17 := certs17.map fstP

lemma good17 : ∀ q ∈ orders17, Good q :=
  checkAll_sound certs17

def certs18 : CertTable := [
  rF1 139921 13 30 53,
  rI2 140071 59 17 23 29,
  rE2 140221 17 36 19 41,
  rI1 140281 51 61 167,
  rM1 140449 82 5 19,
  rH1 140761 42 18 23,
  rG1 141181 10 37 181,
  rF1 141241 57 18 107,
  rI1 141961 33 142 13,
  rF1 142231 12 41 431,
  rI1 142381 13 4 113,
  rI1 142591 11 38 97,
  rF1 143551 6 29 29,
  rF1 143881 41 2 109,
  rI1 144271 14 57 229,
  rI1 144481 87 18 43,
  rF1 144541 6 3 73,
  rI1 145531 10 29 11,
  rF2 145861 30 15 13 17,
  rI1 146161 51 48 29,
  rF1 146191 11 17 443,
  rF1 146521 38 3 37,
  rI1 146581 18 12 349,
  rG1 147031 11 18 29,
  rI1 147211 2 17 701,
  rG1 148201 61 76 19,
  rI1 148471 22 61 101,
  rI1 148891 2 9 709,
  rI1 149101 10 66 71,
  rF1 149161 34 50 113,
  rI1 149521 52 35 89,
  rI2 149731 17 5 23 31,
  rJ1 150151 11 25 13,
  rI1 150571 10 5 239,
  rI1 150991 14 9 719,
  rF1 151471 22 4 17,
  rI1 152041 33 106 181,
  rI1 152461 17 28 11,
  rI1 152671 6 16 727,
  rI2 153511 6 44 17 43,
  rI1 154981 10 48 41,
  rI1 155191 6 5 739,
  rI1 155821 10 20 53,
  rI1 156241 43 92 31,
  rJ1 157081 58 2 17,
  rI1 157291 17 47 107,
  rK1 158341 50 3 29,
  rI1 158551 6 18 151,
  rF2 158731 10 49 13 37,
  rI1 159811 10 23 761,
  rI1 160231 13 33 109,
  rI1 160441 33 12 191,
  rI1 160651 2 16 17,
  rI1 160861 10 105 383,
  rK1 161071 27 31 59,
  rI1 161911 6 25 257,
  rF2 162691 27 31 17 29,
  rI1 162751 6 5 31,
  rF2 163021 21 36 13 19,
  rI1 163171 2 16 37,
  rJ1 164011 10 34 71,
  rI1 164431 11 42 29,
  rI1 165901 13 3 79,
  rF1 167311 28 5 13,
  rI1 168211 18 25 89,
  rJ1 168631 6 18 73,
  rI2 171571 10 31 19 43,
  rI1 174721 33 70 13,
  rI1 174931 27 4 17,
  rF2 175891 2 5 13 41,
  rI1 176611 18 94 29,
  rI1 178501 13 36 17,
  rJ1 180181 22 39 13,
  rK1 185641 93 34 17,
  rN1 186187 11 16 31,
  rI1 187111 6 19 11,
  rI2 187531 2 5 19 47,
  rI2 188791 6 16 29 31,
  rJ1 189421 18 23 41,
  rG2 192271 56 10 17 29,
  rF2 194371 10 16 19 31,
  rF2 197341 17 117 13 23,
  rI2 198031 6 21 23 41,
  rJ1 200971 10 6 29,
  rK1 202021 32 3 37,
  rI2 207061 18 4 17 29,
  rK1 207481 73 26 19,
  rI2 210631 11 46 17 59,
  rF2 213181 21 44 17 19,
  rJ1 214831 11 10 31,
  rG2 214891 17 5 19 29,
  rI2 217771 10 24 17 61,
  rJ1 219451 2 6 19,
  rJ1 224071 14 10 97,
  rI2 227011 2 31 23 47,
  rF2 227371 10 5 13 53,
  rG2 229711 11 16 19 31,
  rK1 232051 2 17 17,
  rK1 234781 17 31 43,
  rJ1 235621 30 197 17]

def orders18 := certs18.map fstP

lemma good18 : ∀ q ∈ orders18, Good q :=
  checkAll_sound certs18

def certs19 : CertTable := [
  rK1 242971 2 21 89,
  rI2 243391 13 9 19 61,
  rJ1 244861 17 74 53,
  rN1 246247 10 25 41,
  rI2 247381 29 7 19 31,
  rF2 248821 22 75 13 29,
  rJ1 251791 12 16 109,
  rG2 251941 10 31 17 19,
  rF2 258061 6 11 17 23,
  rJ1 261031 11 2 113,
  rK1 264811 2 36 97,
  rJ1 267961 51 31 29,
  rB4 269179 2 5 7 13 17 29,
  rJ1 270271 6 42 13,
  rJ1 272581 29 23 59,
  rG2 274171 18 29 19 37,
  rN1 276277 14 63 23,
  rG2 278071 23 5 23 31,
  rK1 281191 6 19 103,
  rJ1 284131 10 6 41,
  rG2 285091 2 21 17 43,
  rK1 289381 29 58 53,
  rI2 291271 14 83 19 73,
  rF2 291721 28 40 13 17,
  rF2 296011 11 19 13 23,
  rJ1 297991 14 4 43,
  rJ1 300301 40 189 13,
  rG2 304981 6 41 17 23,
  rI2 305971 2 16 31 47,
  rK1 308491 18 47 113,
  rJ1 309541 17 44 67,
  rI2 310591 6 45 17 29,
  rJ1 314161 158 5 17,
  rJ1 316471 27 13 137,
  rK1 316681 33 28 29,
  rI2 317731 2 46 17 89,
  rN1 318319 6 42 53,
  rJ1 318781 17 21 23,
  rJ1 321091 2 49 139,
  rI2 322771 2 6 29 53,
  rK1 324871 6 26 17,
  rJ1 330331 11 54 13,
  rI2 331171 10 6 19 83,
  rI2 332011 11 54 17 31,
  (336491,10,5,[2,5,7,11,19,23]),
  rJ1 337261 37 4 73,
  rI2 339151 6 47 17 19,
  rF2 342211 2 19 17 61,
  rN1 342343 10 21 19,
  rI2 343141 32 12 19 43,
  rK1 346711 14 4 127,
  rI2 347131 10 21 19 29,
  rF2 347821 6 29 17 31,
  rJ1 348811 10 31 151,
  rJ1 351121 67 14 19,
  rG2 351391 29 14 17 53,
  rF2 354091 2 9 29 37,
  rI2 355111 11 31 19 89,
  (355811,7,4,[2,5,7,13,17,23]),
  rF2 356731 2 9 23 47,
  rI2 357421 18 12 23 37,
  rJ1 358051 2 14 31,
  rB4 358531 2 9 5 17 19 37,
  rI2 359311 6 13 29 59,
  rB4 364183 6 9 7 13 23 29,
  rI2 367711 12 9 17 103,
  rG2 367771 2 9 23 41,
  rI2 371071 27 41 19 31,
  rK1 371281 82 14 17,
  rI2 371491 2 11 29 61,
  rF2 373231 11 7 13 29,
  rJ1 376531 11 52 163,
  rI2 377581 10 5 29 31,
  rG2 377911 6 43 17 19,
  rB4 380563 31 21 7 13 17 41,
  rI2 381991 14 21 17 107,
  rB4 383839 14 17 7 13 19 37,
  rJ1 385771 11 25 167,
  rI2 387031 6 2 19 97,
  rB4 389299 10 21 7 13 23 31,
  rJ1 390391 14 13 13,
  rK1 395851 2 9 29,
  rI2 396061 37 52 23 41,
  rF2 398311 11 34 17 71,
  rK1 398581 10 13 73,
  rN1 402403 11 4 67,
  rI2 402991 6 18 19 101,
  rF2 403261 6 23 13 47,
  rG2 404431 30 46 17 61,
  rI2 404671 6 105 41 47,
  rI2 406981 40 7 17 19,
  (410411,7,4,[2,5,7,11,13,41]),
  rI2 410551 6 5 17 23,
  rB4 412567 6 15 7 11 19 47,
  rF2 415141 6 46 17 37,
  rI2 415381 10 20 23 43,
  rB4 416263 5 9 7 11 17 53,
  rK1 417691 41 19 17,
  rG2 418471 6 16 29 37,
  rJ1 420421 17 20 13]

def orders19 := certs19.map fstP

lemma good19 : ∀ q ∈ orders19, Good q :=
  checkAll_sound certs19

def certs20 : CertTable := [
  (424271,21,9,[2,5,7,11,19,29]),
  rN1 426427 2 31 71,
  rI2 426931 32 51 19 107,
  rB4 426973 5 63 7 13 17 23,
  rJ1 427351 6 58 37,
  rJ1 429661 13 36 31,
  rI2 432391 6 2 29 71,
  rF2 432631 21 5 19 23,
  rF2 433291 38 5 13 101,
  rB4 434011 12 17 5 17 23 37,
  rI2 435541 10 22 17 61,
  rI2 436171 2 25 31 67,
  rG2 437191 38 17 19 59,
  rN1 438439 14 4 73,
  rF2 439891 10 52 31 43,
  rF2 440221 6 26 23 29,
  rB4 445741 32 65 5 17 19 23,
  rG2 447331 2 42 31 37,
  rJ1 448141 13 99 97,
  rJ1 450451 11 23 13,
  rK1 453181 50 21 83,
  rI2 454021 30 35 23 47,
  rB4 455431 6 59 5 17 19 47,
  rN1 456457 46 83 19,
  rF2 457711 14 31 19 73,
  rF2 459031 11 45 13 107,
  rG2 459421 10 118 19 31,
  rJ1 459691 2 9 199,
  rI2 460531 2 86 17 43,
  rI2 462841 73 48 19 29,
  rB4 463387 12 17 7 11 17 59,
  rG2 463711 38 5 29 41,
  rJ1 464311 11 46 67,
  rB4 464647 5 18 7 13 23 37,
  rF2 465631 21 17 17 83,
  rF2 467611 2 20 13 109,
  rI2 467671 6 26 17 131,
  rK1 469561 37 28 43,
  rG2 470731 18 31 17 71,
  rJ1 471241 46 12 17,
  rI2 473971 10 34 37 61,
  rI2 474811 2 9 17 19,
  rJ1 478171 2 5 23,
  rK1 483211 10 53 59,
  rG2 483991 6 45 17 73,
  rK1 485941 66 11 89,
  rG2 486331 14 34 29 43,
  rI2 486781 72 7 19 61,
  rB4 486949 13 3 7 11 17 31,
  rI2 487831 12 18 23 101,
  rF2 489061 46 92 13 19,
  rI2 490771 12 20 19 41,
  rF2 493351 21 16 13 23,
  rJ1 494341 57 13 107,
  rI2 494761 78 37 19 31,
  rI2 496231 6 5 17 139,
  rG2 496471 33 18 19 67,
  rI2 497491 12 22 23 103,
  rB4 499423 6 49 7 11 23 47,
  rK1 499591 6 9 61,
  rJ1 501271 11 5 31,
  rK1 502321 57 15 23,
  rK1 505051 27 52 37,
  rI2 506731 11 20 19 127,
  rI2 506941 10 26 17 71,
  rK1 507781 10 46 31,
  rF2 508531 2 33 23 67,
  rJ1 512821 41 60 37,
  rI2 514711 12 45 19 43,
  rN1 516517 14 37 43,
  rI2 516811 2 9 23 107,
  rF2 520411 2 7 19 83,
  rJ1 522061 30 37 113,
  rN1 522523 2 9 29,
  rI2 523741 37 59 29 43,
  rG2 523771 2 9 17 79,
  rJ1 526681 58 71 19,
  rF2 527671 6 10 13 41,
  rJ1 528991 13 4 229,
  rG2 531571 2 7 29 47,
  rB4 532267 18 29 7 19 23 29,
  rI2 532771 33 24 43 59,
  rF2 532951 38 13 17 19,
  rI2 533821 23 5 31 41,
  rI2 534661 10 5 19 67,
  rK1 537811 18 25 197,
  rB4 538357 5 48 7 13 17 29,
  rJ1 540541 18 204 13,
  rB4 541927 6 32 7 11 17 23,
  rG2 543661 10 31 17 41,
  rF2 544171 14 5 17 97,
  rJ1 545161 38 6 59,
  rI2 545791 6 16 23 113,
  rI2 546631 12 17 19 137,
  rG2 547171 2 47 23 61,
  rJ1 547471 6 71 79,
  rB4 547639 14 2 7 13 17 59,
  rB4 549319 6 13 7 11 29 41,
  rI2 550621 29 33 19 23,
  rI2 550831 12 9 43 61]

def orders20 := certs20.map fstP

lemma good20 : ∀ q ∈ orders20, Good q :=
  checkAll_sound certs20

def certs21 : CertTable := [
  rB4 551311 12 5 5 17 23 47,
  rK1 551461 37 21 101,
  rI2 551671 6 25 37 71,
  rJ1 552091 2 81 239,
  rN1 552553 19 34 23,
  rI2 553351 6 5 17 31,
  rF2 553411 2 9 13 43,
  rB4 554269 22 12 11 13 17 19,
  rI2 554611 27 16 19 139,
  rI2 560281 51 31 23 29,
  rI2 560491 2 17 17 157,
  rB4 562021 21 126 5 17 19 29,
  rI2 562591 6 51 19 47,
  rI2 564061 18 39 17 79,
  rK1 565111 27 5 23,
  rI2 567631 27 2 17 53,
  rG2 568231 22 28 31 47,
  rG2 570181 6 43 17 43,
  rI2 572461 23 35 29 47,
  rJ1 572881 57 43 31,
  rB4 573343 5 32 7 11 17 73,
  rF2 573871 6 73 37 47,
  rK1 576031 14 23 211,
  rF2 577831 6 19 17 103,
  rB4 581197 5 33 7 11 17 37,
  rK1 581491 27 4 71,
  rI2 582541 22 21 19 73,
  rB4 584971 22 19 5 17 31 37,
  rG2 585391 14 33 19 79,
  rJ1 586741 18 116 127,
  rK1 586951 14 36 43,
  rF2 587731 2 5 13 137,
  rG2 590071 11 7 17 89,
  rB4 591091 2 9 5 17 19 61,
  rI2 592621 10 43 17 83,
  rI2 594091 11 43 23 41,
  rI2 594511 6 2 19 149,
  rK1 595141 17 39 109,
  rJ1 595981 17 41 43,
  rF2 599611 2 9 23 79,
  rJ1 600601 58 55 13,
  rJ1 605221 18 36 131,
  rN1 606607 5 18 101,
  rJ1 607531 12 5 263,
  rF2 608191 11 2 19 97,
  rN1 612613 5 28 17,
  rI2 614041 22 3 17 43,
  rG2 615031 6 49 19 83,
  rB4 616171 2 7 5 19 23 47,
  rN1 618619 11 33 103,
  rK1 619711 6 23 227,
  rB4 620311 41 4 5 23 29 31,
  rG2 620491 2 19 37 43,
  rF2 622051 10 7 13 29,
  rI2 623071 6 21 23 43,
  rG2 623221 42 15 17 47,
  rF2 624031 6 69 31 61,
  rK1 625171 2 14 229,
  rJ1 626011 17 13 271,
  rF2 626341 17 20 13 73,
  rI2 627271 14 9 29 103,
  rK1 627901 10 4 23,
  rI2 631471 11 20 31 97,
  rJ1 632941 40 100 137,
  rF2 633271 6 2 19 101,
  rF2 633931 2 5 17 113,
  rI2 635461 39 36 17 89,
  rF2 639211 11 28 13 149,
  rG2 640771 14 24 31 53,
  rI2 641131 17 14 43 71,
  rK1 641551 6 21 47,
  rJ1 644491 2 5 31,
  rG2 644671 41 5 19 29,
  rI2 644911 12 9 37 83,
  rK1 647011 27 5 79,
  rF2 647131 10 6 37 53,
  rF2 650761 42 33 17 29,
  rF2 652081 41 141 13 19,
  rF2 652741 6 36 23 43,
  rI2 653311 6 29 17 61,
  rF2 656371 11 14 13 17,
  rI2 656671 11 51 53 59,
  rK1 657931 59 6 241,
  rJ1 658351 6 34 19,
  rJ1 660661 18 63 13,
  rF2 664621 6 115 19 53,
  rI2 668221 18 78 37 43,
  rB4 668611 2 5 5 17 19 23,
  rJ1 669901 30 17 29,
  rI2 671161 92 10 17 47,
  rK1 671581 46 4 41,
  rF2 675511 6 25 23 89,
  rK1 677041 73 18 31,
  rJ1 681451 11 14 59,
  rK1 685231 14 4 251,
  rG2 689131 10 4 19 31,
  rI2 690271 6 5 19 173,
  rI2 691531 11 37 37 89,
  rI2 692581 18 3 17 97,
  rK1 693421 66 19 127]

def orders21 := certs21.map fstP

lemma good21 : ∀ q ∈ orders21, Good q :=
  checkAll_sound certs21

def certs22 : CertTable := [
  rI2 694261 33 68 19 29,
  rF2 695641 57 46 17 31,
  rF2 699271 11 41 13 163,
  rJ1 699931 2 5 101,
  rK1 701611 10 5 257,
  rF2 703561 37 82 13 41,
  rJ1 704551 27 2 61,
  rI2 705181 18 13 23 73,
  rF2 705871 47 4 23 31,
  rK1 707071 6 13 37,
  rI2 710221 10 28 19 89,
  rK1 712531 27 53 29,
  rI2 714841 178 28 23 37,
  rJ1 718411 10 22 311,
  rI2 718621 17 31 29 59,
  rI2 719671 14 4 23 149,
  rF2 721051 11 26 19 23,
  rI2 721141 22 46 17 101,
  rI2 722611 2 14 31 37,
  rJ1 723031 22 16 313,
  rK1 723451 11 17 53,
  rJ1 725341 13 84 157,
  rK1 726181 37 55 19,
  rK1 728911 70 2 89,
  rF2 729301 6 49 13 17,
  rI2 729331 2 87 23 151,
  rI2 731851 27 6 17 41,
  rJ1 732271 6 34 317,
  rF2 733591 11 16 13 19,
  rI2 735421 22 37 17 103,
  rI2 738151 13 16 19 37,
  rI2 740461 10 45 41 43,
  rI2 742981 33 12 29 61,
  rK1 748021 10 38 137,
  rI2 750121 52 71 19 47,
  rJ1 755371 10 25 109,
  rK1 758941 23 66 139,
  rI2 760411 10 19 17 71,
  rK1 761671 11 18 31,
  rI2 763141 39 15 23 79,
  rJ1 764611 2 17 331,
  rK1 767131 39 30 281,
  rI2 767551 6 16 17 43,
  rJ1 769231 11 25 37,
  rK1 772591 6 23 283,
  rI2 774691 2 5 17 31,
  rK1 778051 2 86 19,
  rJ1 787711 13 43 31,
  rK1 788971 22 14 17,
  rJ1 790021 17 76 19,
  rJ1 794641 101 2 43,
  rJ1 796951 11 68 23,
  rK1 797161 142 15 73,
  rK1 799891 10 4 293,
  rJ1 801571 2 5 347,
  rF2 802231 21 2 13 17,
  rK1 808081 22 72 37,
  rI2 813961 58 11 17 19,
  rJ1 815431 6 5 353,
  rK1 816271 6 47 23,
  rJ1 820051 11 41 71,
  rI2 821101 33 20 17 23,
  rJ1 822361 57 54 89,
  rJ1 824671 11 21 17,
  rJ1 840841 46 26 13,
  rJ1 850081 52 84 23,
  rJ1 852391 12 41 41,
  rJ1 857011 11 6 53,
  rJ1 859321 51 56 31,
  rJ2 870871 14 137 13 29,
  rJ2 903211 27 126 17 23,
  rJ2 930931 43 46 13 31,
  rJ1 960961 92 75 13,
  rJ2 1138831 11 16 17 29,
  rE4 1193011 22 16 7 13 19 23,
  rJ2 1231231 14 10 13 41,
  rJ2 1272811 2 31 19 29,
  rJ2 1360591 12 25 19 31,
  rJ2 1381381 89 245 13 23,
  rJ2 1411411 2 134 13 47,
  rJ2 1452991 6 16 17 37,
  rJ2 1492261 22 21 17 19,
  rE4 1504231 22 157 7 13 19 29,
  rJ2 1623931 28 20 19 37,
  rJ2 1647031 11 5 23 31,
  rJ2 1741741 42 67 13 29,
  rJ2 1806421 29 85 17 23,
  rJ2 1831831 14 13 13 61,
  rJ2 1861861 23 108 13 31,
  (1939939,10,4,[2,3,7,11,13,17,19]),
  rE4 1967071 12 16 7 17 19 29,
  rJ2 2012011 10 83 13 67,
  rJ2 2081311 14 9 17 53,
  rE4 2114971 14 82 11 13 17 29,
  rE4 2134861 29 39 7 13 17 23,
  rE4 2181271 43 2 7 13 17 47,
  rE4 2230411 2 9 7 13 19 43,
  rJ2 2238391 6 18 17 19,
  rJ2 2277661 23 15 17 29,
  rJ2 2282281 68 26 13 19]

def orders22 := certs22.map fstP

lemma good22 : ∀ q ∈ orders22, Good q :=
  checkAll_sound certs22

def certs23 : CertTable := [
  rE4 2323231 14 36 7 13 23 37,
  (2348347,2,9,[2,3,7,11,13,17,23]),
  rJ2 2372371 11 30 13 79,
  rE4 2381191 12 45 7 17 23 29,
  rE4 2437891 10 6 7 13 19 47,
  rE4 2459731 2 29 7 13 17 53,
  rJ2 2478631 14 25 29 37,
  rE4 2574391 75 52 7 13 23 41,
  rJ2 2582581 37 76 13 43,
  (2624623,5,57,[2,3,7,11,13,19,23]),
  rJ2 2631091 10 5 17 67,
  rE4 2645371 11 6 7 13 17 19,
  rE4 2661331 2 9 7 19 23 29,
  rJ2 2672671 6 10 13 89,
  rJ2 2677291 28 70 19 61,
  rE4 2691781 57 15 7 13 17 29,
  rE4 2699971 2 16 7 13 23 43,
  rE4 2738191 6 34 7 13 17 59,
  rJ2 2762761 122 6 13 23,
  rE4 2771341 6 49 11 13 17 19,
  rE4 2831011 27 13 7 13 17 61,
  rJ2 2866711 11 46 17 73,
  rE4 2897311 6 21 13 17 19 23,
  rE4 2916691 2 9 7 17 19 43,
  rJ2 2940631 11 2 19 67,
  rJ2 2984521 86 138 17 19,
  rE4 2990131 2 31 11 13 17 41,
  rE4 3038071 6 18 7 17 23 37,
  rE4 3091111 6 5 11 17 19 29,
  rJ2 3102331 12 21 17 79,
  rE4 3109471 6 16 7 13 17 67,
  rE4 3131311 69 41 7 13 31 37,
  rJ2 3134671 11 39 23 59,
  rE4 3164071 11 47 7 13 19 61,
  rE4 3209431 14 4 7 17 29 31,
  rE4 3245971 11 85 7 13 29 41,
  rE4 3295111 23 44 7 13 17 71,
  rE4 3304291 11 16 11 17 19 31,
  rE4 3327871 27 17 7 13 23 53,
  rJ2 3333331 2 21 13 37,
  rE4 3354781 18 62 11 13 17 23,
  rJ2 3365671 6 26 31 47,
  rE4 3366511 6 5 7 17 23 41,
  rJ2 3377221 61 41 17 43,
  rE4 3387931 39 14 7 13 17 73,
  rE4 3404311 14 31 7 13 29 43,
  rJ2 3453451 2 36 13 23,
  rJ2 3483481 93 7 13 29,
  rE4 3530731 22 25 7 17 23 43,
  rJ2 3550471 43 68 29 53,
  rJ2 3559711 6 16 23 67,
  rJ2 3598981 70 3 19 41,
  rJ2 3663661 40 4 13 61,
  rJ2 3675211 27 16 37 43,
  rJ2 3693691 2 17 13 41,
  rJ2 3723721 68 13 13 31,
  rJ2 3730651 27 20 17 19,
  rE4 3805621 10 3 7 13 17 41,
  rJ2 3813811 10 25 13 127,
  rJ2 3818431 6 98 19 29,
  rJ2 3873871 6 5 13 43,
  rJ2 3993991 14 51 13 19,
  rJ2 4024021 22 35 13 67,
  rJ2 4037881 58 96 19 23,
  rJ2 4084081 86 110 13 17,
  rJ3 13123111 11 10 13 19 23,
  rJ3 14804791 11 2 13 17 29,
  rJ3 16546531 27 20 13 19 29,
  rJ3 17160991 14 74 17 19 23,
  rJ3 18888871 6 13 13 17 37]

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

/- The order 13 has no reflection certificate for the offset +1; use an explicit cycle. -/
namespace SunBatchPrime

def nums13 : Fin 12 → ℕ := ![1,5,2,3,9,4,8,12,7,10,11,6]

def next13 (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, nMT _ (by norm_num)⟩

def unit13 (i : Fin 12) : (ZMod 13)ˣ :=
  ZMod.unitOfCoprime (nums13 i) ((by decide : ∀ j : Fin 12, (nums13 j).Coprime 13) i)

def value13 (i : Fin 12) : ZMod 13 := nums13 i * (nums13 (next13 i) : ZMod 13) + 1

lemma good_thirteen : Good 13 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hinj : InjF unit13 := by
    intro i j h
    exact (by decide : ∀ i j : Fin 12, (nums13 i : ZMod 13) = (nums13 j : ZMod 13) → i = j) i j
      (congrArg (fun x : (ZMod 13)ˣ => (x : ZMod 13)) h)
  have hc : fCd (Fin 12) = fCd (ZMod 13)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient]; decide
  refine ⟨ofB unit13
    ((fBI unit13).mpr ⟨hinj, hc⟩), ?_⟩
  intro i
  change IsPrimitiveRoot (value13 i) 12
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · exact (by decide : ∀ j : Fin 12, (value13 j)^12 = 1) i
  · intro l hl hk
    exact (by decide : ∀ j r : Fin 12, 0 < r.val → (value13 j)^r.val ≠ 1) i ⟨l, hk⟩ hl

end SunBatchPrime

namespace SunFinish
def Circle (F : Type*) [Field F] (m : ℕ) : Prop :=
  ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m,
    IsPrimitiveRoot ((a i : F) * (a ⟨(i.val+1)%m,nMT _ (by have := i.isLt; omega)⟩ : F) + 1) m

lemma transport {K F : Type*} [Field K] [Field F] {m : ℕ}
    (e : K ≃+* F) (h : Circle K m) : Circle F m := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.trans (Units.mapEquiv e.toMulEquiv).toEquiv, ?_⟩
  intro i
  change IsPrimitiveRoot (e (a i : K) * e (a _ : K) + 1) m
  simpa using (ha i).map_of_injective e.injective

lemma of_prime_certificate (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hc : fCd F = q) (h : SunBatchPrime.Good q) : Circle F (fCd F-1) := by
  obtain ⟨hq, _, a, ha⟩ := h
  letI : Fact q.Prime := ⟨hq⟩
  rw [hc]
  exact transport (FiniteField.ringEquivOfCardEq ((ZMod.card q).trans hc.symm)) ⟨a,ha⟩

end SunFinish

namespace SunBatchExtension.SunOddReflection

/-- Alternately traverse the subgroup generated by r and its coset A times that subgroup. -/
def vertex {G : Type*} [CommGroup G] (A r : G) {d : ℕ} (i : Fin (2*d)) : G :=
  if i.val % 2 = 0 then r ^ (i.val / 2) else A / r ^ (i.val / 2)

lemma cycle {F : Type*} [Field F] [Fintype Fˣ] {d : ℕ} (hd : 0 < d)
    (hc : fCd Fˣ = 2*d) (A r : Fˣ) (hr : IsPrimitiveRoot r d)
    (hcoset : ∀ k : ℕ, A ≠ r^k)
    (hA : IsPrimitiveRoot ((A : F) + 1) (2*d))
    (hB : IsPrimitiveRoot (((A*r : Fˣ) : F) + 1) (2*d)) :
    ∃ a : Fin (2*d) ≃ Fˣ, ∀ i : Fin (2*d),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val + 1) % (2*d), nMT _ (by omega)⟩ : F) + 1) (2*d) := by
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
  change IsPrimitiveRoot (((vertex A r i : Fˣ) : F) * ((vertex A r j : Fˣ) : F) + 1) _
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

end SunBatchExtension.SunOddReflection

namespace SunBatchExtension.SunOddLength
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
end SunBatchExtension.SunOddLength

namespace SunBatchExtension.SunEvenReflection
open SunOddLength

lemma cycle {F : Type*} [Field F] [CharP F 2] [Fintype Fˣ]
    {h : ℕ} (hh : 0 < h) (hc : fCd Fˣ = 2*h+1)
    (A B : Fˣ) (hr : IsPrimitiveRoot (B/A) (2*h+1))
    (hA : IsPrimitiveRoot ((A : F) + 1) (2*h+1))
    (hB : IsPrimitiveRoot ((B : F) + 1) (2*h+1))
    (hAB : IsPrimitiveRoot (((A*B : Fˣ) : F) + 1) (2*h+1)) :
    ∃ a : Fin (2*h+1) ≃ Fˣ, ∀ i : Fin (2*h+1),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val+1)%(2*h+1),nMT _ (by omega)⟩ : F) + 1) (2*h+1) := by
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
  change IsPrimitiveRoot (((v i : Fˣ) : F)*((v j : Fˣ) : F) + 1) _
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
    change IsPrimitiveRoot (frobenius F 2 ((c : F) + 1)) _
    rwa [map_add, map_one, frobenius_def, ← Units.val_pow_eq_pow_val, hc2]
end SunBatchExtension.SunEvenReflection

/-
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

/- ### Coefficient-list arithmetic -/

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

def addOne (p : ℕ) (l : List ℕ) : List ℕ := addL p l [1]

def oneL (k : ℕ) : List ℕ := 1 :: List.replicate (k-1) 0

def zeroL (k : ℕ) : List ℕ := List.replicate k 0

/-- Canonical form: exactly `k` coefficients, each below `p`. -/
def normB (p k : ℕ) (l : List ℕ) : Bool := (l.length == k) && l.all (fun x => decide (x < p))

def notOneB (p k : ℕ) (l : List ℕ) : Bool := normB p k l && (l != oneL k)

/-- `x` has multiplicative order `n`, tested on the primes in `ps`. -/
def orderB (p k : ℕ) (c x : List ℕ) (n : ℕ) (ps : List ℕ) : Bool :=
  (powL p k c x 64 n == oneL k) &&
    ps.all (fun q => decide (n % q ≠ 0) || notOneB p k (powL p k c x 64 (n/q)))

/- ### Evaluation in a commutative ring of characteristic `p` -/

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

lemma ev_addOne {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0)
    (l : List ℕ) : ev α (addOne p l) = ev α l + 1 := by
  simp [addOne, ev_addL α hp, ev]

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

/- ### Trial-division primality -/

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

/- ### The quotient ring is a field -/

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

/- ### Conclusions -/

/-- The units of `F` have a cyclic ordering of length `n` in which every product of neighbours,
plus one, is a primitive `n`-th root of unity. -/
def Good (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∃ h : 0 < n, ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n,
    IsPrimitiveRoot ((a i : F) * (a ⟨(i.val + 1) % n, nMT _ h⟩ : F) + 1) n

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

lemma not_primitive_one {K : Type*} [Field K] {n : ℕ} (hn : 2 < n) :
    ¬ IsPrimitiveRoot (1 : K) n := fun h => by
  have := nLD (by norm_num) (h.dvd_of_pow_eq_one 2 (by simp))
  omega

/- ### Odd characteristic: reflection certificate -/

/-- `a` is a non-square, `r = b/a` generates the squares, and `a+1`, `b+1` are primitive. -/
def checkOdd (p k : ℕ) (c a r b ps : List ℕ) : Bool :=
  baseB p k c ps && decide ((p^k-1) % 2 = 0) &&
    (mulR p k c a r == b) &&
    notOneB p k (powL p k c a 64 ((p^k-1)/2)) &&
    orderB p k c r ((p^k-1)/2) ps &&
    orderB p k c (addOne p a) (p^k-1) ps &&
    orderB p k c (addOne p b) (p^k-1) ps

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
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck (addOne p a) ps (n := p^k-1)
    (by omega) (by omega) (by omega) hps hA
  haveI := M.finite
  have hone := M.one hp.one_lt hk
  have pA := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hA
  have pB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hB
  have pr := orderB_sound α M.hp M.hc hone (n := d) (by omega) (by omega) hpsd hr
  rw [ev_addOne α M.hp] at pA pB
  have hmul : ev α a * ev α r = ev α b := by rw [← ev_mulR α M.hp M.hc, hab]
  simp only [notOneB, bAT, bne_iff_ne] at hAd
  have hAd' : ev α a ^ d ≠ 1 := fun hx =>
    hAd.2 (hone _ hAd.1 (by rw [ev_powL α M.hp M.hc a 64 d (by omega)]; exact hx))
  have hA0 : ev α a ≠ 0 := by
    intro h0
    rw [h0, zero_add] at pA
    exact not_primitive_one (by omega) pA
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

/- ### Characteristic two: reflection certificate -/

/-- `r = b/a`, and `r`, `a+1`, `b+1`, `ab+1` are all primitive. -/
def checkEven (k : ℕ) (c a r b ps : List ℕ) : Bool :=
  baseB 2 k c ps &&
    (mulR 2 k c a r == b) &&
    orderB 2 k c r (2^k-1) ps &&
    orderB 2 k c (addOne 2 a) (2^k-1) ps &&
    orderB 2 k c (addOne 2 b) (2^k-1) ps &&
    orderB 2 k c (addOne 2 (mulR 2 k c a b)) (2^k-1) ps

lemma checkEven_sound {k : ℕ} {c a r b ps : List ℕ} (h : checkEven k c a r b ps = true) :
    GoodOrder.{u} (2^k) := by
  simp only [checkEven, bAT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hbase, hab⟩, hr⟩, hA⟩, hB⟩, hAB⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨m, hm⟩ : ∃ m, 2^k - 1 = 2*m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have : 0 < 2^j := by positivity
    exact ⟨2^j - 1, by rw [pow_succ]; omega⟩
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck (addOne 2 a) ps (n := 2^k-1)
    (by omega) (by omega) (by omega) hps hA
  haveI := M.finite
  have hone := M.one hp.one_lt hk
  have pA := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hA
  have pB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hB
  have pr := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hr
  have pAB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hAB
  rw [ev_addOne α M.hp] at pA pB pAB
  rw [ev_mulR α M.hp M.hc] at pAB
  have hmul : ev α a * ev α r = ev α b := by rw [← ev_mulR α M.hp M.hc, hab]
  have hA0 : ev α a ≠ 0 := by
    intro h0
    rw [h0, zero_add] at pA
    exact not_primitive_one (by omega) pA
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

/- ### Explicit Hamiltonian cycle -/

/-- `L` lists all nonzero elements once and every cyclic neighbour product plus one is
primitive. -/
def checkCycle (p k : ℕ) (c : List ℕ) (L : List (List ℕ)) (ps : List ℕ) : Bool :=
  baseB p k c ps && (L.length == p^k-1) && L.all (normB p k) && L.all (· != zeroL k) &&
    decide L.Nodup &&
    (List.range (p^k-1)).all (fun i =>
      orderB p k c (addOne p (mulR p k c (L.getD i []) (L.getD ((i+1) % (p^k-1)) [])))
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
  rw [ev_addOne α M.hp, ev_mulR α M.hp M.hc] at this
  exact this

/- ### Batches -/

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
  .odd 3 6 [1,2,0,0,0,0] [2,2,0,0,0,0] [1,0,2,1,2,1] [1,0,1,0,0,0] [2,7,13],
  .odd 41 2 [29,40] [0,1] [25,24] [40,1] [2,3,5,7],
  .odd 59 2 [57,58] [0,1] [52,51] [16,1] [2,3,5,29],
  .odd 83 2 [81,82] [3,1] [23,72] [8,1] [2,3,7,41],
  .odd 113 2 [103,112] [0,1] [90,89] [14,1] [2,3,7,19],
  .odd 149 2 [146,148] [0,1] [146,145] [12,1] [2,3,5,37],
  .odd 239 2 [226,238] [0,1] [70,69] [59,1] [2,3,5,7,17],
  .odd 379 2 [369,378] [16,1] [277,209] [68,1] [2,3,5,7,19],
  .odd 911 2 [874,910] [32,1] [643,185] [66,1] [2,3,5,7,13,19]]

def orders0 : List ℕ := [8,64,256,729,1681,3481,6889,12769,22201,57121,143641,829921]

lemma certs0_ok : checkAll certs0 = true := by decide +kernel

lemma certs0_orders : certs0.map Cert.order = orders0 := by decide +kernel

lemma good0 : ∀ q ∈ orders0, GoodOrder.{u} q :=
  certs0_orders ▸ checkAll_sound certs0_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs1 : List Cert := [
  .odd 3 2 [1,2] [0,1] [1,2] [2,2] [2],
  .odd 3 4 [1,2,0,0] [0,1,0,0] [0,0,1,0] [0,0,0,1] [2,5],
  .odd 17 2 [14,16] [1,2] [16,14] [0,1] [2,3],
  .odd 29 2 [26,28] [7,2] [10,8] [22,2] [2,3,5,7],
  .odd 43 2 [40,42] [1,1] [1,31] [37,1] [2,3,7,11],
  .odd 61 2 [59,60] [0,1] [57,56] [10,1] [2,3,5,31],
  .odd 89 2 [83,88] [52,1] [42,69] [79,1] [2,3,5,11],
  .odd 11 4 [9,10,0,0] [3,3,0,0] [3,7,4,7] [0,9,0,0] [2,3,5,61],
  .odd 151 2 [139,150] [0,1] [50,49] [16,1] [2,3,5,19],
  .odd 281 2 [278,280] [13,1] [237,74] [49,1] [2,3,5,7,47],
  .odd 419 2 [417,418] [0,1] [203,202] [15,1] [2,3,5,7,11,19],
  .odd 1429 2 [1396,1428] [10,1] [176,1092] [20,1] [2,3,5,7,11,13,17]]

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
  .odd 11 2 [4,10] [0,1] [3,2] [8,1] [2,3,5],
  .odd 7 3 [5,4,0] [3,2,0] [1,2,1] [6,2,0] [2,3,19],
  .odd 31 2 [19,30] [8,1] [26,23] [25,1] [2,3,5],
  .odd 13 3 [7,12,0] [6,1,0] [4,9,5] [7,1,0] [2,3,61],
  .even 12 [1,1,0,0,1,0,1,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0,0,0] [0,0,1,0,0,0,0,0,0,0,0,0] [3,5,7,13],
  .odd 101 2 [98,100] [10,1] [63,38] [11,1] [2,3,5,17],
  .odd 5 6 [3,4,0,0,0,0] [0,1,0,0,0,0] [4,1,0,0,0,4] [2,0,1,0,0,0] [2,3,7,31],
  .odd 13 4 [11,12,12,0] [2,1,0,0] [7,3,4,11] [5,2,0,0] [2,3,5,7,17],
  .odd 307 2 [302,306] [0,1] [61,60] [7,1] [2,3,7,11,17],
  .odd 461 2 [459,460] [6,1] [392,14] [19,1] [2,3,5,7,11,23]]

def orders2 : List ℕ := [16,121,343,961,2197,4096,10201,15625,28561,94249,212521]

lemma certs2_ok : checkAll certs2 = true := by decide +kernel

lemma certs2_orders : certs2.map Cert.order = orders2 := by decide +kernel

lemma good2 : ∀ q ∈ orders2, GoodOrder.{u} q :=
  certs2_orders ▸ checkAll_sound certs2_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs3 : List Cert := [
  .cycle 5 2 [3,4] [[1,0],[0,1],[4,2],[4,3],[1,1],[1,3],[4,0],[0,4],[1,2],[2,3],[3,2],[4,4],[3,1],[2,1],[2,0],[0,3],[4,1],[3,3],[3,0],[0,2],[1,4],[2,2],[2,4],[3,4]] [2,3],
  .odd 5 3 [3,2,0] [0,1,0] [2,0,2] [1,1,0] [2,31],
  .odd 19 2 [17,18] [3,1] [6,7] [4,1] [2,3,5],
  .even 10 [1,0,0,1,0,0,0,0,0,0] [1,1,0,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0] [0,1,1,0,0,0,0,0,0,0] [3,11,31],
  .odd 47 2 [34,46] [0,1] [4,3] [8,1] [2,3,23],
  .odd 67 2 [55,66] [27,1] [41,50] [38,1] [2,3,11,17],
  .odd 103 2 [98,102] [0,1] [78,77] [27,1] [2,3,13,17],
  .odd 131 2 [117,130] [0,1] [19,18] [10,1] [2,3,5,11,13],
  .odd 181 2 [163,180] [0,1] [141,140] [14,1] [2,3,5,7,13],
  .odd 311 2 [294,310] [0,1] [257,256] [2,1] [2,3,5,13,31],
  .odd 571 2 [568,570] [9,1] [397,236] [10,1] [2,3,5,11,13,19]]

def orders3 : List ℕ := [25,125,361,1024,2209,4489,10609,17161,32761,96721,326041]

lemma certs3_ok : checkAll certs3 = true := by decide +kernel

lemma certs3_orders : certs3.map Cert.order = orders3 := by decide +kernel

lemma good3 : ∀ q ∈ orders3, GoodOrder.{u} q :=
  certs3_orders ▸ checkAll_sound certs3_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs4 : List Cert := [
  .odd 3 3 [2,1,0] [1,1,0] [1,2,1] [0,1,0] [2,13],
  .odd 13 2 [11,12] [0,1] [1,12] [2,2] [2,3,7],
  .odd 23 2 [16,22] [0,1] [13,12] [8,1] [2,3,11],
  .odd 11 3 [7,10,0] [1,2,0] [4,1,9] [9,2,0] [2,5,7,19],
  .odd 7 4 [2,4,6,0] [4,1,0,0] [4,6,6,2] [6,1,0,0] [2,3,5],
  .odd 71 2 [60,70] [0,1] [52,51] [7,1] [2,3,5,7],
  .odd 109 2 [103,108] [0,1] [34,33] [20,1] [2,3,5,11],
  .odd 137 2 [131,136] [0,1] [114,113] [7,1] [2,3,17,23],
  .odd 211 2 [208,210] [12,1] [77,89] [24,1] [2,3,5,7,53],
  .odd 331 2 [320,330] [0,1] [325,324] [77,1] [2,3,5,11,83],
  .odd 659 2 [649,658] [0,1] [656,655] [40,1] [2,3,5,7,11,47]]

def orders4 : List ℕ := [27,169,529,1331,2401,5041,11881,18769,44521,109561,434281]

lemma certs4_ok : checkAll certs4 = true := by decide +kernel

lemma certs4_orders : certs4.map Cert.order = orders4 := by decide +kernel

lemma good4 : ∀ q ∈ orders4, GoodOrder.{u} q :=
  certs4_orders ▸ checkAll_sound certs4_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs5 : List Cert := [
  .odd 7 2 [4,6] [1,1] [1,3] [6,1] [2,3],
  .odd 3 5 [2,1,0,0,0] [1,1,0,0,0] [1,2,1,2,1] [0,1,0,0,0] [2,11],
  .odd 5 4 [3,3,4,0] [0,1,0,0] [3,3,0,3] [4,2,0,0] [2,3,13],
  .odd 37 2 [32,36] [16,1] [29,8] [17,1] [2,3,19],
  .odd 53 2 [48,52] [0,1] [41,40] [12,1] [2,3,13],
  .odd 79 2 [76,78] [10,1] [20,33] [22,1] [2,3,5,13],
  .odd 23 3 [20,22,0] [1,1,0] [17,15,8] [16,1,0] [2,7,11,79],
  .odd 139 2 [137,138] [0,1] [66,65] [9,1] [2,3,5,7,23],
  .odd 229 2 [223,228] [10,1] [9,50] [19,1] [2,3,5,19,23],
  .odd 349 2 [347,348] [0,1] [346,345] [8,1] [2,3,5,7,29],
  .odd 859 2 [857,858] [0,1] [851,850] [18,1] [2,3,5,11,13,43]]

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
end SunSieveLiteral

open SunSieve
namespace SunSieveLiteral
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
      ((a i : F) * (a ⟨(i.val + 1) % m, nMT _ (by omega)⟩ : F) + 1) m := by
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

theorem OMA.solution : type_of% @OeisA229232.conjecture_5 := by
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
    · exact SunFinish.of_prime_certificate F h13 SunBatchPrime.good_thirteen
  · exact SunFieldGraph.outside_exceptions F hF he
