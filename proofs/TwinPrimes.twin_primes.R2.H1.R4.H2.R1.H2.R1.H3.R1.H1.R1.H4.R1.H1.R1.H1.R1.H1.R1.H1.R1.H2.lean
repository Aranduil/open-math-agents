import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Finite Fejér interpolation on one smooth frequency band. -/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
theorem intervalFourier_eq_geom (A : ℤ) (L : ℕ) (m : ZMod q) :
    intervalFourier q A L m =
      ZMod.stdAddChar (m * (A : ZMod q)) *
        ∑ j ∈ range L, (ZMod.stdAddChar m) ^ j := by
  simp only [intervalFourier, mul_add, AddChar.map_add_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm m (j : ZMod q), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
theorem intervalFourier_norm_mul (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ * ‖ZMod.stdAddChar m - 1‖ ≤ 2 := by
  rw [intervalFourier_eq_geom, norm_mul, stdAddChar_norm, one_mul, ← norm_mul,
    geom_sum_mul]
  calc
    ‖ZMod.stdAddChar m ^ L - 1‖ ≤ ‖ZMod.stdAddChar m ^ L‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_pow, stdAddChar_norm]; norm_num
private theorem sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      2 * s ≤ Real.sin (Real.pi * s) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
      (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact half t h0 ht
  · rw [min_eq_right (by linarith)]
    have h := half (1 - t) (by linarith) (by linarith)
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using h
theorem stdAddChar_sub_one_lower (k : ℕ) (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤
      (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).2 hkR
  have hs := sin_pi_mul_lower ht0 ht1
  have hs0 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    (mul_nonneg (by norm_num) (le_min ht0 (by linarith))).trans hs
  have he : ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((k : ℝ) / q) / 2 =
    Real.pi * ((k : ℝ) / q) by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  have hmin : min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min (k : ℝ) ((q : ℝ) - k) / q := by
    rw [← min_div_div_right hq.le, sub_div, div_self hq.ne']
  rw [hmin] at hs
  have hh := mul_le_mul_of_nonneg_left hs hq.le
  field_simp at hh
  rw [show Real.pi * ((k : ℝ) / q) = (k : ℝ) * Real.pi / q by ring]
  nlinarith
theorem intervalFourier_norm_le_reciprocals (A : ℤ) (L k : ℕ)
    (hk0 : 0 < k) (hkq : k < q) :
    ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqk : (0 : ℝ) < (q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkq)
  have hlow := stdAddChar_sub_one_lower k hkq.le
  have hu := intervalFourier_norm_mul A L (k : ZMod q)
  have hm := mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (intervalFourier q A L (k : ZMod q)))
  have huq := mul_le_mul_of_nonneg_left hu hq.le
  rw [Nat.cast_sub hkq.le]
  by_cases hhalf : (k : ℝ) ≤ (q : ℝ) - k
  · rw [min_eq_left hhalf] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / k := by
      apply (le_div_iff₀ hk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge hhalf)] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / ((q : ℝ) - k) := by
      apply (le_div_iff₀ hqk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_left (by positivity))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1AddThinReferenceReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
variable {c C g d : ℕ} [NeZero c] [NeZero C] {a b k l : ℤ}
theorem char_trivial (A : ℤ) (I : ℕ) (t : ZMod c) :
    ‖intervalFourier c A I t‖ ≤ I := by
  unfold intervalFourier
  refine (norm_sum_le _ _).trans ?_
  have he (x : ZMod c) : ‖ZMod.stdAddChar x‖ = 1 := (ZMod.toCircle x).norm_coe
  simp [he]
theorem char_decay (A : ℤ) (I : ℕ) (t : ZMod c) :
    ‖intervalFourier c A I t‖*t.valMinAbs.natAbs ≤ 2*(c:ℝ) := by
  by_cases ht : t = 0
  · simp [ht]
  let v := t.val
  have hv : 0 < v := Nat.pos_of_ne_zero (fun hz => ht ((ZMod.val_eq_zero t).mp hz))
  have hv' : v < c := ZMod.val_lt t
  have hgeom := intervalFourier_norm_le_reciprocals A I v hv hv'
  rw [show (v:ZMod c) = t from ZMod.natCast_zmod_val t] at hgeom
  have hx : t.valMinAbs.natAbs = min v (c-v) := ZMod.valMinAbs_natAbs_eq_min t
  have h₁ : (t.valMinAbs.natAbs:ℝ) ≤ v := by rw [hx]; exact_mod_cast min_le_left _ _
  have h₂ : (t.valMinAbs.natAbs:ℝ) ≤ (c-v:ℕ) := by rw [hx]; exact_mod_cast min_le_right _ _
  have h₀ : 0 < (t.valMinAbs.natAbs:ℝ) := by rw [hx]; exact_mod_cast lt_min hv (Nat.sub_pos_of_lt hv')
  refine (mul_le_mul_of_nonneg_right (hgeom.trans (mul_le_mul_of_nonneg_left
    (add_le_add (inv_anti₀ h₀ h₁) (inv_anti₀ h₀ h₂)) (Nat.cast_nonneg _))) h₀.le).trans_eq ?_
  field_simp
  ring
end H1Head.Pascadi.Additive
end
end
end
/- H1AddThinSmoothReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c] {K : Finset ℤ} {l : ℤ → ℂ} {f : ℤ}
def poly (K : Finset ℤ) (l : ℤ → ℂ) (z : ZMod c) :=
  ∑ k ∈ K, l k*ZMod.stdAddChar ((k:ZMod c)*z)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def indices (n R : ℕ) := Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)
def coeff (R : ℕ) : ℕ → ℤ → ℂ
  | 0 => fun k => if k = 0 then R else 0
  | n+1 => fun k => (R:ℂ)⁻¹^2 * ∑ i ∈ range R, ∑ j ∈ range R,
      coeff R n (k-((i:ℤ)-j))
theorem indices_iff {n R : ℕ} {k : ℤ} : k ∈ indices n R ↔ k.natAbs ≤ n*R := by
  rw [indices,mem_Icc]
  omega
theorem step_index {n R i j : ℕ} {k : ℤ} (hi : i ∈ range R) (hj : j ∈ range R)
    (hk : k ∈ indices n R) : k+((i:ℤ)-j) ∈ indices (n+1) R := by
  rw [indices,mem_Icc,Nat.succ_mul]
  rw [indices,mem_Icc] at hk
  rw [mem_range] at hi hj
  omega
theorem coeff_support (R n : ℕ) (k : ℤ) (hk : k ∉ indices n R) : coeff R n k = 0 := by
  induction n generalizing k with
  | zero =>
    have h : k ≠ 0 := by simpa [indices] using hk
    simp [coeff,h]
  | succ n ih =>
    rw [coeff]
    refine (congrArg (fun z : ℂ => (R:ℂ)⁻¹^2*z) (sum_eq_zero fun i hi =>
      sum_eq_zero fun j hj => ih _ ?_)).trans (mul_zero _)
    intro h
    exact hk (by simpa only [sub_add_cancel] using step_index hi hj h)
theorem first_coeff (R : ℕ) (hR : 0 < R) (k : ℤ) : ‖coeff R 1 k‖ ≤ 1 := by
  have h : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hsum (i : ℕ) : (∑ j ∈ range R, ‖coeff R 0 (k-((i:ℤ)-j))‖) ≤ R := by
    have he (j : ℕ) : ‖coeff R 0 (k-((i:ℤ)-j))‖ =
        if (j:ℤ) = i-k then (R:ℝ) else 0 := by
      simp only [coeff,show k-((i:ℤ)-j) = 0 ↔ (j:ℤ) = i-k by omega]
      split <;> simp
    simp_rw [he]
    rw [← sum_filter]
    rw [sum_const,nsmul_eq_mul]
    have hc : ((range R).filter (fun j : ℕ => (j:ℤ) = i-k)).card ≤ 1 := by
      refine card_le_one.mpr fun j hj t ht => ?_
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp ht).2
      omega
    exact mul_le_of_le_one_left h.le (by exact_mod_cast hc)
  rw [coeff,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => (norm_sum_le _ _).trans (hsum i))) (by positivity)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
theorem coeff_bound (R : ℕ) (hR : 0 < R) (n : ℕ) (k : ℤ) :
    ‖coeff R (n+1) k‖ ≤ 1 := by
  induction n generalizing k with
  | zero => exact first_coeff R hR k
  | succ n ih =>
    have h : (0:ℝ) < R := Nat.cast_pos.mpr hR
    rw [coeff,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ih _)))
      (by positivity)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]
    field_simp
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c] {i j n R : ℕ}
def char (z : ZMod c) (k : ℤ) := ZMod.stdAddChar ((k:ZMod c)*z)
def mean (R : ℕ) (z : ZMod c) := (R:ℂ)⁻¹*∑ i ∈ range R, char z i
theorem char_add (z : ZMod c) (k l : ℤ) : char z (k+l) = char z k*char z l := by
  rw [char,Int.cast_add,add_mul,AddChar.map_add_eq_mul]; rfl
theorem char_neg (z : ZMod c) (k : ℤ) : char z (-k) = conj (char z k) := by
  have h : ‖char z k‖ = 1 := by rw [char,ZMod.stdAddChar_apply,Circle.norm_coe]
  have he := char_add z (-k) k
  rw [neg_add_cancel,show char z 0 = 1 by simp [char]] at he
  calc
    _ = char z (-k)*(char z k*conj (char z k)) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,mul_one]
    _ = _ := by rw [← mul_assoc,← he,one_mul]
theorem shift_sum (z : ZMod c) (n : ℕ) (hi : i ∈ range R) (hj : j ∈ range R) :
    (∑ k ∈ indices (n+1) R, coeff R n (k-((i:ℤ)-j))*char z k) =
      poly (indices n R) (coeff R n) z*(char z i*conj (char z j)) := by
  let d : ℤ := (i:ℤ)-j
  let T := (indices n R).image (fun k => k+d)
  have ht : T ⊆ indices (n+1) R := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact step_index hi hj hk
  rw [← sum_subset ht (fun k _ h => show coeff R n (k-d)*char z k = 0 from by
    rw [coeff_support _ _ _ (fun h' => h (mem_image.mpr ⟨k-d,h',sub_add_cancel _ _⟩)),zero_mul])]
  unfold T
  rw [sum_image (show Set.InjOn (fun k : ℤ => k+d) ↑(indices n R) from fun _ _ _ _ h => add_right_cancel h),poly,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [add_sub_cancel_right,char_add,show d = (i:ℤ) + -j from sub_eq_add_neg _ _,char_add,char_neg,mul_assoc]
  rfl
theorem poly_step (z : ZMod c) (R n : ℕ) :
    poly (indices (n+1) R) (coeff R (n+1)) z =
      poly (indices n R) (coeff R n) z*(‖mean R z‖^2:ℝ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold poly
  simp only [coeff,mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm]
  have he (i : ℕ) (hi : i ∈ range R) :
      (∑ k ∈ indices (n+1) R, ∑ j ∈ range R,
        coeff R n (k-((i:ℤ)-j))*char z k) =
      ∑ j ∈ range R, poly (indices n R) (coeff R n) z*(char z i*conj (char z j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j hj => shift_sum z n hi hj
  change (R:ℂ)⁻¹^2*(∑ i ∈ range R, ∑ k ∈ indices (n+1) R, ∑ j ∈ range R,
        coeff R n (k-((i:ℤ)-j))*char z k) = _
  rw [sum_congr rfl he]
  simp only [← mul_sum,← sum_mul,mean,map_mul,map_inv₀,map_natCast,map_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [← mul_assoc]
  rw [← sum_mul]
  unfold poly
  ring
theorem poly_value (z : ZMod c) (R n : ℕ) :
    poly (indices n R) (coeff R n) z = (((R:ℝ)*(‖mean R z‖^2)^n:ℝ):ℂ) := by
  induction n with
  | zero => simp [indices,coeff,poly]
  | succ n ih => rw [poly_step,ih,pow_succ _ n,← mul_assoc,← Complex.ofReal_mul]
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {D R n : ℕ} [NeZero D]
def mass (R n : ℕ) (z : ZMod D) := (D:ℝ)⁻¹*((R:ℝ)*(‖mean R z‖^2)^n)
theorem mass_nonneg (R n : ℕ) (z : ZMod D) : 0 ≤ mass R n z := by
  unfold mass
  positivity
theorem mass_poly (R n : ℕ) (z : ZMod D) :
    (mass R n z:ℂ) = (D:ℂ)⁻¹*poly (indices n R) (coeff R n) z := by
  rw [poly_value,mass,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
theorem orthogonal {i k : ℤ} (h : i.natAbs+k.natAbs < D) (hne : i ≠ k) :
    (∑ z : ZMod D, char z i*char z (-k)) = 0 := by
  have hn : ((i-k:ℤ):ZMod D) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have he := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at he
    exact (lt_irrefl D) ((Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) he).trans_lt
      ((Int.natAbs_sub_le i k).trans_lt h))
  simp_rw [← char_add,← sub_eq_add_neg,char]
  simpa only [AddChar.mulShift_apply] using
    (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D hn))
theorem inversion (R n : ℕ) (k : ℤ) (h : n*R+k.natAbs < D) :
    (∑ z : ZMod D, (mass R n z:ℂ)*char z (-k)) = coeff R n k := by
  have he (z : ZMod D) :
      (mass R n z:ℂ)*char z (-k) =
        (D:ℂ)⁻¹*∑ i ∈ indices n R, coeff R n i*(char z i*char z (-k)) := by
    rw [mass_poly,mul_assoc,poly,sum_mul]
    simp only [char,mul_assoc]
  simp_rw [he]
  rw [← mul_sum,sum_comm]
  have hoff (i : ℤ) (hi : i ∈ indices n R) (hne : i ≠ k) :
      (∑ z : ZMod D, coeff R n i*(char z i*char z (-k))) = 0 := by
    rw [← mul_sum,orthogonal ((Nat.add_le_add_right (indices_iff.mp hi) _).trans_lt h) hne,mul_zero]
  by_cases hk : k ∈ indices n R
  · rw [sum_eq_single_of_mem k hk hoff]
    simp only [← char_add,add_neg_cancel,show ∀ z : ZMod D, char z 0 = 1 from fun z => by simp [char],
      mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne D)) _
  · rw [sum_eq_zero (fun i hi => hoff i hi (fun e => hk (e ▸ hi))),mul_zero,coeff_support _ _ _ hk]
theorem mass_sum {R n : ℕ} (hr : 0 < R) (h : (n+1)*R < D) :
    (∑ z : ZMod D, mass R (n+1) z) ≤ 1 := by
  have he := inversion (D := D) R (n+1) 0 (by simpa using h)
  simp only [neg_zero,show ∀ z : ZMod D, char z 0 = 1 from fun z => by simp [char],
    mul_one,← Complex.ofReal_sum] at he
  have hn := congrArg norm he
  rw [Complex.norm_of_nonneg (sum_nonneg fun _ _ => mass_nonneg _ _ _)] at hn
  exact hn.trans_le (coeff_bound R hr n 0)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {D R n : ℕ}
def rank (z : ZMod D) := 1+(z.valMinAbs.natAbs:ℝ)
theorem rank_one (z : ZMod D) : 1 ≤ rank z :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)
variable [NeZero D]
theorem mean_eq (R : ℕ) (z : ZMod D) :
    mean R z = (R:ℂ)⁻¹*intervalFourier D 0 R z := by
  simp only [mean,intervalFourier,char,Int.cast_natCast,Int.cast_zero,zero_add,mul_comm z]
theorem mean_rank (hr : 0 < R) (z : ZMod D) :
    ‖mean R z‖*rank z ≤ 1+2*(D:ℝ)/R := by
  have hr' : 0 < (R:ℝ) := by positivity
  rw [mean_eq,norm_mul,norm_inv,Complex.norm_natCast,rank,mul_add,mul_one,mul_assoc]
  apply add_le_add
  · rw [inv_mul_le_iff₀ hr',mul_one]
    exact char_trivial _ _ _
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (char_decay _ _ _) (by positivity)
theorem weighted_mass (hr : 0 < R) (n j : ℕ) (hj : j ≤ 2*n) (z : ZMod D) :
    mass R (n+1) z*rank z^j ≤ mass R 1 z*(1+2*(D:ℝ)/R)^(2*n) := by
  calc
    _ ≤ mass R (n+1) z*rank z^(2*n) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (rank_one z) hj) (mass_nonneg _ _ _)
    _ = mass R 1 z*(‖mean R z‖*rank z)^(2*n) := by
      simp only [mass,pow_one,pow_succ _ n,mul_pow,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (zero_le_one.trans (rank_one z))) (mean_rank hr z) _)
      (mass_nonneg _ _ _)
theorem moment (hr : 0 < R) (hd : R < D) (n j : ℕ) (hj : j ≤ 2*n) :
    (∑ z : ZMod D, mass R (n+1) z*rank z^j) ≤ (1+2*(D:ℝ)/R)^(2*n) := by
  refine (sum_le_sum fun z _ => weighted_mass hr n j hj z).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity)
    (mass_sum (n := 0) hr (by simpa using hd))
theorem moment_fixed (hr : 0 < R) (hd : R < D) (n j : ℕ) (hj : j ≤ 2*n)
    {M : ℝ} (hm : (D:ℝ) ≤ M*R) :
    (∑ z : ZMod D, mass R (n+1) z*rank z^j) ≤ (1+2*M)^(2*n) := by
  refine (moment hr hd n j hj).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : (0:ℝ) < R)).mpr hm) (by norm_num))
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def width (i : ℕ) := (5/4:ℝ)^i
def ramp (x : ℝ) := Real.smoothTransition (5*x-4)
def ridge (x : ℝ) := ramp x-ramp (x/(5/4))
def bump (x : ℝ) : ℂ := ridge x
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def shelf (W : ℝ) : Finset ℤ :=
  (indices 1 ⌊5/4*W⌋₊).filter fun k : ℤ => (k.natAbs:ℝ)/W ∈ Set.Icc (4/5:ℝ) (5/4)
theorem mem_shelf {W : ℝ} (hw : 0 < W) (k : ℤ) :
    k ∈ shelf W ↔ (k.natAbs:ℝ)/W ∈ Set.Icc (4/5:ℝ) (5/4) := by
  rw [shelf,mem_filter,indices_iff,one_mul]
  exact and_iff_right_of_imp (fun h => Nat.le_floor ((div_le_iff₀ hw).mp h.2))
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def line (K : Finset ℤ) (l A : ℤ → ℂ) := ∑ k ∈ K.erase 0, l k*A k
def atScale (W : ℝ) (l : ℤ → ℂ) (k : ℤ) := l k*bump ((k.natAbs:ℝ)/W)
variable {D : ℕ} [NeZero D]
def twisted (W : ℝ) (z : ZMod D) : ℤ → ℂ :=
  atScale W (fun k => char z (-k))
theorem line_invert {n R : ℕ} {W : ℝ}
    (h : ∀ k ∈ shelf W, n*R+k.natAbs < D) (A : ℤ → ℂ) :
    line (shelf W) (atScale W (coeff R n)) A =
      ∑ z : ZMod D, (mass R n z:ℂ)*line (shelf W) (twisted W z) A := by
  simp only [line,twisted,atScale,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun k hk => ?_
  rw [← inversion R n k (h _ (mem_erase.mp hk).2),sum_mul,sum_mul]
  exact sum_congr rfl fun z _ => by simp only [mul_assoc]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def overhead (n : ℕ) := (1+2*(3*((n:ℝ)+1)))^(2*n)
theorem line_bound {D n R : ℕ} [NeZero D] (hr : 0 < R) (hd : D = 3*((n+1)*R))
    {W : ℝ} (h : ∀ k ∈ shelf W, (n+1)*R+k.natAbs < D) (A : ℤ → ℂ)
    {j : ℕ} (hj : j ≤ 2*n) {E : ℝ} (he : 0 ≤ E)
    (hs : ∀ z : ZMod D, ‖line (shelf W) (twisted W z) A‖ ≤ rank z^j*E) :
    ‖line (shelf W) (atScale W (coeff R (n+1))) A‖ ≤ overhead n*E := by
  have hd' : R < D := by rw [hd,Nat.succ_mul n R]; omega
  have hm : (D:ℝ) ≤ 3*((n:ℝ)+1)*R := by rw [hd];push_cast;exact le_of_eq (by ring)
  rw [line_invert h A]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ =>
    show ‖(mass R (n+1) z:ℂ)*line (shelf W) (twisted W z) A‖ ≤
        mass R (n+1) z*rank z^j*E from ?_).trans ?_)
  · rw [norm_mul,Complex.norm_of_nonneg (mass_nonneg _ _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs z) (mass_nonneg _ _ _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (moment_fixed hr hd' n j hj hm) he
end H1Head.Pascadi.W5
end
end
end

open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff
open H1Head.Pascadi.W5
open H1Head.Pascadi.W5 in
private theorem centerShelfIndices (i : ℕ) :
    let w := (5/4:ℝ)^i
    let m := ⌊5/4*w⌋₊
    ((Finset.Icc (-(m:ℤ)) (m:ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/w∈Set.Icc (4/5:ℝ) (5/4))) =
      (H1Head.Pascadi.W5.shelf (H1Head.Pascadi.W5.width i)).erase 0 := by
  intro w m
  have hn : (0:ℤ) ∉ shelf (width i) := by
    intro h
    have hlo := ((mem_shelf (width_pos i) 0).mp h).1
    norm_num at hlo
  rw [erase_eq_of_notMem hn]
  simp only [shelf,indices,one_mul,width,w,m]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro r R i G M hM hi Q inst β K b h
  have hR : 0 < R := by
    by_contra! hR
    have hzero : R = 0 := by omega
    have hpos : 0 < 4/5*(5/4:ℝ)^i := by positivity
    exact hpos.not_gt (by simpa only [hzero,mul_zero,Nat.cast_zero] using hi)
  have hβ (s : ℕ) : β s = coeff R s := by
    induction s with
    | zero => rfl
    | succ n ih =>
      funext k
      change (R:ℂ)⁻¹^2*∑ a∈range R,∑ j∈range R,β n (k-((a:ℤ)-j)) = _
      simp only [ih,coeff]
  rcases h with h | h
  · apply h
    intro k _
    simpa only [← hβ (r+1)] using (coeff_bound R hR r k)
  have hK : K i = (shelf (width i)).erase 0 := centerShelfIndices i
  have hactive : 4/5*width i < (((r+1)*R:ℕ):ℝ) := hi
  have hAlias (k : ℤ) (hk : k ∈ shelf (width i)) : (r+1)*R+k.natAbs < Q := by
    have htop := (div_le_iff₀ (width_pos i)).mp (((mem_shelf (width_pos i) k).mp hk).2)
    have hsmall : (k.natAbs:ℝ) < 2*(((r+1)*R:ℕ):ℝ) := by
      have h' : 5/4*width i < (25/16:ℝ)*(((r+1)*R:ℕ):ℝ) := by linarith only [hactive]
      have hpos : 0 < (((r+1)*R:ℕ):ℝ) := by positivity
      linarith only [htop,h',hpos]
    have hn : k.natAbs < 2*((r+1)*R) := by exact_mod_cast hsmall
    change (r+1)*R+k.natAbs < 3*((r+1)*R)
    omega
  have hb (k : ℤ) : b i k = (bump ((k.natAbs:ℝ)/width i):ℂ) := rfl
  have ho : overhead r = (1+6*((r:ℝ)+1))^(2*r) := by
    unfold overhead
    congr 1
    ring
  have hopos : 0 < overhead r := by unfold overhead; positivity
  have hs (z : ZMod Q) : ‖line (shelf (width i)) (twisted (width i) z) G‖ ≤
      rank z^(2*r)*(M/overhead r) := by
    simpa only [line,twisted,atScale,char,rank,← hK,← hb,ho] using h z
  have he := line_bound hR (D := Q) rfl hAlias G (show 2*r ≤ 2*r by rfl)
    (div_nonneg hM hopos.le) hs
  have hcancel : overhead r*(M/overhead r) = M := by field_simp [hopos.ne']
  rw [hcancel] at he
  simpa only [line,atScale,← hK,← hb,← hβ] using he
