import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
An odd-modulus rectangle, including nonsquarefree moduli, and the prime product limit.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1Tail.Flow.PrimeBox.Two.Mixed
end H1Tail.Flow.PrimeBox.Two.Mixed
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
def incompleteReciprocal (q : ℕ) [NeZero q] (d A : ℤ) (L : ℕ) : ℂ :=
  ∑ j ∈ range L, reciprocalPhase q d ((A : ZMod q) + (j : ZMod q))
def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
theorem dft_reciprocalPhase (d : ℤ) (m : ZMod q) :
    ZMod.dft (reciprocalPhase q d) m = completeKloosterman q (-m) d := by
  simp only [ZMod.dft_apply, completeKloosterman, smul_eq_mul, neg_mul]
  congr 1 with u
  rw [mul_comm u m]
theorem reciprocalPhase_fourier (d : ℤ) (u : ZMod q) :
    reciprocalPhase q d u = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, ZMod.stdAddChar (m * u) * completeKloosterman q (-m) d := by
  have h := congrFun (ZMod.dft.symm_apply_apply (reciprocalPhase q d)) u
  simpa only [ZMod.invDFT_apply, smul_eq_mul, dft_reciprocalPhase] using h.symm
theorem incompleteReciprocal_completion (d A : ℤ) (L : ℕ) :
    incompleteReciprocal q d A L = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, intervalFourier q A L m * completeKloosterman q (-m) d := by
  unfold incompleteReciprocal
  simp_rw [reciprocalPhase_fourier]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]
  rfl
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
theorem intervalFourier_norm_le_length (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ ≤ L := by
  unfold intervalFourier
  simpa only [stdAddChar_norm, sum_const, card_range, nsmul_eq_mul, mul_one] using
    norm_sum_le (range L) (fun j ↦ ZMod.stdAddChar
      (m * ((A : ZMod q) + (j : ZMod q))))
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
theorem incompleteReciprocal_norm_le_completion (d A : ℤ) (L : ℕ) (B : ℝ)
    (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤
      (q : ℝ)⁻¹ * (∑ m : ZMod q, ‖intervalFourier q A L m‖) * B := by
  rw [incompleteReciprocal_completion, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (q : ℝ)⁻¹ * ‖∑ m : ZMod q,
        intervalFourier q A L m * completeKloosterman q (-m) d‖
      ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q,
        ‖intervalFourier q A L m‖ * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB (-m)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring
theorem completeKloosterman_modulus_one (m : ZMod 1) (d : ℤ) :
    completeKloosterman 1 m d = 1 := by
  have hu (u : ZMod 1) : IsUnit u := by
    rw [Subsingleton.elim u 1]; exact isUnit_one
  have he (u : ZMod 1) : ZMod.stdAddChar u = 1 := by
    rw [Subsingleton.elim u 0]; simp
  rw [completeKloosterman_eq]
  simp only [hu, if_true, he, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_one, one_mul]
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
private theorem sum_zmod_eq_range (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
theorem intervalFourier_lone (A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ∑ m : ZMod q, ‖intervalFourier q A L m‖ ≤
      (q : ℝ) * (3 + 2 * Real.log q) := by
  have hq : 0 < q := NeZero.pos q
  rw [sum_zmod_eq_range, sum_range_eq_add_Ico _ hq]
  have hs : ∑ k ∈ Ico 1 q, ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * (2 * (harmonic q : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ Ico 1 q,
          (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) :=
        sum_le_sum fun k hk ↦ intervalFourier_norm_le_reciprocals A L k
          (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
      _ = (q : ℝ) * (2 * ∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) := by
        rw [← mul_sum, sum_add_distrib,
          sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
        ring
      _ ≤ _ := by
        gcongr
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ ↦ by positivity)
  have hzero : ‖intervalFourier q A L (0 : ZMod q)‖ ≤ (q : ℝ) :=
    (intervalFourier_norm_le_length A L 0).trans (by exact_mod_cast hL)
  have hh := harmonic_le_one_add_log q
  have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ q by positivity)
  simp only [Nat.cast_zero]
  nlinarith
theorem incompleteReciprocal_norm_le_log (d A : ℤ) (L : ℕ) (hL : L ≤ q)
    (B : ℝ) (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤ (3 + 2 * Real.log q) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (incompleteReciprocal_norm_le_completion d A L B hB).trans ?_
  calc
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      gcongr
      exact intervalFourier_lone A L hL
    _ = _ := by field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanCRT -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem stdAddChar_mul_modulus (q r : ℕ) [NeZero q] [NeZero r] (z : ℤ) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * (z : ZMod (q * r))) =
      ZMod.stdAddChar (z : ZMod q) := by
  rw [← Int.cast_natCast r, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp
theorem zmod_map_inv_of_isUnit {q r : ℕ} (f : ZMod q →+* ZMod r)
    {u : ZMod q} (hu : IsUnit u) : f u⁻¹ = (f u)⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  rw [ZMod.inv_coe_unit]
  exact (Units.coe_map_inv f.toMonoidHom v).symm.trans
    (ZMod.inv_coe_unit (Units.map f.toMonoidHom v)).symm
theorem stdAddChar_crt (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h z).2) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  have hab : (n : ℤ) * m.gcdB n + (m : ℤ) * m.gcdA n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    simpa only [Nat.cast_one, add_comm] using hh.symm
  have he : (a : ZMod (m * n)) =
      (n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n)) +
      (m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n)) := by
    have hh := congrArg (fun t : ℤ ↦ (t : ZMod (m * n))) (congrArg (· * a) hab)
    push_cast at hh
    push_cast
    linear_combination -hh
  have hn : ZMod.stdAddChar
      ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) =
      ZMod.stdAddChar ((m.gcdA n * a : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast m, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  calc
    _ = ZMod.stdAddChar
        ((n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n))) *
        ZMod.stdAddChar
        ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) := by
      rw [← AddChar.map_add_eq_mul, ← he]
    _ = _ := by
      rw [stdAddChar_mul_modulus, hn]
      simp only [map_intCast, Int.cast_mul, Prod.fst_intCast, Prod.snd_intCast]
theorem completeKloosterman_crt (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) (a d : ℤ) :
    completeKloosterman (m * n) (a : ZMod (m * n)) d =
      completeKloosterman m ((a * m.gcdB n : ℤ) : ZMod m) (d * m.gcdB n) *
      completeKloosterman n ((a * m.gcdA n : ℤ) : ZMod n) (d * m.gcdA n) := by
  classical
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have hu (u : ZMod (m * n)) : IsUnit u ↔ IsUnit (f u) ∧ IsUnit (g u) := by
    constructor
    · intro hh
      exact ⟨hh.map f, hh.map g⟩
    · intro hh
      have he : IsUnit (e u) := Prod.isUnit_iff.mpr hh
      simpa using he.map e.symm.toRingHom
  simp_rw [completeKloosterman_eq]
  rw [sum_mul]
  simp_rw [mul_sum]
  let F := fun p : ZMod m × ZMod n ↦
      (if IsUnit p.1 then ZMod.stdAddChar
        (((a * m.gcdB n : ℤ) : ZMod m) * p.1 +
          ((d * m.gcdB n : ℤ) : ZMod m) * p.1⁻¹) else 0) *
      (if IsUnit p.2 then ZMod.stdAddChar
        (((a * m.gcdA n : ℤ) : ZMod n) * p.2 +
          ((d * m.gcdA n : ℤ) : ZMod n) * p.2⁻¹) else 0)
  change _ = ∑ x : ZMod m, ∑ y : ZMod n, F (x, y)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  change (if IsUnit u then _ else _) =
    (if IsUnit (f u) then _ else _) * (if IsUnit (g u) then _ else _)
  by_cases hunit : IsUnit u
  · have hfg := (hu u).mp hunit
    simp only [hunit, hfg.1, hfg.2, if_true]
    rw [stdAddChar_crt m n h]
    change ZMod.stdAddChar ((m.gcdB n : ZMod m) *
        f ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) *
        g ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) = _
    simp only [map_add, map_mul, map_intCast, zmod_map_inv_of_isUnit _ hunit,
      Int.cast_mul]
    rw [show f u = (e.toEquiv u).1 from rfl, show g u = (e.toEquiv u).2 from rfl]
    congr 2 <;> ring
  · have hfg := not_and_or.mp (mt (hu u).mpr hunit)
    rcases hfg with hf | hg
    · simp [hunit, hf]
    · simp [hunit, hg]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
private theorem sum_comp_surjective_mul_card {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ x : G, F (f x)) =
      (Fintype.card G : ℂ) * ∑ y : H, F y := by
  have shift (y : H) : ∑ x : G, F (y * f x) = ∑ x : G, F (f x) := by
    obtain ⟨v, rfl⟩ := hf y
    have ht := Equiv.sum_comp (Equiv.mulLeft v) (fun x : G ↦ F (f x))
    change ∑ x : G, F (f (v * x)) = _ at ht
    simpa only [map_mul] using ht
  have shiftR (x : H) : ∑ y : H, F (y * x) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight x) F
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [shift, sum_const,
      card_univ, nsmul_eq_mul]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by
      simp_rw [shiftR]
      simp
theorem stdAddChar_mul_modulus_cast (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * z) =
      ZMod.stdAddChar (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  simpa only [map_intCast] using stdAddChar_mul_modulus q r z
theorem completeKloosterman_common_factor_mul (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    (q.totient : ℂ) *
        completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      ((q * r).totient : ℂ) * completeKloosterman q (a : ZMod q) d := by
  let h : q ∣ q * r := Nat.dvd_mul_right q r
  let f := ZMod.unitsMap h
  let F : (ZMod q)ˣ → ℂ := fun u ↦
    ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) + (d : ZMod q) * (↑u⁻¹ : ZMod q))
  have phase (u : (ZMod (q * r))ˣ) :
      ZMod.stdAddChar (((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) = F (f u) := by
    rw [show ((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r)) =
        (r : ZMod (q * r)) * ((a : ZMod (q * r)) * (↑u : ZMod (q * r)) +
          (d : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) by push_cast; ring]
    rw [stdAddChar_mul_modulus_cast]
    simp only [map_add, map_mul, map_intCast]
    rfl
  simp_rw [completeKloosterman_eq_sum_units, phase]
  simpa only [ZMod.card_units_eq_totient] using
    sum_comp_surjective_mul_card f (ZMod.unitsMap_surjective h) F
theorem completeKloosterman_common_factor (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      (((q * r).totient : ℂ) / (q.totient : ℂ)) *
        completeKloosterman q (a : ZMod q) d := by
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (mul_left_cancel₀ hq)
  rw [completeKloosterman_common_factor_mul]
  field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanPrimePower -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_symm (q : ℕ) [NeZero q] (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d =
      completeKloosterman q (d : ZMod q) a := by
  simp_rw [completeKloosterman_eq_sum_units]
  apply Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ)
  intro u
  change ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) +
      (d : ZMod q) * (↑u⁻¹ : ZMod q)) =
    ZMod.stdAddChar ((d : ZMod q) * (↑u⁻¹ : ZMod q) +
      (a : ZMod q) * (↑(u⁻¹)⁻¹ : ZMod q))
  rw [inv_inv, add_comm]
private theorem shifted_inverse_product {q : ℕ} (u t : ZMod q) (hu : IsUnit u)
    (ht : t ^ 2 = 0) :
    (u + t) * (u⁻¹ - t * (u⁻¹) ^ 2) = 1 := by
  have hi := ZMod.mul_inv_of_unit u hu
  linear_combination (1 - t * u⁻¹) * hi - (u⁻¹) ^ 2 * ht
theorem zmod_isUnit_add_square_zero {q : ℕ} (u t : ZMod q) (ht : t ^ 2 = 0) :
    IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 2 = 0) : IsUnit (v + s) :=
    isUnit_iff_exists_inv.mpr ⟨_, shifted_inverse_product v s hv hs⟩
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by simpa using ht)
  · intro hu
    exact step u t hu ht
theorem zmod_inv_add_square_zero {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 2 = 0) :
    (u + t)⁻¹ = u⁻¹ - t * (u⁻¹) ^ 2 := by
  have hs := shifted_inverse_product u t hu ht
  have hi := ZMod.inv_mul_of_unit (u + t) ((zmod_isUnit_add_square_zero u t ht).mpr hu)
  calc
    _ = (u + t)⁻¹ * ((u + t) * (u⁻¹ - t * (u⁻¹) ^ 2)) := by rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]
theorem completeKloosterman_vanish_of_square_zero_shift (q : ℕ) [NeZero q]
    (a t : ZMod q) (d : ℤ) (ht : t ^ 2 = 0) (hdt : (d : ZMod q) * t = 0)
    (hat : ZMod.stdAddChar (a * t) ≠ 1) :
    completeKloosterman q a d = 0 := by
  classical
  let F : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0
  have shift (u : ZMod q) : F (u + t) = ZMod.stdAddChar (a * t) * F u := by
    dsimp only [F]
    simp only [zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, if_true]
      rw [zmod_inv_add_square_zero u t hu ht]
      have he : a * (u + t) + (d : ZMod q) * (u⁻¹ - t * (u⁻¹) ^ 2) =
          a * t + (a * u + (d : ZMod q) * u⁻¹) := by
        linear_combination -(u⁻¹) ^ 2 * hdt
      rw [he, AddChar.map_add_eq_mul]
    · simp [hu]
  have hs : ∑ u : ZMod q, F (u + t) = ∑ u : ZMod q, F u :=
    Equiv.sum_comp (Equiv.addRight t) F
  simp_rw [shift, ← mul_sum] at hs
  have hz : (ZMod.stdAddChar (a * t) - 1) * (∑ u : ZMod q, F u) = 0 := by
    linear_combination hs
  rw [completeKloosterman_eq]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hat)
theorem completeKloosterman_prime_power_vanish (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ d) :
    completeKloosterman (p * p ^ (k + 1)) (a : ZMod (p * p ^ (k + 1))) d = 0 := by
  let t : ZMod (p * p ^ (k + 1)) := (p ^ (k + 1) : ℕ)
  have ht : t ^ 2 = 0 := by
    change ((p ^ (k + 1) : ℕ) : ZMod (p * p ^ (k + 1))) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine ⟨p ^ k, ?_⟩
    rw [pow_succ]
    ring
  have hdt : (d : ZMod (p * p ^ (k + 1))) * t = 0 := by
    obtain ⟨b, rfl⟩ := hd
    change ((p * b : ℤ) : ZMod (p * p ^ (k + 1))) * (p ^ (k + 1) : ℕ) = 0
    push_cast
    have hq : (p : ZMod (p * p ^ (k + 1))) * (p : ZMod (p * p ^ (k + 1))) ^ (k + 1) = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_self]
    linear_combination (b : ZMod (p * p ^ (k + 1))) * hq
  apply completeKloosterman_vanish_of_square_zero_shift _ _ t d ht hdt
  change ZMod.stdAddChar ((a : ZMod (p * p ^ (k + 1))) *
    ((p ^ (k + 1) : ℕ) : ZMod (p * p ^ (k + 1)))) ≠ 1
  rw [mul_comm (a : ZMod (p * p ^ (k + 1))), stdAddChar_mul_modulus]
  intro hh
  have hz : (a : ZMod p) = 0 :=
    ZMod.injective_stdAddChar (hh.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)
theorem completeKloosterman_prime_power_vanish_left (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (ha : (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    completeKloosterman (p * p ^ (k + 1)) (a : ZMod (p * p ^ (k + 1))) d = 0 := by
  rw [completeKloosterman_symm]
  exact completeKloosterman_prime_power_vanish p k d a hd ha
theorem completeKloosterman_prime_zero_frequency (p : ℕ) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) :
    completeKloosterman p a 0 = -1 := by
  classical
  have hs : ∑ u : ZMod p, ZMod.stdAddChar (a * u) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)
  rw [completeKloosterman_eq]
  simp only [Int.cast_zero, zero_mul, add_zero]
  calc
    _ = ∑ u : ZMod p, (ZMod.stdAddChar (a * u) - if u = 0 then 1 else 0) := by
      apply sum_congr rfl
      intro u _
      by_cases hu : u = 0 <;> simp [hu, isUnit_iff_ne_zero]
    _ = -1 := by rw [sum_sub_distrib, hs]; simp
theorem completeKloosterman_prime_zero_left (p : ℕ) [Fact p.Prime]
    (d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    completeKloosterman p 0 d = -1 := by
  have he := completeKloosterman_symm p 0 d
  simp only [Int.cast_zero] at he
  rw [he]
  exact completeKloosterman_prime_zero_frequency p _ (fun hz ↦
    hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanStationary -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem sum_localize_eigenvalue {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (F c : ι → ℂ) (hc : ∀ x, c (e x) = c x)
    (hF : ∀ x, F (e x) = c x * F x) :
    ∑ x, F x = ∑ x, if c x = 1 then F x else 0 := by
  classical
  let G : ι → ℂ := fun x ↦ if c x = 1 then 0 else F x / (c x - 1)
  have hg (x : ι) : G (e x) - G x = if c x = 1 then 0 else F x := by
    simp only [G, hc, hF]
    by_cases hx : c x = 1
    · simp [hx]
    · simp only [hx, if_false]
      field_simp
  have hz : (∑ x, if c x = 1 then 0 else F x) = 0 := by
    simp_rw [← hg]
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  calc
    _ = (∑ x, if c x = 1 then F x else 0) +
        (∑ x, if c x = 1 then 0 else F x) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by rw [hz, add_zero]
theorem completeKloosterman_square_zero_localization (q : ℕ) [NeZero q]
    (a t : ZMod q) (d : ℤ) (ht : t ^ 2 = 0) :
    completeKloosterman q a d =
      ∑ u : ZMod q, if IsUnit u ∧ t * (a * u ^ 2 - (d : ZMod q)) = 0 then
        ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  let F : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0
  let c : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) else 1
  have hc (u : ZMod q) : c (u + t) = c u := by
    simp only [c, zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, if_true]
      rw [zmod_inv_add_square_zero u t hu ht]
      congr 1
      linear_combination (d : ZMod q) * (2 * (u⁻¹) ^ 3 - t * (u⁻¹) ^ 4) * ht
    · simp [hu]
  have hF (u : ZMod q) : F (u + t) = c u * F u := by
    simp only [F, c, zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, if_true]
      rw [zmod_inv_add_square_zero u t hu ht, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    · simp [hu]
  have hchar (u : ZMod q) (hu : IsUnit u) :
      c u = 1 ↔ t * (a * u ^ 2 - (d : ZMod q)) = 0 := by
    simp only [c, hu, if_true]
    have hi := ZMod.mul_inv_of_unit u hu
    have hzero : ZMod.stdAddChar (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) = 1 ↔
        t * (a - (d : ZMod q) * (u⁻¹) ^ 2) = 0 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
        ZMod.injective_stdAddChar.eq_iff]
    rw [hzero]
    constructor
    · intro hh
      calc
        _ = (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) * u ^ 2 := by
          calc
            _ = t * (a * u ^ 2 - (d : ZMod q) * (u * u⁻¹) ^ 2) := by rw [hi]; ring
            _ = _ := by ring
        _ = 0 := by rw [hh, zero_mul]
    · intro hh
      calc
        _ = (t * (a * u ^ 2 - (d : ZMod q))) * (u⁻¹) ^ 2 := by
          calc
            _ = t * (a * (u * u⁻¹) ^ 2 - (d : ZMod q) * (u⁻¹) ^ 2) := by rw [hi]; ring
            _ = _ := by ring
        _ = 0 := by rw [hh, zero_mul]
  rw [completeKloosterman_eq]
  change (∑ u, F u) = _
  rw [sum_localize_eigenvalue (Equiv.addRight t) F c hc hF]
  apply sum_congr rfl
  intro u _
  by_cases hu : IsUnit u
  · simp only [hchar u hu, F, hu, if_true, true_and]
  · simp [F, hu]
theorem zmod_mul_modulus_eq_zero_iff (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    (r : ZMod (q * r)) * z = 0 ↔
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z = 0 := by
  have hq (x : ZMod q) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
      ZMod.injective_stdAddChar.eq_iff]
  have hqr (x : ZMod (q * r)) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q * r)),
      ZMod.injective_stdAddChar.eq_iff]
  rw [← hqr, stdAddChar_mul_modulus_cast, hq]
theorem completeKloosterman_square_modulus_localization (m : ℕ) [NeZero m]
    (a d : ℤ) :
    completeKloosterman (m * m) (a : ZMod (m * m)) d =
      ∑ u : ZMod (m * m),
        if IsUnit u ∧ (a : ZMod m) *
            (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 = (d : ZMod m)
        then ZMod.stdAddChar ((a : ZMod (m * m)) * u + (d : ZMod (m * m)) * u⁻¹)
        else 0 := by
  have ht : (m : ZMod (m * m)) ^ 2 = 0 := by
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_self]
  rw [completeKloosterman_square_zero_localization _ _ (m : ZMod (m * m)) _ ht]
  simp only [zmod_mul_modulus_eq_zero_iff, map_sub, map_mul, map_pow, map_intCast,
    sub_eq_zero]
theorem completeKloosterman_square_modulus_norm_le (m : ℕ) [NeZero m] (a d : ℤ) :
    ‖completeKloosterman (m * m) (a : ZMod (m * m)) d‖ ≤
      ((univ.filter fun u : ZMod (m * m) ↦ IsUnit u ∧
        (a : ZMod m) * (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 =
          (d : ZMod m)).card : ℝ) := by
  classical
  rw [completeKloosterman_square_modulus_localization]
  convert norm_sum_le univ (fun u : ZMod (m * m) ↦
    if IsUnit u ∧ (a : ZMod m) *
        (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 = (d : ZMod m)
    then ZMod.stdAddChar ((a : ZMod (m * m)) * u + (d : ZMod (m * m)) * u⁻¹)
    else 0) using 1
  simp only [apply_ite norm, stdAddChar_norm, norm_zero, sum_boole]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanPrimeSquare -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem zmod_reduction_fiber_card (q r : ℕ) [NeZero q] [NeZero r] (v : ZMod q) :
    (univ.filter fun u : ZMod (q * r) ↦
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) u = v).card = r := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  have hf := ZMod.castHom_surjective (Nat.dvd_mul_right q r)
  have hc (w : ZMod q) :
      (univ.filter fun u : ZMod (q * r) ↦ f u = w).card =
        (univ.filter fun u : ZMod (q * r) ↦ f u = v).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom (hf w) (hf v)
  have hsum := sum_card_fiberwise_eq_card_filter
    (univ : Finset (ZMod (q * r))) (univ : Finset (ZMod q)) f
  simp only [hc, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_univ,
    filter_true] at hsum
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) hsum
theorem zmod_reduction_preimage_card (q r : ℕ) [NeZero q] [NeZero r]
    (s : Finset (ZMod q)) :
    (univ.filter fun u : ZMod (q * r) ↦
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) u ∈ s).card = s.card * r := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun v _ ↦
    zmod_reduction_fiber_card q r v), sum_const, nsmul_eq_mul]
  rfl
theorem completeKloosterman_square_modulus_norm_le_roots (m : ℕ) [NeZero m]
    (a d : ℤ) :
    ‖completeKloosterman (m * m) (a : ZMod (m * m)) d‖ ≤
      (m : ℝ) * ((univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 =
        (d : ZMod m)).card : ℝ) := by
  classical
  refine (completeKloosterman_square_modulus_norm_le m a d).trans ?_
  let s := univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)
  have hle : (univ.filter fun u : ZMod (m * m) ↦ IsUnit u ∧
      (a : ZMod m) * (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 =
        (d : ZMod m)).card ≤
      (univ.filter fun u : ZMod (m * m) ↦
        ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u ∈ s).card := by
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and, s] at hu ⊢
    exact hu.2
  rw [zmod_reduction_preimage_card] at hle
  exact_mod_cast (hle.trans_eq (Nat.mul_comm s.card m))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerRoots -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_isUnit_of_reduction_ne_zero (p k : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (x : ZMod (p ^ k))
    (hx : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd
theorem oddPrimePower_intCast_isUnit (p k : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p ^ k)) := by
  rcases k with _ | k
  · change IsUnit (a : ZMod 1)
    rw [Subsingleton.elim (a : ZMod 1) 1]
    exact isUnit_one
  apply oddPrimePower_isUnit_of_reduction_ne_zero p (k + 1) (by omega)
  intro hz
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (by
    simpa only [map_intCast] using hz))
theorem oddPrimePower_sq_eq_sq (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (u v : ZMod (p ^ k)) (hu : IsUnit u)
    (he : u ^ 2 = v ^ 2) : u = v ∨ u = -v := by
  let f := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hu0 : f u ≠ 0 := (hu.map f).ne_zero
  have hp0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hprod : (u - v) * (u + v) = 0 := by linear_combination he
  by_cases hs : f (u + v) = 0
  · have ht : f (u - v) ≠ 0 := by
      intro ht
      have hh : (2 : ZMod p) * f u = 0 := by
        simp only [map_add] at hs
        simp only [map_sub] at ht
        linear_combination hs + ht
      exact (mul_ne_zero hp0 hu0) hh
    have hv := oddPrimePower_isUnit_of_reduction_ne_zero p k hk (u - v) ht
    right
    exact eq_neg_of_add_eq_zero_left ((hv.mul_right_eq_zero).mp hprod)
  · have hv := oddPrimePower_isUnit_of_reduction_ne_zero p k hk (u + v) hs
    left
    exact sub_eq_zero.mp ((hv.mul_left_eq_zero).mp hprod)
theorem oddPrimePower_quadratic_root_card_le_two (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (a d : ZMod (p ^ k))
    (ha : IsUnit a) (hd : IsUnit d) :
    (univ.filter fun u : ZMod (p ^ k) ↦ a * u ^ 2 = d).card ≤ 2 := by
  classical
  let s := univ.filter fun u : ZMod (p ^ k) ↦ a * u ^ 2 = d
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    have hv' : a * v ^ 2 = d := (mem_filter.mp hv).2
    have hsub : s ⊆ {v, -v} := by
      intro u hu
      have hu' := (mem_filter.mp hu).2
      have huunit : IsUnit u := by
        have : IsUnit (a * u ^ 2) := hu'.symm ▸ hd
        exact (isUnit_pow_iff (by omega : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_right this)
      have he : u ^ 2 = v ^ 2 := ha.mul_left_cancel (hu'.trans hv'.symm)
      simpa only [mem_insert, mem_singleton] using
        oddPrimePower_sq_eq_sq p k hp2 hk u v huunit he
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  · change s.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
theorem completeKloosterman_odd_even_power_norm_le (p r : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ r * p ^ r) (a : ZMod (p ^ r * p ^ r)) d‖ ≤
      2 * (p : ℝ) ^ r := by
  have hroot := oddPrimePower_quadratic_root_card_le_two p r hp2 hr
    (a : ZMod (p ^ r)) (d : ZMod (p ^ r))
    (oddPrimePower_intCast_isUnit p r a ha) (oddPrimePower_intCast_isUnit p r d hd)
  have hR : ((univ.filter fun u : ZMod (p ^ r) ↦ (a : ZMod (p ^ r)) * u ^ 2 =
      (d : ZMod (p ^ r))).card : ℝ) ≤ 2 := by exact_mod_cast hroot
  refine (completeKloosterman_square_modulus_norm_le_roots (p ^ r) a d).trans ?_
  simpa only [Nat.cast_pow, mul_comm] using
    mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (p ^ r) : (0 : ℝ) ≤ (p ^ r : ℕ))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerGauss -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_quadratic_gauss_norm (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (A B : ZMod p) (hA : A ≠ 0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ = Real.sqrt (p : ℝ) := by
  classical
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let S := ∑ x : ZMod p, ψ (A * x ^ 2 + B * x)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hs : S * starRingEnd ℂ S = (p : ℂ) := by
    calc
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
          ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)) := by
        simp only [S, map_sum, sum_mul, mul_sum, sub_eq_add_neg,
          AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        exact sum_comm
      _ = ∑ y : ZMod p, ∑ x : ZMod p,
          ψ (A * (x + y) ^ 2 + B * (x + y) - (A * y ^ 2 + B * y)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y)
          (fun x ↦ ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)))).symm
      _ = ∑ x : ZMod p, ψ (A * x ^ 2 + B * x) *
          ∑ y : ZMod p, ψ ((2 * A * x) * y) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = (p : ℂ) := by
        rw [sum_eq_single 0]
        · simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
            AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            mul_one, one_mul]
        · intro x _ hx
          have hzero : ∑ y : ZMod p, ψ ((2 * A * x) * y) = 0 :=
            AddChar.sum_eq_zero_of_ne_one
              (ZMod.isPrimitive_stdAddChar p (mul_ne_zero (mul_ne_zero htwo hA) hx))
          rw [hzero, mul_zero]
        · simp
  have hsq : ‖S‖ ^ 2 = (p : ℝ) := by
    have he := (Complex.mul_conj S).symm.trans hs
    rw [Complex.normSq_eq_norm_sq] at he
    exact_mod_cast he
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  exact hsq
theorem oddPrimePower_sum_reduction (q r : ℕ) [NeZero q] [NeZero r]
    (F : ZMod q → ℂ) :
    (∑ x : ZMod (q * r), F (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) x)) =
      (r : ℂ) * ∑ y : ZMod q, F y := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  calc
    _ = ∑ y : ZMod q, ∑ x ∈ univ.filter (fun x ↦ f x = y), F (f x) :=
      (sum_fiberwise univ f (fun x ↦ F (f x))).symm
    _ = ∑ y : ZMod q, (r : ℂ) * F y := by
      apply sum_congr rfl
      intro y _
      rw [sum_congr rfl (fun x hx ↦ congrArg F (mem_filter.mp hx).2)]
      simp only [sum_const, nsmul_eq_mul, f, zmod_reduction_fiber_card]
    _ = _ := (mul_sum _ _ _).symm
private theorem oddPrimePower_shifted_inverse_product {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 3 = 0) :
    (u + t) * (u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3) = 1 := by
  have hi := ZMod.mul_inv_of_unit u hu
  linear_combination (1 - t * u⁻¹ + t ^ 2 * (u⁻¹) ^ 2) * hi + (u⁻¹) ^ 3 * ht
theorem oddPrimePower_isUnit_add_cube_zero {q : ℕ} (u t : ZMod q)
    (ht : t ^ 3 = 0) : IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 3 = 0) : IsUnit (v + s) :=
    isUnit_iff_exists_inv.mpr ⟨_, oddPrimePower_shifted_inverse_product v s hv hs⟩
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by
      rw [neg_pow, ht, mul_zero])
  · exact fun hu ↦ step u t hu ht
theorem oddPrimePower_inv_add_cube_zero {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 3 = 0) :
    (u + t)⁻¹ = u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3 := by
  have hs := oddPrimePower_shifted_inverse_product u t hu ht
  have hi := ZMod.inv_mul_of_unit (u + t)
    ((oddPrimePower_isUnit_add_cube_zero u t ht).mpr hu)
  calc
    _ = (u + t)⁻¹ * ((u + t) * (u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3)) := by
      rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerStationary -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem oddPrimePower_annihilator (q m n : ℕ) [NeZero q] [NeZero m]
    [NeZero n] (hq : q = m * n) (h : m ∣ q) (z : ZMod q) :
    (n : ZMod q) * z = 0 ↔ ZMod.castHom h (ZMod m) z = 0 := by
  subst q
  exact zmod_mul_modulus_eq_zero_iff m n z
theorem oddPrimePower_localization (p m : ℕ) [NeZero p] [NeZero m] (a d : ℤ) :
    completeKloosterman (p * (m * m)) (a : ZMod (p * (m * m))) d =
      ∑ u : ZMod (p * (m * m)),
        if IsUnit u ∧ (a : ZMod m) *
          (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
            (d : ZMod m)
        then ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
          (d : ZMod (p * (m * m))) * u⁻¹) else 0 := by
  have ht : ((p * m : ℕ) : ZMod (p * (m * m))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨p, by ring⟩
  rw [completeKloosterman_square_zero_localization _ _ (p * m : ℕ) _ ht]
  simp only [oddPrimePower_annihilator _ m (p * m) (by ring)
    (show m ∣ p * (m * m) from ⟨p * m, by ring⟩),
    map_sub, map_mul, map_pow, map_intCast, sub_eq_zero]
theorem oddPrimePower_layer_cube_zero (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) : (m : ZMod (p * (m * m))) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  obtain ⟨n, hn⟩ := hpm
  exact ⟨n, by rw [hn]; ring⟩
theorem oddPrimePower_stationary_shift (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) (a d : ℤ) (u t : ZMod (p * (m * m))) :
    (IsUnit (u + (m : ZMod (p * (m * m))) * t) ∧
      (a : ZMod m) *
        (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m)
          (u + (m : ZMod (p * (m * m))) * t)) ^ 2 = (d : ZMod m)) ↔
    (IsUnit u ∧ (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) := by
  have ht : ((m : ZMod (p * (m * m))) * t) ^ 3 = 0 := by
    rw [mul_pow, oddPrimePower_layer_cube_zero p m hpm, zero_mul]
  rw [oddPrimePower_isUnit_add_cube_zero _ _ ht]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
theorem oddPrimePower_stationary_linear_coefficient (p m : ℕ) [NeZero p] [NeZero m]
    (a d : ℤ) (u : ZMod (p * (m * m))) (hu : IsUnit u)
    (hs : (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) :
    ∃ c : ℕ, (a : ZMod (p * (m * m))) - (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2 =
      (m : ZMod (p * (m * m))) * (c : ZMod (p * (m * m))) := by
  let f := ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m)
  let L : ZMod (p * (m * m)) := (a : ZMod (p * (m * m))) -
    (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2
  have hi : f u * f u⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit u hu, map_one]
  have hL : f L = 0 := by
    simp only [L, map_sub, map_mul, map_pow, map_intCast]
    change (a : ZMod m) * f u ^ 2 = (d : ZMod m) at hs
    linear_combination (f u⁻¹) ^ 2 * hs - (a : ZMod m) * (f u * f u⁻¹ + 1) * hi
  have hval : m ∣ L.val := by
    apply (ZMod.natCast_eq_zero_iff L.val m).mp
    rw [← map_natCast f, ZMod.natCast_zmod_val]
    exact hL
  obtain ⟨c, hc⟩ := hval
  refine ⟨c, ?_⟩
  change L = _
  rw [← ZMod.natCast_zmod_val L, hc, Nat.cast_mul]
theorem oddPrimePower_stationary_phase (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) (a d : ℤ) (u t : ZMod (p * (m * m))) (hu : IsUnit u)
    (c : ℕ) (hc : (a : ZMod (p * (m * m))) -
      (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2 =
        (m : ZMod (p * (m * m))) * (c : ZMod (p * (m * m)))) :
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t) +
      (d : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t)⁻¹) =
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
      (d : ZMod (p * (m * m))) * u⁻¹) *
    ZMod.stdAddChar
      (ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p)
          ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3) *
        (ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p) t) ^ 2 +
      (c : ZMod p) * ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p) t) := by
  have ht : ((m : ZMod (p * (m * m))) * t) ^ 3 = 0 := by
    rw [mul_pow, oddPrimePower_layer_cube_zero p m hpm, zero_mul]
  rw [oddPrimePower_inv_add_cube_zero u _ hu ht]
  have he :
      (a : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t) +
        (d : ZMod (p * (m * m))) *
          (u⁻¹ - ((m : ZMod (p * (m * m))) * t) * (u⁻¹) ^ 2 +
            ((m : ZMod (p * (m * m))) * t) ^ 2 * (u⁻¹) ^ 3) =
      ((a : ZMod (p * (m * m))) * u + (d : ZMod (p * (m * m))) * u⁻¹) +
        ((m * m : ℕ) : ZMod (p * (m * m))) *
          ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3 * t ^ 2 +
            (c : ZMod (p * (m * m))) * t) := by
    push_cast
    linear_combination (m : ZMod (p * (m * m))) * t * hc
  rw [he, AddChar.map_add_eq_mul, stdAddChar_mul_modulus_cast]
  simp only [map_add, map_mul, map_pow, map_natCast]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerNorm -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_stationary_orbit_norm (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp2 : p ≠ 2) (hpm : p ∣ m) (a d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (u : ZMod (p * (m * m))) (hu : IsUnit u)
    (hs : (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) :
    ‖∑ t : ZMod (p * (m * m)),
      ZMod.stdAddChar ((a : ZMod (p * (m * m))) *
        (u + (m : ZMod (p * (m * m))) * t) +
        (d : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t)⁻¹)‖ =
      ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  obtain ⟨c, hc⟩ := oddPrimePower_stationary_linear_coefficient p m a d u hu hs
  let f := ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p)
  let A : ZMod p := f ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3)
  have hui : IsUnit u⁻¹ := by
    obtain ⟨v, rfl⟩ := hu
    simpa only [ZMod.inv_coe_unit] using (v⁻¹).isUnit
  have hA : A ≠ 0 := by
    simp only [A, map_mul, map_pow, map_intCast]
    exact mul_ne_zero
      (fun h ↦ hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h))
      (pow_ne_zero _ ((hui.map f).ne_zero))
  simp_rw [oddPrimePower_stationary_phase p m hpm a d u _ hu c hc]
  change ‖∑ t : ZMod (p * (m * m)),
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
      (d : ZMod (p * (m * m))) * u⁻¹) *
    ZMod.stdAddChar (A * f t ^ 2 + (c : ZMod p) * f t)‖ = _
  rw [← mul_sum, oddPrimePower_sum_reduction p (m * m)
    (fun t ↦ ZMod.stdAddChar (A * t ^ 2 + (c : ZMod p) * t))]
  rw [norm_mul, stdAddChar_norm, one_mul, norm_mul, Complex.norm_natCast,
    oddPrimePower_quadratic_gauss_norm p hp2 A (c : ZMod p) hA]
private theorem oddPrimePower_preimage_card (q m n : ℕ) [NeZero q] [NeZero m]
    [NeZero n] (hq : q = m * n) (h : m ∣ q) (s : Finset (ZMod m)) :
    (univ.filter fun u : ZMod q ↦ ZMod.castHom h (ZMod m) u ∈ s).card = s.card * n := by
  subst q
  exact zmod_reduction_preimage_card m n s
theorem completeKloosterman_odd_square_layer_norm_le_roots (p m : ℕ)
    [Fact p.Prime] [NeZero m] (hp2 : p ≠ 2) (hpm : p ∣ m)
    (a d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p * (m * m)) (a : ZMod (p * (m * m))) d‖ ≤
      (m : ℝ) * Real.sqrt (p : ℝ) *
        ((univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)).card : ℝ) := by
  classical
  let q := p * (m * m)
  let f := ZMod.castHom (show m ∣ q from ⟨p * m, by dsimp [q]; ring⟩) (ZMod m)
  let S : ZMod q → Prop := fun u ↦ IsUnit u ∧ (a : ZMod m) * f u ^ 2 = (d : ZMod m)
  let F : ZMod q → ℂ := fun u ↦ if S u then
    ZMod.stdAddChar ((a : ZMod q) * u + (d : ZMod q) * u⁻¹) else 0
  let R := univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)
  have hloc : completeKloosterman q (a : ZMod q) d = ∑ u, F u :=
    oddPrimePower_localization p m a d
  have hS (u t : ZMod q) : S (u + (m : ZMod q) * t) ↔ S u :=
    oddPrimePower_stationary_shift p m hpm a d u t
  have horbit (u : ZMod q) :
      ‖∑ t : ZMod q, F (u + (m : ZMod q) * t)‖ =
        if S u then ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) else 0 := by
    simp only [F, hS]
    by_cases hu : S u
    · simp only [hu, if_true]
      exact oddPrimePower_stationary_orbit_norm p m hp2 hpm a d hd u hu.1 hu.2
    · simp only [hu, if_false, sum_const_zero, norm_zero]
  have havg : (q : ℂ) * completeKloosterman q (a : ZMod q) d =
      ∑ u : ZMod q, ∑ t : ZMod q, F (u + (m : ZMod q) * t) := by
    have ht (t : ZMod q) :
        ∑ u : ZMod q, F (u + (m : ZMod q) * t) =
          completeKloosterman q (a : ZMod q) d :=
      (Equiv.sum_comp (Equiv.addRight ((m : ZMod q) * t)) F).trans hloc.symm
    rw [sum_comm]
    simp only [ht, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hN : (q : ℝ) * ‖completeKloosterman q (a : ZMod q) d‖ ≤
      ((univ.filter S).card : ℝ) * (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
    have hn := norm_sum_le univ (fun u : ZMod q ↦ ∑ t : ZMod q,
      F (u + (m : ZMod q) * t))
    rw [← havg, norm_mul, Complex.norm_natCast] at hn
    simp_rw [horbit] at hn
    have he : (∑ u : ZMod q,
        if S u then ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) else 0) =
        ((univ.filter S).card : ℝ) * (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
      calc
        _ = (∑ u : ZMod q, if S u then (1 : ℝ) else 0) *
            (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro u _
          split_ifs <;> simp
        _ = _ := by rw [sum_boole]
    exact hn.trans_eq he
  have hcard : (univ.filter S).card ≤ R.card * (p * m) := by
    calc
      _ ≤ (univ.filter fun u : ZMod q ↦ f u ∈ R).card := by
        apply card_le_card
        intro u hu
        simp only [mem_filter, mem_univ, true_and, S, R] at hu ⊢
        exact hu.2
      _ = _ := oddPrimePower_preimage_card q m (p * m) (by dsimp [q]; ring) _ R
  have hbound : (q : ℝ) * ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q : ℝ) * ((m : ℝ) * Real.sqrt (p : ℝ) * (R.card : ℝ)) := by
    calc
      _ ≤ ((univ.filter S).card : ℝ) *
          (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := hN
      _ ≤ ((R.card * (p * m) : ℕ) : ℝ) *
          (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by dsimp [q]; push_cast; ring
  exact le_of_mul_le_mul_left hbound (show (0 : ℝ) < q by exact_mod_cast (NeZero.pos q))
theorem completeKloosterman_odd_odd_power_norm_le (p r : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p * (p ^ r * p ^ r)) (a : ZMod (p * (p ^ r * p ^ r))) d‖ ≤
      2 * (p : ℝ) ^ r * Real.sqrt (p : ℝ) := by
  have hroot := oddPrimePower_quadratic_root_card_le_two p r hp2 hr
    (a : ZMod (p ^ r)) (d : ZMod (p ^ r))
    (oddPrimePower_intCast_isUnit p r a ha) (oddPrimePower_intCast_isUnit p r d hd)
  have hR : ((univ.filter fun u : ZMod (p ^ r) ↦ (a : ZMod (p ^ r)) * u ^ 2 =
      (d : ZMod (p ^ r))).card : ℝ) ≤ 2 := by exact_mod_cast hroot
  refine (completeKloosterman_odd_square_layer_norm_le_roots p (p ^ r) hp2
    (dvd_pow_self p (by omega)) a d hd).trans ?_
  calc
    _ ≤ ((p ^ r : ℕ) : ℝ) * Real.sqrt (p : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by push_cast; ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovHasse -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
theorem stepanov_pow_dvd_hasseDeriv_mul_pow
    {R : Type*} [CommRing R] (f g : R[X]) (n k : ℕ) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      by_cases hkn : n + 1 ≤ k
      · simp [Nat.sub_eq_zero_of_le hkn]
      have hkn' : k ≤ n := by omega
      rw [pow_succ, ← mul_assoc, hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hj : ij.2 = 0
      · have hi : ij.1 = k := by omega
        simp only [hj, hi, hasseDeriv_zero, LinearMap.id_apply]
        have he : n + 1 - k = (n - k) + 1 := by omega
        rw [he, pow_succ]
        exact mul_dvd_mul_right (ih k) f
      · have he : n + 1 - k ≤ n - ij.1 := by omega
        exact dvd_mul_of_dvd_left ((pow_dvd_pow f he).trans (ih ij.1)) _
variable {F : Type*} [Field F]
private theorem stepanov_hasse_div_mul (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (g : F[X]) :
    (hasseDeriv k (g * f ^ n) / f ^ (n - k)) * f ^ (n - k) =
      hasseDeriv k (g * f ^ n) := by
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hf)
    (stepanov_pow_dvd_hasseDeriv_mul_pow f g n k)
def stepanovHasseOperator (f : F[X]) (hf : f ≠ 0) (n k : ℕ) :
    F[X] →ₗ[F] F[X] where
  toFun g := hasseDeriv k (g * f ^ n) / f ^ (n - k)
  map_add' g h := by
    apply mul_right_cancel₀ (pow_ne_zero (n - k) hf)
    rw [stepanov_hasse_div_mul f hf]
    simp only [add_mul, stepanov_hasse_div_mul f hf, map_add]
  map_smul' c g := by
    apply mul_right_cancel₀ (pow_ne_zero (n - k) hf)
    rw [stepanov_hasse_div_mul f hf]
    simp only [RingHom.id_apply, smul_mul_assoc, stepanov_hasse_div_mul f hf, map_smul]
theorem stepanovHasseOperator_spec (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      stepanovHasseOperator f hf n k g * f ^ (n - k) :=
  (stepanov_hasse_div_mul f hf n k g).symm
theorem stepanovHasseOperator_natDegree_le (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (hkn : k ≤ n) (hm : 1 ≤ f.natDegree) (g : F[X]) :
    (stepanovHasseOperator f hf n k g).natDegree ≤
      g.natDegree + k * (f.natDegree - 1) := by
  by_cases hq : stepanovHasseOperator f hf n k g = 0
  · simp only [hq, natDegree_zero, zero_le]
  have hg : g ≠ 0 := by
    intro hg
    apply hq
    rw [hg, map_zero]
  have hd := natDegree_hasseDeriv_le (g * f ^ n) k
  rw [stepanovHasseOperator_spec f hf n k g,
    natDegree_mul hq (pow_ne_zero _ hf),
    natDegree_mul hg (pow_ne_zero _ hf), natDegree_pow, natDegree_pow] at hd
  have hkm : k ≤ g.natDegree + n * f.natDegree := by nlinarith
  have hnm : (n - k) * f.natDegree + k * f.natDegree = n * f.natDegree := by
    rw [← add_mul, Nat.sub_add_cancel hkn]
  have hkm' : k * (f.natDegree - 1) + k = k * f.natDegree := by
    calc
      k * (f.natDegree - 1) + k = k * ((f.natDegree - 1) + 1) := by ring
      _ = k * f.natDegree := by rw [Nat.sub_add_cancel hm]
  have hsub := Nat.sub_add_cancel hkm
  omega
theorem stepanovHasseOperator_degree_lt (f : F[X]) (hf : f ≠ 0)
    (n k B : ℕ) (hkn : k ≤ n) (hm : 1 ≤ f.natDegree)
    (g : F[X]) (hg : g.degree < (B : WithBot ℕ)) :
    (stepanovHasseOperator f hf n k g).degree <
      ((B + k * (f.natDegree - 1) : ℕ) : WithBot ℕ) := by
  by_cases hq : stepanovHasseOperator f hf n k g = 0
  · rw [hq, degree_zero]
    exact WithBot.bot_lt_coe _
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hq
    rw [hg0, map_zero]
  rw [degree_eq_natDegree hg0] at hg
  rw [degree_eq_natDegree hq]
  exact_mod_cast lt_of_le_of_lt
    (stepanovHasseOperator_natDegree_le f hf n k hkn hm g)
    (Nat.add_lt_add_right (WithBot.coe_lt_coe.mp hg) _)
theorem stepanov_hasse_vanishing_iff_pow_dvd
    {R : Type*} [CommRing R] (h : R[X]) (x : R) (ell : ℕ) :
    (∀ k < ell, (hasseDeriv k h).eval x = 0) ↔
      (X - C x) ^ ell ∣ h := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simp only [← taylor_apply, taylor_coeff]
theorem stepanov_sum_rootMultiplicity_le (h : F[X]) (s : Finset F) :
    ∑ x ∈ s, h.rootMultiplicity x ≤ h.natDegree := by
  classical
  calc
    ∑ x ∈ s, h.rootMultiplicity x = ∑ x ∈ s, h.roots.count x := by
      simp only [count_roots]
    _ ≤ ∑ x ∈ s ∪ h.roots.toFinset, h.roots.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (by intros; exact Nat.zero_le _)
    _ = ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ hx
      exact Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using hx)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h
theorem stepanov_sum_hasse_orders_le (h : F[X]) (hh : h ≠ 0)
    (s : Finset F) (orders : F → ℕ)
    (hv : ∀ x ∈ s, ∀ k < orders x, (hasseDeriv k h).eval x = 0) :
    ∑ x ∈ s, orders x ≤ h.natDegree := by
  calc
    ∑ x ∈ s, orders x ≤ ∑ x ∈ s, h.rootMultiplicity x := by
      apply Finset.sum_le_sum
      intro x hx
      exact (le_rootMultiplicity_iff hh).mpr
        ((stepanov_hasse_vanishing_iff_pow_dvd h x (orders x)).mp (hv x hx))
    _ ≤ h.natDegree := stepanov_sum_rootMultiplicity_le h s
theorem stepanov_card_mul_hasse_order_le (h : F[X]) (hh : h ≠ 0)
    (s : Finset F) (ell : ℕ)
    (hv : ∀ x ∈ s, ∀ k < ell, (hasseDeriv k h).eval x = 0) :
    s.card * ell ≤ h.natDegree := by
  simpa using
    stepanov_sum_hasse_orders_le h hh s (fun _ ↦ ell) hv
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovConstraints -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset Module
variable {F : Type*} [Field F]
def stepanovConstraint (f : F[X]) (hf : f ≠ 0) (ell e : ℕ) (a : F)
    (k : ℕ) {J : ℕ} (r s : Fin J → F[X]) : F[X] :=
  ∑ j, (stepanovHasseOperator f hf ell k (r j) +
    a • stepanovHasseOperator f hf (ell + e) k (s j)) * X ^ j.val
theorem stepanovConstraint_degree_lt (f : F[X]) (hf : f ≠ 0)
    (ell e B J k : ℕ) (a : F) (hk : k ≤ ell) (hm : 1 ≤ f.natDegree)
    (hJ : 0 < J) (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (stepanovConstraint f hf ell e a k r s).degree <
      ((B + k * (f.natDegree - 1) + (J - 1) : ℕ) : WithBot ℕ) := by
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro j _
  apply mem_degreeLT.mpr
  rw [degree_mul_X_pow]
  have hr' := stepanovHasseOperator_degree_lt f hf ell k B hk hm (r j) (hr j)
  have hs' := stepanovHasseOperator_degree_lt f hf (ell + e) k B
    (by omega) hm (s j) (hs j)
  have hd := (degree_add_le _ _).trans_lt
    (max_lt hr' ((degree_smul_le a _).trans_lt hs'))
  calc
    _ < ((B + k * (f.natDegree - 1) : ℕ) : WithBot ℕ) + (j.val : WithBot ℕ) :=
      WithBot.add_lt_add_right (by simp) hd
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left (show j.val ≤ J - 1 by omega) _
abbrev StepanovCoefficients (F : Type*) [Field F] (J B : ℕ) :=
  Fin J → degreeLT F B × degreeLT F B
def stepanovConstraintMap (f : F[X]) (hf : f ≠ 0)
    (ell e B J : ℕ) (a : F) (hm : 1 ≤ f.natDegree) (hJ : 0 < J) :
    StepanovCoefficients F J B →ₗ[F]
      (k : Fin ell) → degreeLT F (B + k.val * (f.natDegree - 1) + (J - 1)) where
  toFun v k := ⟨stepanovConstraint f hf ell e a k.val
      (fun j => (v j).1) (fun j => (v j).2),
    mem_degreeLT.mpr (stepanovConstraint_degree_lt f hf ell e B J k.val a
      (Nat.le_of_lt k.is_lt) hm hJ _ _
      (fun j => mem_degreeLT.mp (v j).1.property)
      (fun j => mem_degreeLT.mp (v j).2.property))⟩
  map_add' v w := by
    funext k
    apply Subtype.ext
    simp only [stepanovConstraint, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, map_add, smul_add, add_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  map_smul' c v := by
    funext k
    apply Subtype.ext
    simp only [stepanovConstraint, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Submodule.coe_smul, map_smul, RingHom.id_apply,
      Finset.smul_sum, smul_comm a c]
    apply sum_congr rfl
    intro j _
    rw [← smul_mul_assoc, smul_add]
theorem stepanovCoefficients_finrank (J B : ℕ) :
    finrank F (StepanovCoefficients F J B) = 2 * J * B := by
  have hB : finrank F (degreeLT F B) = B := by
    simpa using (finrank_eq_card_basis (degreeLT.basis F B))
  simp only [StepanovCoefficients, finrank_pi_fintype, finrank_prod, hB, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast
  ring
theorem stepanovConstraints_finrank (ell B J m : ℕ) :
    finrank F ((k : Fin ell) → degreeLT F (B + k.val * (m - 1) + (J - 1))) =
      ∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) := by
  rw [finrank_pi_fintype]
  apply sum_congr rfl
  intro k _
  simpa using (finrank_eq_card_basis
    (degreeLT.basis F (B + k.val * (m - 1) + (J - 1))))
theorem stepanov_exists_coefficients (f : F[X]) (hf : f ≠ 0)
    (ell e B J : ℕ) (a : F) (hm : 1 ≤ f.natDegree) (hJ : 0 < J)
    (hcount : (∑ k : Fin ell, (B + k.val * (f.natDegree - 1) + (J - 1))) <
      2 * J * B) :
    ∃ r s : Fin J → F[X],
      (∀ j, (r j).degree < (B : WithBot ℕ)) ∧
      (∀ j, (s j).degree < (B : WithBot ℕ)) ∧
      (∃ j, r j ≠ 0 ∨ s j ≠ 0) ∧
      ∀ k < ell, stepanovConstraint f hf ell e a k r s = 0 := by
  classical
  let L := stepanovConstraintMap f hf ell e B J a hm hJ
  have hn : ¬ Function.Injective L := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    rw [stepanovCoefficients_finrank, stepanovConstraints_finrank] at hd
    exact (not_lt_of_ge hd) hcount
  have hex : ∃ v, L v = 0 ∧ v ≠ 0 := by
    by_contra h
    apply hn
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv'
    exact h ⟨v, hv, hv'⟩
  obtain ⟨v, hv, hv0⟩ := hex
  refine ⟨(fun j => (v j).1), (fun j => (v j).2),
    (fun j => mem_degreeLT.mp (v j).1.property),
    (fun j => mem_degreeLT.mp (v j).2.property), ?_, ?_⟩
  · by_contra hn
    apply hv0
    funext j
    apply Prod.ext <;> apply Subtype.ext
    · by_contra h
      exact hn ⟨j, Or.inl h⟩
    · by_contra h
      exact hn ⟨j, Or.inr h⟩
  · intro k hk
    have he := congrArg (fun w => ((w ⟨k, hk⟩ :
      degreeLT F (B + k * (f.natDegree - 1) + (J - 1))) : F[X])) hv
    exact he
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovNonzero -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
variable {F : Type*} [Field F]
private theorem stepanov_isSquare_of_sq_mul_eq_sq
    {K : Type*} [Field K] (f r t : K[X]) (hr : r ≠ 0)
    (h : r ^ 2 * f = t ^ 2) : IsSquare f := by
  have hdiv : r ^ 2 ∣ t ^ 2 := ⟨f, h.symm⟩
  obtain ⟨u, hu⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [h, hu]
  ring
theorem stepanov_sq_mul_eq_const_mul_sq
    (f r s : F[X]) (c : F) (hc : c ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (h : r ^ 2 * f = s ^ 2 * C c) : r = 0 ∧ s = 0 := by
  have hr : r = 0 := by
    by_contra hr
    obtain ⟨a, ha⟩ :=
      IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) c)
        (by decide : 0 < 2)
    apply hf
    apply stepanov_isSquare_of_sq_mul_eq_sq
      (f.map (algebraMap F (AlgebraicClosure F)))
      (r.map (algebraMap F (AlgebraicClosure F)))
      (s.map (algebraMap F (AlgebraicClosure F)) * C a)
      (by simpa using hr)
    have hm := congrArg (Polynomial.map (algebraMap F (AlgebraicClosure F))) h
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      mul_pow, ← C_pow, ha] using hm
  refine ⟨hr, ?_⟩
  rw [hr, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  have hs : s ^ 2 = 0 := (mul_eq_zero.mp h.symm).resolve_right (by simpa using hc)
  by_contra hs0
  exact pow_ne_zero 2 hs0 hs
variable [Fintype F]
theorem stepanov_X_card_dvd_pow_sub_const (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.eval 0) := by
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨hprime⟩
  have hd : (X : F[X]) ∣ f - C (f.eval 0) := by
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  have hpow := pow_dvd_pow_of_dvd hd (Fintype.card F)
  have he : (f - C (f.eval 0)) ^ Fintype.card F =
      f ^ Fintype.card F - C (f.eval 0) := by
    rw [hcard, sub_pow_char_pow, ← C_pow, ← hcard, FiniteField.pow_card]
  rwa [he] at hpow
private theorem stepanov_natDegree_le_pred {F : Type*} [Field F] {r : F[X]} {B : ℕ}
    (hr : r.degree < (B : WithBot ℕ)) : r.natDegree ≤ B - 1 := by
  by_cases hzero : r = 0
  · simp [hzero]
  rw [degree_eq_natDegree hzero] at hr
  have hr' : r.natDegree < B := by exact_mod_cast hr
  omega
theorem stepanov_block_eq_zero_of_X_card_dvd
    (f r s : F[X]) (B : ℕ)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : r.degree < (B : WithBot ℕ)) (hs : s.degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hdiv : X ^ Fintype.card F ∣ r + s * f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have he : 2 * ((Fintype.card F - 1) / 2) + 1 = Fintype.card F := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hp : (f ^ ((Fintype.card F - 1) / 2)) ^ 2 * f =
      f ^ Fintype.card F := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hd₁ : X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * f ^ Fintype.card F := by
    have hd := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hdiv (r - s * f ^ ((Fintype.card F - 1) / 2))) f
    convert hd using 1
    rw [← hp]
    ring
  have hd₂ := dvd_mul_of_dvd_right (stepanov_X_card_dvd_pow_sub_const f) (s ^ 2)
  have hd : X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.eval 0) := by
    convert dvd_add hd₁ hd₂ using 1
    ring
  have hrB := stepanov_natDegree_le_pred hr
  have hsB := stepanov_natDegree_le_pred hs
  have hdr : (r ^ 2 * f).natDegree ≤ 2 * (B - 1) + f.natDegree := by
    calc
      _ ≤ (r ^ 2).natDegree + f.natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_pow]; omega
  have hds : (s ^ 2 * C (f.eval 0)).natDegree ≤ 2 * (B - 1) + f.natDegree := by
    calc
      _ ≤ (s ^ 2).natDegree + (C (f.eval 0)).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_pow, natDegree_C]; omega
  have hz : r ^ 2 * f - s ^ 2 * C (f.eval 0) = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hd
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt
      ((natDegree_sub_le _ _).trans (max_le hdr hds)) hB
  exact stepanov_sq_mul_eq_const_mul_sq f r s (f.eval 0) hf0 hf (sub_eq_zero.mp hz)
def stepanovAnsatz (f : F[X]) {J : ℕ} (r s : Fin J → F[X]) : F[X] :=
  ∑ j : Fin J,
    (r j + s j * f ^ ((Fintype.card F - 1) / 2)) * X ^ (j.val * Fintype.card F)
private theorem stepanovAnsatz_succ (f : F[X]) {J : ℕ}
    (r s : Fin (J + 1) → F[X]) :
    stepanovAnsatz f r s =
      r 0 + s 0 * f ^ ((Fintype.card F - 1) / 2) +
        stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) *
          X ^ Fintype.card F := by
  simp [stepanovAnsatz, Fin.sum_univ_succ, Nat.add_mul, pow_add, Finset.sum_mul,
    mul_assoc]
theorem stepanovAnsatz_coefficients_eq_zero
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hz : stepanovAnsatz f r s = 0) : ∀ j, r j = 0 ∧ s j = 0 := by
  induction J with
  | zero => intro j; exact Fin.elim0 j
  | succ J ih =>
      rw [stepanovAnsatz_succ] at hz
      have hdiv : X ^ Fintype.card F ∣
          r 0 + s 0 * f ^ ((Fintype.card F - 1) / 2) := by
        rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      have hzero := stepanov_block_eq_zero_of_X_card_dvd
        f (r 0) (s 0) B hq hf0 hf (hr 0) (hs 0) hB hdiv
      have htail :
          stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) = 0 := by
        have ht :
            stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) *
              X ^ Fintype.card F = 0 := by
          simpa only [hzero.1, hzero.2, zero_mul, zero_add] using hz
        exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ X_ne_zero)
      have ht := ih (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ)
        (fun j => hr j.succ) (fun j => hs j.succ) htail
      intro j
      exact Fin.cases hzero (fun i => ht i) j
theorem stepanovAnsatz_ne_zero
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hne : ∃ j, r j ≠ 0 ∨ s j ≠ 0) : stepanovAnsatz f r s ≠ 0 := by
  intro hz
  have hall := stepanovAnsatz_coefficients_eq_zero f r s hq hf0 hf hr hs hB hz
  obtain ⟨j, hj⟩ := hne
  exact hj.elim (fun h => h (hall j).1) (fun h => h (hall j).2)
theorem stepanov_pow_mul_ansatz_ne_zero
    (f : F[X]) (ell : ℕ) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hne : ∃ j, r j ≠ 0 ∨ s j ≠ 0) :
    f ^ ell * stepanovAnsatz f r s ≠ 0 := by
  have hfne : f ≠ 0 := by
    intro hz
    apply hf0
    simp [hz]
  exact mul_ne_zero (pow_ne_zero ell hfne)
    (stepanovAnsatz_ne_zero f r s hq hf0 hf hr hs hB hne)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovVanishing -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
variable {F : Type*} [Field F] [Fintype F]
theorem stepanov_hasseDeriv_X_card_mul (j k : ℕ)
    (hk : 0 < k) (hkq : k < Fintype.card F) :
    hasseDeriv k ((X : F[X]) ^ (j * Fintype.card F)) = 0 := by
  have hd := stepanov_X_card_dvd_pow_sub_const (((X : F[X]) + C 1) ^ j)
  have hc := (X_pow_dvd_iff.mp hd) k hkq
  have ht : (taylor (1 : F) (X ^ (j * Fintype.card F))).coeff k = 0 := by
    simpa [taylor_X_pow, pow_mul, coeff_sub, coeff_C, coeff_one, Nat.ne_of_gt hk]
      using hc
  have hchoose : ((j * Fintype.card F).choose k : F) = 0 := by
    rw [taylor_coeff, X_pow_eq_monomial, hasseDeriv_monomial] at ht
    simpa using ht
  rw [X_pow_eq_monomial, hasseDeriv_monomial, hchoose, zero_mul, monomial_zero_right]
theorem stepanov_hasseDeriv_mul_X_card_mul (g : F[X]) (j k : ℕ)
    (hkq : k < Fintype.card F) :
    hasseDeriv k (g * X ^ (j * Fintype.card F)) =
      hasseDeriv k g * X ^ (j * Fintype.card F) := by
  classical
  rw [hasseDeriv_mul, Finset.sum_eq_single (k, 0)]
  · simp
  · intro ij hij hne
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hj : 0 < ij.2 := by
      by_contra hn
      have hz : ij.2 = 0 := by omega
      apply hne
      apply Prod.ext <;> simp_all
    rw [stepanov_hasseDeriv_X_card_mul j ij.2 hj (by omega), mul_zero]
  · simp
theorem stepanov_hasseDeriv_pow_mul_ansatz
    (f : F[X]) (hf : f ≠ 0) (ell k : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (hk : k ≤ ell) (hkq : k < Fintype.card F) :
    hasseDeriv k (f ^ ell * stepanovAnsatz f r s) =
      f ^ (ell - k) *
        ∑ j : Fin J,
          (stepanovHasseOperator f hf ell k (r j) +
            stepanovHasseOperator f hf (ell + (Fintype.card F - 1) / 2) k (s j) *
              f ^ ((Fintype.card F - 1) / 2)) * X ^ (j.val * Fintype.card F) := by
  classical
  have he : ell + (Fintype.card F - 1) / 2 - k =
      ell - k + (Fintype.card F - 1) / 2 := by omega
  simp only [stepanovAnsatz, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hblock :
      f ^ ell * ((r j + s j * f ^ ((Fintype.card F - 1) / 2)) *
        X ^ (j.val * Fintype.card F)) =
      (r j * f ^ ell + s j * f ^ (ell + (Fintype.card F - 1) / 2)) *
        X ^ (j.val * Fintype.card F) := by
    rw [pow_add]
    ring
  rw [hblock, stepanov_hasseDeriv_mul_X_card_mul _ _ _ hkq, map_add,
    stepanovHasseOperator_spec f hf ell k,
    stepanovHasseOperator_spec f hf (ell + (Fintype.card F - 1) / 2) k,
    he, pow_add]
  ring
theorem stepanov_hasseDeriv_pow_mul_ansatz_eval
    (f : F[X]) (hf : f ≠ 0) (ell k : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (a x : F)
    (hk : k < ell) (hell : ell ≤ Fintype.card F)
    (hx : f.eval x ^ ((Fintype.card F - 1) / 2) = a) :
    (hasseDeriv k (f ^ ell * stepanovAnsatz f r s)).eval x =
      f.eval x ^ (ell - k) *
        (stepanovConstraint f hf ell ((Fintype.card F - 1) / 2) a k r s).eval x := by
  rw [stepanov_hasseDeriv_pow_mul_ansatz f hf ell k r s (Nat.le_of_lt hk)
    (lt_of_lt_of_le hk hell)]
  simp only [stepanovConstraint, eval_mul, eval_pow, eval_finsetSum, eval_add,
    eval_X, eval_smul, smul_eq_mul, hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_comm j.val, pow_mul, FiniteField.pow_card]
  ring
theorem stepanov_hasseDeriv_pow_mul_eval_zero {F : Type*} [Field F]
    (f g : F[X]) (ell k : ℕ) (x : F) (hk : k < ell) (hx : f.eval x = 0) :
    (hasseDeriv k (f ^ ell * g)).eval x = 0 := by
  obtain ⟨u, hu⟩ := stepanov_pow_dvd_hasseDeriv_mul_pow f g ell k
  rw [mul_comm (f ^ ell) g, hu, eval_mul, eval_pow, hx,
    zero_pow (by omega : ell - k ≠ 0), zero_mul]
theorem stepanov_constraints_imply_hasse_vanishing
    (f : F[X]) (hf : f ≠ 0) (ell : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (a : F) (hell : ell ≤ Fintype.card F)
    (hc : ∀ k < ell,
      stepanovConstraint f hf ell ((Fintype.card F - 1) / 2) a k r s = 0) :
    ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((Fintype.card F - 1) / 2) = a →
      ∀ k < ell, (hasseDeriv k (f ^ ell * stepanovAnsatz f r s)).eval x = 0 := by
  intro x hx k hk
  rcases hx with hx | hx
  · exact stepanov_hasseDeriv_pow_mul_eval_zero f (stepanovAnsatz f r s) ell k x hk hx
  · rw [stepanov_hasseDeriv_pow_mul_ansatz_eval f hf ell k r s a x hk hell hx,
      hc k hk, eval_zero, mul_zero]
private theorem stepanov_degree_mul_lt_add_natDegree {F : Type*} [Field F]
    (p g : F[X]) (B : ℕ) (hp : p.degree < (B : WithBot ℕ)) :
    (p * g).degree < ((B + g.natDegree : ℕ) : WithBot ℕ) := by
  calc
    (p * g).degree ≤ p.degree + g.degree := degree_mul_le p g
    _ ≤ p.degree + (g.natDegree : WithBot ℕ) :=
      add_le_add le_rfl degree_le_natDegree
    _ < (B : WithBot ℕ) + (g.natDegree : WithBot ℕ) :=
      WithBot.add_lt_add_right (by simp) hp
    _ = _ := by rw [Nat.cast_add]
theorem stepanovAnsatz_degree_lt
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (stepanovAnsatz f r s).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F : ℕ) : WithBot ℕ) := by
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro j _
  apply mem_degreeLT.mpr
  have hr' : (r j).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) := by
    apply (hr j).trans_le
    exact_mod_cast Nat.le_add_right B ((Fintype.card F - 1) / 2 * f.natDegree)
  have hs' : (s j * f ^ ((Fintype.card F - 1) / 2)).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) := by
    simpa only [natDegree_pow] using
      stepanov_degree_mul_lt_add_natDegree (s j)
        (f ^ ((Fintype.card F - 1) / 2)) B (hs j)
  have hd := (degree_add_le _ _).trans_lt (max_lt hr' hs')
  rw [degree_mul_X_pow]
  calc
    _ < ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) +
        ((j.val * Fintype.card F : ℕ) : WithBot ℕ) :=
      WithBot.add_lt_add_right WithBot.coe_ne_bot hd
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left
        (Nat.mul_le_mul_right (Fintype.card F) (show j.val ≤ J - 1 by omega)) _
theorem stepanov_pow_mul_ansatz_degree_lt
    (f : F[X]) (ell : ℕ) {J B : ℕ} (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (f ^ ell * stepanovAnsatz f r s).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F + ell * f.natDegree : ℕ) : WithBot ℕ) := by
  rw [mul_comm]
  simpa only [natDegree_pow] using
    stepanov_degree_mul_lt_add_natDegree (stepanovAnsatz f r s) (f ^ ell)
      (B + (Fintype.card F - 1) / 2 * f.natDegree + (J - 1) * Fintype.card F)
      (stepanovAnsatz_degree_lt f r s hr hs)
theorem stepanov_exists_auxiliary_polynomial
    (f : F[X]) (ell B J : ℕ) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 1 ≤ f.natDegree) (hJ : 0 < J) (hell : ell ≤ Fintype.card F)
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hcount : (∑ k : Fin ell, (B + k.val * (f.natDegree - 1) + (J - 1))) <
      2 * J * B) :
    ∃ h : F[X], h ≠ 0 ∧
      h.degree < ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F + ell * f.natDegree : ℕ) : WithBot ℕ) ∧
      ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((Fintype.card F - 1) / 2) = a →
        ∀ k < ell, (hasseDeriv k h).eval x = 0 := by
  have hfne : f ≠ 0 := by
    intro hz
    apply hf0
    simp [hz]
  obtain ⟨r, s, hr, hs, hne, hc⟩ :=
    stepanov_exists_coefficients f hfne ell ((Fintype.card F - 1) / 2) B J a hm hJ hcount
  exact ⟨f ^ ell * stepanovAnsatz f r s,
    stepanov_pow_mul_ansatz_ne_zero f ell r s hq hf0 hf hr hs hB hne,
    stepanov_pow_mul_ansatz_degree_lt f ell r s hr hs,
    stepanov_constraints_imply_hasse_vanishing f hfne ell r s a hell hc⟩
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovParameters -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
def stepanovEll (q : ℕ) : ℕ := ⌈Real.sqrt (q : ℝ)⌉₊
def stepanovB (q m : ℕ) : ℕ := ⌈((q : ℝ) - m) / 2⌉₊
def stepanovJ (q m ell : ℕ) : ℕ :=
  ⌈(ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q⌉₊
theorem stepanov_equation_count_real (ell B J m : ℕ)
    (hell : 0 < ell) (hJ : 0 < J) (hm : 1 ≤ m) :
    ((∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) : ℕ) : ℝ) =
      (ell : ℝ) * (B + J - 1) +
        (ell : ℝ) * (ell - 1) / 2 * (m - 1) := by
  have hsum : (∑ k : Fin ell, (k.val : ℝ)) * 2 =
      (ell : ℝ) * (ell - 1) := by
    have h := Finset.sum_range_id_mul_two ell
    rw [← Fin.sum_univ_eq_sum_range] at h
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hell)), Nat.cast_one] using h'
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hJ)),
    Nat.cast_sub hm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith
theorem stepanovEll_bounds {q : ℕ} (hq : 18 < q) :
    0 < stepanovEll q ∧ 3 * stepanovEll q ≤ q ∧ q ≤ stepanovEll q ^ 2 := by
  have hqR : (19 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hs2 := Real.sq_sqrt hq0
  have helo := Nat.le_ceil (Real.sqrt (q : ℝ))
  have hehi := Nat.ceil_lt_add_one hs0
  have hsbound : Real.sqrt (q : ℝ) + 1 ≤ (q : ℝ) / 3 := by
    have hsq : (q : ℝ) ≤ ((q : ℝ) / 3 - 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqR) hq0]
    nlinarith
  have helpos : 0 < stepanovEll q := by
    apply Nat.ceil_pos.mpr
    positivity
  refine ⟨helpos, ?_, ?_⟩
  · have : (3 : ℝ) * stepanovEll q ≤ q := by
      dsimp [stepanovEll]
      linarith
    exact_mod_cast this
  · have : (q : ℝ) ≤ (stepanovEll q : ℝ) ^ 2 := by
      dsimp [stepanovEll]
      nlinarith
    exact_mod_cast this
theorem stepanovB_bounds {q m : ℕ} (hmq : m < q) :
    0 < stepanovB q m ∧
      ((q : ℝ) - m) / 2 ≤ stepanovB q m ∧
      (stepanovB q m : ℝ) < ((q : ℝ) - m) / 2 + 1 ∧
      2 * (stepanovB q m - 1) + m < q := by
  have hmqR : (m : ℝ) < q := by exact_mod_cast hmq
  have ht : 0 < ((q : ℝ) - m) / 2 := by linarith
  have hpos : 0 < stepanovB q m := Nat.ceil_pos.mpr ht
  have hlo := Nat.le_ceil (((q : ℝ) - m) / 2)
  have hhi := Nat.ceil_lt_add_one (le_of_lt ht)
  refine ⟨hpos, hlo, hhi, ?_⟩
  have hcast : ((stepanovB q m - 1 : ℕ) : ℝ) = stepanovB q m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos)), Nat.cast_one]
  have : (2 : ℝ) * ((stepanovB q m - 1 : ℕ) : ℝ) + m < q := by
    rw [hcast]
    dsimp [stepanovB]
    linarith
  exact_mod_cast this
theorem stepanov_parameters_count {q m ell : ℕ}
    (hm : 3 ≤ m) (hmq : 6 * m < q)
    (hell : 0 < ell) (hellq : 3 * ell ≤ q) :
    0 < stepanovJ q m ell ∧
      (∑ k : Fin ell,
        (stepanovB q m + k.val * (m - 1) + (stepanovJ q m ell - 1))) <
        2 * stepanovJ q m ell * stepanovB q m := by
  let B := stepanovB q m
  let J := stepanovJ q m ell
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmqR : (6 : ℝ) * m < q := by exact_mod_cast hmq
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hellqR : (3 : ℝ) * ell ≤ q := by exact_mod_cast hellq
  have hu : 0 < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q := by positivity
  have hJ : 0 < J := Nat.ceil_pos.mpr hu
  have hJlo : (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q ≤ J :=
    Nat.le_ceil _
  obtain ⟨_, hBlo, hBhi, _⟩ := stepanovB_bounds (show m < q by omega)
  change ((q : ℝ) - m) / 2 ≤ (B : ℝ) at hBlo
  change (B : ℝ) < ((q : ℝ) - m) / 2 + 1 at hBhi
  have hJshift : 0 ≤ (J : ℝ) - (ell : ℝ) / 2 := by
    have : 0 ≤ (ell : ℝ) ^ 2 * m / q := by positivity
    linarith
  have hhalf : (q : ℝ) / 2 ≤ q - m - ell := by linarith
  have hshiftq : (ell : ℝ) ^ 2 * m ≤ ((J : ℝ) - (ell : ℝ) / 2) * q :=
    (div_le_iff₀ hq).mp (by linarith)
  have hshift := mul_le_mul_of_nonneg_left hhalf hJshift
  have hdimension :
      (ell : ℝ) * (((q : ℝ) - m) / 2 + J) +
        (ell : ℝ) ^ 2 / 2 * (m - 1) ≤ (J : ℝ) * (q - m) := by
    nlinarith only [hshiftq, hshift]
  have hcountReal := stepanov_equation_count_real ell B J m hell hJ (by omega)
  have hupper :
      ((∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) : ℕ) : ℝ) <
        (ell : ℝ) * (((q : ℝ) - m) / 2 + J) +
          (ell : ℝ) ^ 2 / 2 * (m - 1) := by
    have hmul := mul_lt_mul_of_pos_left hBhi hellR
    have hpay : 0 ≤ (ell : ℝ) * (m - 1) :=
      mul_nonneg (le_of_lt hellR) (by linarith)
    nlinarith only [hcountReal, hmul, hpay]
  have hlower : (J : ℝ) * (q - m) ≤ 2 * J * B := by
    have hmul := mul_le_mul_of_nonneg_left hBlo (show 0 ≤ (2 : ℝ) * J by positivity)
    nlinarith only [hmul]
  refine ⟨hJ, ?_⟩
  have := hupper.trans_le (hdimension.trans hlower)
  exact_mod_cast this
theorem stepanov_parameters_degree {q m ell : ℕ}
    (hm : 3 ≤ m) (hmq : 6 * m < q)
    (hell : 0 < ell) (hellq : 3 * ell ≤ q) (hqsq : q ≤ ell ^ 2) :
    ((stepanovB q m + (q - 1) / 2 * m + (stepanovJ q m ell - 1) * q +
      ell * m : ℕ) : ℝ) <
      (ell : ℝ) * ((q : ℝ) / 2 + 2 * m * ell) := by
  let B := stepanovB q m
  let J := stepanovJ q m ell
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hellqR : (3 : ℝ) * ell ≤ q := by exact_mod_cast hellq
  have hqsqR : (q : ℝ) ≤ (ell : ℝ) ^ 2 := by exact_mod_cast hqsq
  have hu : 0 < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q := by positivity
  have hJ : 0 < J := Nat.ceil_pos.mpr hu
  have hJhi : (J : ℝ) < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q + 1 :=
    Nat.ceil_lt_add_one (le_of_lt hu)
  have hBhi : (B : ℝ) < ((q : ℝ) - m) / 2 + 1 :=
    (stepanovB_bounds (show m < q by omega)).2.2.1
  have hJmul : ((J : ℝ) - 1) * q <
      (ell : ℝ) / 2 * q + (ell : ℝ) ^ 2 * m := by
    have h := (lt_div_iff₀ hq).mp
      (show (J : ℝ) - 1 - (ell : ℝ) / 2 < (ell : ℝ) ^ 2 * m / q by linarith)
    nlinarith only [h]
  have hhalf : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (show 2 * ((q - 1) / 2) ≤ q by omega)
  have hhalfM := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ m by positivity)
  have hellM := mul_le_mul_of_nonneg_right hellqR (show (0 : ℝ) ≤ m by positivity)
  have hmqnonneg : 0 ≤ (q : ℝ) * (m - 3) := by positivity
  have hD :
      ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) =
        (B : ℝ) + (((q - 1) / 2 : ℕ) : ℝ) * m +
          ((J : ℝ) - 1) * q + (ell : ℝ) * m := by
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hJ))]
    rfl
  have hbudget :
      ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) <
        (m : ℝ) * q + (ell : ℝ) * q / 2 + (ell : ℝ) ^ 2 * m := by
    nlinarith only [hD, hBhi, hJmul, hhalfM, hellM, hmqnonneg, hmR]
  have hsqM := mul_le_mul_of_nonneg_right hqsqR (show (0 : ℝ) ≤ m by positivity)
  change ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) < _
  nlinarith only [hbudget, hsqM]
structure StepanovParameterBounds (q m ell B J : ℕ) : Prop where
  ell_pos : 0 < ell
  ell_le_card : ell ≤ q
  three_mul_ell_le : 3 * ell ≤ q
  card_le_ell_sq : q ≤ ell ^ 2
  B_pos : 0 < B
  J_pos : 0 < J
  coefficient_bound : 2 * (B - 1) + m < q
  equation_count_lt :
    (∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1))) < 2 * J * B
  degree_budget :
    ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) <
      (ell : ℝ) * ((q : ℝ) / 2 + 2 * m * ell)
theorem stepanov_integer_parameters (q m : ℕ) (hm : 3 ≤ m) (hmq : 6 * m < q) :
    StepanovParameterBounds q m (stepanovEll q) (stepanovB q m)
      (stepanovJ q m (stepanovEll q)) := by
  obtain ⟨hell, hellq, hqsq⟩ := stepanovEll_bounds (show 18 < q by omega)
  obtain ⟨hB, _, _, hBq⟩ := stepanovB_bounds (show m < q by omega)
  obtain ⟨hJ, hcount⟩ := stepanov_parameters_count hm hmq hell hellq
  exact ⟨hell, by omega, hellq, hqsq, hB, hJ, hBq, hcount,
    stepanov_parameters_degree hm hmq hell hellq hqsq⟩
theorem stepanov_exists_auxiliary_polynomial_of_large_card
    {F : Type*} [Field F] [Fintype F] (f : F[X]) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    let q := Fintype.card F
    let ell := stepanovEll q
    let B := stepanovB q f.natDegree
    let J := stepanovJ q f.natDegree ell
    ∃ h : F[X], h ≠ 0 ∧
      h.degree < ((B + (q - 1) / 2 * f.natDegree +
        (J - 1) * q + ell * f.natDegree : ℕ) : WithBot ℕ) ∧
      (h.natDegree : ℝ) < (ell : ℝ) * ((q : ℝ) / 2 + 2 * f.natDegree * ell) ∧
      ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((q - 1) / 2) = a →
        ∀ k < ell, (hasseDeriv k h).eval x = 0 := by
  dsimp only
  have hp := stepanov_integer_parameters (Fintype.card F) f.natDegree hm hmq
  obtain ⟨h, hnz, hdeg, hvan⟩ := stepanov_exists_auxiliary_polynomial f
    (stepanovEll (Fintype.card F)) (stepanovB (Fintype.card F) f.natDegree)
    (stepanovJ (Fintype.card F) f.natDegree (stepanovEll (Fintype.card F)))
    a hq hf0 hf (by omega) hp.J_pos hp.ell_le_card hp.coefficient_bound
    hp.equation_count_lt
  refine ⟨h, hnz, hdeg, ?_, hvan⟩
  have hnat := (natDegree_lt_iff_degree_lt hnz).mpr hdeg
  have hreal :
      (h.natDegree : ℝ) <
        ((stepanovB (Fintype.card F) f.natDegree +
          (Fintype.card F - 1) / 2 * f.natDegree +
          (stepanovJ (Fintype.card F) f.natDegree (stepanovEll (Fintype.card F)) - 1) *
            Fintype.card F + stepanovEll (Fintype.card F) * f.natDegree : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans hp.degree_budget
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovPointCount -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def stepanovLocus (f : F[X]) (a : F) : Finset F :=
  Finset.univ.filter fun x => f.eval x = 0 ∨
    f.eval x ^ ((Fintype.card F - 1) / 2) = a
theorem stepanov_locus_card_lt (f : F[X]) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    ((stepanovLocus f a).card : ℝ) < (Fintype.card F : ℝ) / 2 +
      2 * f.natDegree * stepanovEll (Fintype.card F) := by
  classical
  obtain ⟨h, hnz, _, hdeg, hvan⟩ :=
    stepanov_exists_auxiliary_polynomial_of_large_card f a hq hf0 hf hm hmq
  have hroot := stepanov_card_mul_hasse_order_le h hnz (stepanovLocus f a)
    (stepanovEll (Fintype.card F)) (fun x hx => hvan x
      (by simpa only [stepanovLocus, mem_filter, mem_univ, true_and] using hx))
  have hell := (stepanov_integer_parameters (Fintype.card F) f.natDegree hm hmq).ell_pos
  have hrootR : ((stepanovLocus f a).card : ℝ) *
      (stepanovEll (Fintype.card F) : ℝ) ≤ h.natDegree := by exact_mod_cast hroot
  have hellR : (0 : ℝ) < stepanovEll (Fintype.card F) := by exact_mod_cast hell
  nlinarith
private theorem stepanov_char_ne_two {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h
  have hc := FiniteField.even_card_of_char_two h
  obtain ⟨k, hk⟩ := hq
  omega
private theorem stepanov_quadraticChar_locus_bounds (f : F[X])
    (hq : Odd (Fintype.card F)) (x : F) :
    (quadraticChar F (f.eval x) : ℝ) ≤
        2 * (if x ∈ stepanovLocus f 1 then 1 else 0 : ℝ) - 1 ∧
      1 - 2 * (if x ∈ stepanovLocus f (-1) then 1 else 0 : ℝ) ≤
        (quadraticChar F (f.eval x) : ℝ) := by
  classical
  have he : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hp := quadraticChar_eq_pow_of_char_ne_two' (stepanov_char_ne_two hq) (f.eval x)
  rw [he] at hp
  by_cases hz : f.eval x = 0
  · simp [stepanovLocus, hz]
  rcases quadraticChar_dichotomy hz with h | h
  · have hx : x ∈ stepanovLocus f 1 := by
      simp only [stepanovLocus, mem_filter, mem_univ, true_and]
      right
      simpa [h] using hp.symm
    rw [h, if_pos hx]
    norm_num
    split_ifs <;> norm_num
  · have hx : x ∈ stepanovLocus f (-1) := by
      simp only [stepanovLocus, mem_filter, mem_univ, true_and]
      right
      simpa [h] using hp.symm
    rw [h, if_pos hx]
    norm_num
    split_ifs <;> norm_num
theorem stepanov_quadraticChar_sum_bound_of_eval_zero_ne (f : F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| <
      4 * f.natDegree * stepanovEll (Fintype.card F) := by
  classical
  have hp := stepanov_locus_card_lt f 1 hq hf0 hf hm hmq
  have hn := stepanov_locus_card_lt f (-1) hq hf0 hf hm hmq
  have hu := sum_le_sum (s := (univ : Finset F))
    (fun x _ => (stepanov_quadraticChar_locus_bounds f hq x).1)
  have hl := sum_le_sum (s := (univ : Finset F))
    (fun x _ => (stepanov_quadraticChar_locus_bounds f hq x).2)
  have hi (a : F) :
      (∑ x : F, (if x ∈ stepanovLocus f a then 1 else 0 : ℝ)) =
        (stepanovLocus f a).card := by simp
  simp only [sum_sub_distrib, ← mul_sum, hi, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at hu hl
  rw [abs_lt]
  constructor <;> linarith
def stepanovPointCount (f : F[X]) : ℕ :=
  (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = f.eval xy.1).card
theorem stepanovPointCount_eq (f : F[X]) (hq : Odd (Fintype.card F)) :
    (stepanovPointCount f : ℝ) =
      Fintype.card F + ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
  classical
  have hfiber (x : F) :
      ((univ.filter fun y : F => y ^ 2 = f.eval x).card : ℝ) =
        (quadraticChar F (f.eval x) : ℝ) + 1 := by
    have h := quadraticChar_card_sqrts (stepanov_char_ne_two hq) (f.eval x)
    simp only [Set.toFinset_ofPred] at h
    exact_mod_cast h
  have hsum : stepanovPointCount f =
      ∑ x : F, (univ.filter fun y : F => y ^ 2 = f.eval x).card := by
    simp only [stepanovPointCount, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  rw [hsum, Nat.cast_sum]
  simp only [hfiber, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring
theorem stepanov_pointCount_bound_of_eval_zero_ne (f : F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    |(stepanovPointCount f : ℝ) - Fintype.card F| <
      4 * f.natDegree * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  rw [stepanovPointCount_eq f hq, add_sub_cancel_left]
  exact stepanov_quadraticChar_sum_bound_of_eval_zero_ne f hq hf0 hf hm hmq
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosCurve -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset
section Algebra
variable {K : Type*} [Field K]
def harcosCurvePolynomial (p : ℕ) (a b : K) : K[X] :=
  (X ^ p - X) ^ 2 - C (4 * a * b)
theorem harcosCurvePolynomial_eval (p : ℕ) (a b x : K) :
    (harcosCurvePolynomial p a b).eval x = (x ^ p - x) ^ 2 - 4 * a * b := by
  simp [harcosCurvePolynomial]
theorem harcosCurvePolynomial_eval_zero (p : ℕ) (hp : 0 < p) (a b : K) :
    (harcosCurvePolynomial p a b).eval 0 = -(4 * a * b) := by
  simp [harcosCurvePolynomial_eval, hp.ne']
theorem harcosCurvePolynomial_natDegree (p : ℕ) (hp : 1 < p) (a b : K) :
    (harcosCurvePolynomial p a b).natDegree = 2 * p := by
  have hdeg : ((X : K[X]) ^ p - X).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp
  simp only [harcosCurvePolynomial, natDegree_sub_C, natDegree_pow, hdeg]
theorem harcosCurvePolynomial_eval_zero_ne (p : ℕ) (hp : 0 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (harcosCurvePolynomial p a b).eval 0 ≠ 0 := by
  rw [harcosCurvePolynomial_eval_zero p hp]
  have hfour : (4 : K) ≠ 0 := by
    have := mul_ne_zero htwo htwo
    norm_num at this ⊢
    exact this
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hfour ha) hb)
theorem harcosCurvePolynomial_not_isSquare (p : ℕ) (hp : 1 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare (harcosCurvePolynomial p a b) := by
  rintro ⟨g, hg⟩
  have hc : (4 * a * b : K) ≠ 0 := by
    have hfour : (4 : K) ≠ 0 := by
      have := mul_ne_zero htwo htwo
      norm_num at this ⊢
      exact this
    exact mul_ne_zero (mul_ne_zero hfour ha) hb
  have hprod : (X ^ p - X - g) * (X ^ p - X + g) = C (4 * a * b) := by
    have he : (X ^ p - X : K[X]) ^ 2 - C (4 * a * b) = g * g := hg
    linear_combination he
  have hnz : (X ^ p - X - g) * (X ^ p - X + g) ≠ 0 := by
    rw [hprod]
    exact C_ne_zero.mpr hc
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (mul_ne_zero_iff.mp hnz).1 (mul_ne_zero_iff.mp hnz).2,
    natDegree_C] at hd
  have hm := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X - g) (n := p) (by omega)
  have hp' := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X + g) (n := p) (by omega)
  have hp1 : 1 ≠ p := by omega
  simp [coeff_sub, coeff_add, coeff_X_pow, coeff_X, hp1] at hm hp'
  apply htwo
  linear_combination hm + hp'
theorem harcosCurvePolynomial_geometrically_not_isSquare
    (p : ℕ) (hp : 1 < p) (htwo : (2 : K) ≠ 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare ((harcosCurvePolynomial p a b).map
      (algebraMap K (AlgebraicClosure K))) := by
  have hi := (algebraMap K (AlgebraicClosure K)).injective
  have ht : (2 : AlgebraicClosure K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ hi).mpr htwo
  simpa [harcosCurvePolynomial, map_ofNat] using
    harcosCurvePolynomial_not_isSquare p hp ht
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)
      ((map_ne_zero_iff _ hi).mpr ha) ((map_ne_zero_iff _ hi).mpr hb)
end Algebra
section FiniteField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def harcosCurvePointCount (p : ℕ) (a b : F) : ℕ :=
  (univ.filter fun xy : F × F =>
    xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b).card
theorem harcosCurvePointCount_eq_stepanovPointCount (p : ℕ) (a b : F) :
    harcosCurvePointCount p a b = stepanovPointCount (harcosCurvePolynomial p a b) := by
  simp only [harcosCurvePointCount, stepanovPointCount, harcosCurvePolynomial_eval]
theorem harcos_curve_pointCount_bound (p : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : 12 * p < Fintype.card F) :
    |(harcosCurvePointCount p a b : ℝ) - Fintype.card F| <
      8 * p * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ht : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  have hodd : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    simpa only [ringChar.eq F p] using hp2
  have hdeg := harcosCurvePolynomial_natDegree p (by omega) a b
  have h := stepanov_pointCount_bound_of_eval_zero_ne (harcosCurvePolynomial p a b)
    hodd (harcosCurvePolynomial_eval_zero_ne p (by omega) ht a b ha hb)
    (harcosCurvePolynomial_geometrically_not_isSquare p (by omega) ht a b ha hb)
    (by omega) (by omega)
  rw [← harcosCurvePointCount_eq_stepanovPointCount, hdeg] at h
  convert h using 1
  push_cast
  ring
theorem harcos_twelve_mul_lt_pow (p n : ℕ) (hp : 3 ≤ p) (hn : 4 ≤ n) :
    12 * p < p ^ n := by
  have h2 : 9 ≤ p ^ 2 := by nlinarith
  have h3 : 27 ≤ p ^ 3 := by nlinarith
  have h4 : 12 * p < p ^ 4 := by nlinarith
  exact h4.trans_le (pow_le_pow_right₀ (by omega) hn)
theorem harcos_curve_pointCount_bound_of_card_eq_pow (p n : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    |(harcosCurvePointCount p a b : ℝ) - (p : ℝ) ^ n| <
      8 * p * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : 12 * p < Fintype.card F := by
    rw [hcard]
    exact harcos_twelve_mul_lt_pow p n hp3 hn
  simpa only [hcard, Nat.cast_pow] using
    harcos_curve_pointCount_bound p hp hp2 a b ha hb hq
end FiniteField
section Translation
variable {K : Type*} [Field K]
end Translation
section FiniteField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
end FiniteField
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosTrace -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset
section Trace
variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
def harcosArtinSchreier : L →ₗ[K] L :=
  (FiniteField.frobeniusAlgHom K L).toLinearMap - LinearMap.id
@[simp]
theorem harcosArtinSchreier_apply (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] (x : L) :
    harcosArtinSchreier K L x = x ^ Fintype.card K - x := rfl
theorem harcos_trace_pow_card (x : L) :
    Algebra.trace K L (x ^ Fintype.card K) = Algebra.trace K L x :=
  Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x
theorem harcos_trace_artinSchreier (x : L) :
    Algebra.trace K L (harcosArtinSchreier K L x) = 0 := by
  rw [harcosArtinSchreier_apply, map_sub, harcos_trace_pow_card, sub_self]
theorem harcos_pow_card_eq_self_iff (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] (x : L) :
    x ^ Fintype.card K = x ↔ ∃ c : K, algebraMap K L c = x := by
  classical
  have hr := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := (X ^ Fintype.card K - X : K[X])) (algebraMap K L).injective
    (by rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]; rfl)
  have hn := FiniteField.X_pow_card_sub_X_ne_zero L (Fintype.one_lt_card (α := K))
  have hm : (X ^ Fintype.card K - X : L[X]).roots =
      (univ.val : Multiset K).map (algebraMap K L) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      FiniteField.roots_X_pow_card_sub_X] using hr.symm
  rw [← sub_eq_zero, ← show
    (X ^ Fintype.card K - X : L[X]).IsRoot x ↔
      x ^ Fintype.card K - x = 0 by simp [Polynomial.IsRoot],
    ← Polynomial.mem_roots hn, hm]
  simp
theorem harcos_artinSchreier_ker (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] :
    (harcosArtinSchreier K L).ker = (Algebra.linearMap K L).range := by
  ext x
  simp only [LinearMap.mem_ker, harcosArtinSchreier_apply, sub_eq_zero,
    LinearMap.mem_range, Algebra.linearMap_apply, harcos_pow_card_eq_self_iff]
theorem harcos_artinSchreier_ker_finrank (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] :
    Module.finrank K (harcosArtinSchreier K L).ker = 1 := by
  rw [harcos_artinSchreier_ker,
    LinearMap.finrank_range_of_inj (algebraMap K L).injective]
  exact Module.finrank_self K
theorem harcos_artinSchreier_range :
    (harcosArtinSchreier K L).range = (Algebra.trace K L).ker := by
  have hle : (harcosArtinSchreier K L).range ≤ (Algebra.trace K L).ker := by
    rintro _ ⟨x, rfl⟩
    exact harcos_trace_artinSchreier K L x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have ha := LinearMap.finrank_range_add_finrank_ker (harcosArtinSchreier K L)
  have ht := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [harcos_artinSchreier_ker_finrank] at ha
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L)] at ht
  simp only [finrank_top, Module.finrank_self] at ht
  omega
theorem harcos_artinSchreier_exists_iff (c : L) :
    (∃ x : L, x ^ Fintype.card K - x = c) ↔ Algebra.trace K L c = 0 := by
  change c ∈ (harcosArtinSchreier K L).range ↔ c ∈ (Algebra.trace K L).ker
  rw [harcos_artinSchreier_range]
theorem harcos_artinSchreier_fiber_card [DecidableEq L] [DecidableEq K] (c : L) :
    (univ.filter fun x : L => x ^ Fintype.card K - x = c).card =
      if Algebra.trace K L c = 0 then Fintype.card K else 0 := by
  classical
  change (univ.filter fun x : L => harcosArtinSchreier K L x = c).card = _
  by_cases hc : Algebra.trace K L c = 0
  · rw [if_pos hc]
    obtain ⟨r, hr⟩ := (harcos_artinSchreier_exists_iff K L c).mpr hc
    change harcosArtinSchreier K L r = c at hr
    have hcard : (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card =
        Fintype.card K := by
      simpa only [harcos_artinSchreier_ker_finrank, pow_one,
        Fintype.card_subtype, LinearMap.mem_ker] using
        (Module.card_eq_pow_finrank (K := K) (V := (harcosArtinSchreier K L).ker))
    calc
      _ = (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card := by
        refine card_nbij' (fun x : L => x - r) (fun x : L => x + r) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_sub, hx, hr, sub_self]
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_add, hx, hr, zero_add]
        · intro x _
          exact sub_add_cancel x r
        · intro x _
          exact add_sub_cancel_right x r
      _ = Fintype.card K := hcard
  · rw [if_neg hc]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hc ((harcos_artinSchreier_exists_iff K L c).mp ⟨x, hx⟩)
end Trace
section ChangeOfVariables
variable {F : Type*} [Field F]
theorem harcos_artinSchreier_eq_iff_quadratic (s a b t : F) (ht : t ≠ 0) :
    s = a * t + b / t ↔ a * t ^ 2 - s * t + b = 0 := by
  constructor
  · intro h
    have h' := (eq_div_iff ht).mp (show s - a * t = b / t by rw [h]; ring)
    linear_combination -h'
  · intro h
    have h' : (s - a * t) * t = b := by linear_combination -h
    have := (eq_div_iff ht).mpr h'
    linear_combination this
theorem harcos_square_iff_quadratic (htwo : (2 : F) ≠ 0)
    (s a b t : F) (ha : a ≠ 0) :
    (2 * a * t - s) ^ 2 = s ^ 2 - 4 * a * b ↔
      a * t ^ 2 - s * t + b = 0 := by
  have hfour : (4 : F) ≠ 0 := by
    have h := mul_ne_zero htwo htwo
    norm_num at h ⊢
    exact h
  constructor
  · intro h
    have h' : (4 * a) * (a * t ^ 2 - s * t + b) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hfour ha)
  · intro h
    linear_combination 4 * a * h
theorem harcos_quadratic_parameter_nonzero (s a b t : F) (hb : b ≠ 0)
    (h : a * t ^ 2 - s * t + b = 0) : t ≠ 0 := by
  intro ht
  apply hb
  simpa only [ht, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add] using h
theorem harcos_curve_parameter_inverse (htwo : (2 : F) ≠ 0)
    (s a y : F) (ha : a ≠ 0) :
    2 * a * ((y + s) / (2 * a)) - s = y := by
  field_simp [htwo, ha]
  ring
def harcosCurveArtinSchreierEquiv (p : ℕ) (htwo : (2 : F) ≠ 0)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    {xt : F × Fˣ // xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)} ≃
      {xy : F × F // xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b} :=
  Equiv.ofBijective
    (fun xt => ⟨(xt.1.1, 2 * a * (xt.1.2 : F) - (xt.1.1 ^ p - xt.1.1)),
      (harcos_square_iff_quadratic htwo _ a b _ ha).mpr
        ((harcos_artinSchreier_eq_iff_quadratic _ a b _ (Units.ne_zero _)).mp xt.2)⟩)
    (by
      constructor
      · intro xt xu h
        apply Subtype.ext
        have hx := congrArg (fun z => z.1.1) h
        have hy := congrArg (fun z => z.1.2) h
        dsimp only at hx hy
        apply Prod.ext hx
        apply Units.val_injective
        rw [hx] at hy
        have hmul : (2 * a) * (xt.1.2 : F) = (2 * a) * (xu.1.2 : F) := by
          linear_combination hy
        exact mul_left_cancel₀ (mul_ne_zero htwo ha) hmul
      · intro xy
        let s := xy.1.1 ^ p - xy.1.1
        let t := (xy.1.2 + s) / (2 * a)
        have hinv : 2 * a * t - s = xy.1.2 :=
          harcos_curve_parameter_inverse htwo s a xy.1.2 ha
        have hquad : a * t ^ 2 - s * t + b = 0 := by
          apply (harcos_square_iff_quadratic htwo s a b t ha).mp
          rw [hinv]
          exact xy.2
        have ht := harcos_quadratic_parameter_nonzero s a b t hb hquad
        refine ⟨⟨(xy.1.1, Units.mk0 t ht), ?_⟩, ?_⟩
        · exact (harcos_artinSchreier_eq_iff_quadratic s a b t ht).mpr hquad
        · apply Subtype.ext
          exact Prod.ext rfl hinv)
end ChangeOfVariables
section Counts
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem harcosCurvePointCount_eq_artinSchreier_pairCount
    (p : ℕ) (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      (univ.filter fun xt : F × Fˣ =>
        xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)).card := by
  classical
  simpa only [Fintype.card_subtype, harcosCurvePointCount] using
    (Fintype.card_congr (harcosCurveArtinSchreierEquiv p htwo a b ha hb)).symm
theorem harcosCurvePointCount_eq_card_mul_traceZero
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra K F]
    (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount (Fintype.card K) a b =
      Fintype.card K *
        (univ.filter fun t : Fˣ =>
          Algebra.trace K F (a * (t : F) + b / (t : F)) = 0).card := by
  classical
  rw [harcosCurvePointCount_eq_artinSchreier_pairCount _ htwo a b ha hb]
  calc
    _ = ∑ t : Fˣ, (univ.filter fun x : F =>
        x ^ Fintype.card K - x = a * (t : F) + b / (t : F)).card := by
      simp only [card_filter, Fintype.sum_prod_type]
      exact sum_comm
    _ = ∑ t : Fˣ, if Algebra.trace K F (a * (t : F) + b / (t : F)) = 0
        then Fintype.card K else 0 := by
      apply sum_congr rfl
      intro t _
      exact harcos_artinSchreier_fiber_card K F _
    _ = _ := by
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp
theorem harcosCurvePointCount_eq_prime_mul_traceZero (p : ℕ) [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] (hp2 : p ≠ 2)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      p * (univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F (a * (t : F) + b * (t : F)⁻¹) = 0).card := by
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  simpa only [ZMod.card, div_eq_mul_inv] using
    harcosCurvePointCount_eq_card_mul_traceZero (ZMod p) htwo a b ha hb
end Counts
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosCharacter -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable (p : ℕ) [Fact p.Prime]
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
def harcosTraceKloosterman (a b m : ZMod p) : ℂ :=
  ∑ t : Fˣ, ZMod.stdAddChar (m * Algebra.trace (ZMod p) F
    (algebraMap (ZMod p) F a * (t : F) +
      algebraMap (ZMod p) F b * (t : F)⁻¹))
theorem harcosTraceKloosterman_zero (a b : ZMod p) :
    harcosTraceKloosterman p F a b 0 = Fintype.card Fˣ := by
  simp [harcosTraceKloosterman]
theorem harcosTraceKloosterman_frequency_sum (a b : ZMod p) :
    ∑ m : ZMod p, harcosTraceKloosterman p F a b m =
      (p : ℂ) * ((univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b * (t : F)⁻¹) = 0).card : ℂ) := by
  unfold harcosTraceKloosterman
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  rw [card_filter, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp
theorem harcosTraceKloosterman_sum_eq_curve [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ m : ZMod p, harcosTraceKloosterman p F a b m =
      (harcosCurvePointCount p (algebraMap (ZMod p) F a)
        (algebraMap (ZMod p) F b) : ℂ) := by
  rw [harcosTraceKloosterman_frequency_sum,
    harcosCurvePointCount_eq_prime_mul_traceZero p hp2 _ _
      (fun h => ha ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm)))
      (fun h => hb ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))),
    Nat.cast_mul]
theorem harcosTraceKloosterman_nonzero_sum_eq_curve [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ m ∈ (univ : Finset (ZMod p)).erase 0, harcosTraceKloosterman p F a b m =
      (harcosCurvePointCount p (algebraMap (ZMod p) F a)
        (algebraMap (ZMod p) F b) : ℂ) - (Fintype.card F : ℂ) + 1 := by
  have h := sum_erase_add (univ : Finset (ZMod p))
    (fun m => harcosTraceKloosterman p F a b m) (mem_univ 0)
  rw [harcosTraceKloosterman_sum_eq_curve p F hp2 a b ha hb,
    harcosTraceKloosterman_zero, Fintype.card_units,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Fintype.card F))),
    Nat.cast_one] at h
  linear_combination h
theorem harcosTraceKloosterman_nonzero_sum_bound [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosTraceKloosterman p F a b m‖ ≤
        8 * (p : ℝ) * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ + 1 := by
  have ha' : algebraMap (ZMod p) F a ≠ 0 :=
    fun h => ha ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))
  have hb' : algebraMap (ZMod p) F b ≠ 0 :=
    fun h => hb ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))
  have h := harcos_curve_pointCount_bound_of_card_eq_pow p n
    (Fact.out : p.Prime) hp2 _ _ ha' hb' hcard hn
  rw [harcosTraceKloosterman_nonzero_sum_eq_curve p F hp2 a b ha hb, hcard,
    Nat.cast_pow]
  calc
    _ ≤ ‖(harcosCurvePointCount p (algebraMap (ZMod p) F a)
      (algebraMap (ZMod p) F b) : ℂ) - (p : ℂ) ^ n‖ + ‖(1 : ℂ)‖ :=
        norm_add_le _ _
    _ = |(harcosCurvePointCount p (algebraMap (ZMod p) F a)
      (algebraMap (ZMod p) F b) : ℝ) - (p : ℝ) ^ n| + 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast p,
          ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, norm_one]
    _ ≤ _ := by linarith
def harcosExtensionKloosterman (a b m : ZMod p) (n : ℕ) : ℂ := by
  letI := Fintype.ofFinite (GaloisField p n)
  letI := Classical.decEq (GaloisField p n)
  exact harcosTraceKloosterman p (GaloisField p n) a b m
theorem harcosExtensionKloosterman_nonzero_sum_bound
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosExtensionKloosterman p a b m n‖ ≤
        8 * (p : ℝ) * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ + 1 := by
  let := Fintype.ofFinite (GaloisField p n)
  let := Classical.decEq (GaloisField p n)
  apply harcosTraceKloosterman_nonzero_sum_bound p (GaloisField p n) hp2 a b ha hb n
  · simpa only [Nat.card_eq_fintype_card] using GaloisField.card p n (by omega)
  · exact hn
theorem harcosExtensionKloosterman_total_growth
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosExtensionKloosterman p a b m n‖ ≤
        (16 * (p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ n := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hroot : 1 ≤ Real.sqrt (p : ℝ) ^ n :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hp)
  have hsqrt : Real.sqrt ((p : ℝ) ^ n) = Real.sqrt (p : ℝ) ^ n := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((p : ℝ) ^ n))
  rw [hsqrt] at hceil
  have h := harcosExtensionKloosterman_nonzero_sum_bound p hp2 a b ha hb n hn
  rw [hsqrt] at h
  have hpay : (⌈Real.sqrt (p : ℝ) ^ n⌉₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) ^ n := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hpay (show 0 ≤ 8 * (p : ℝ) by positivity)]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEta -/
section
noncomputable section
open Finset Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosEta (a b : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  if f.coeff 0 = 0 then 0 else
    ZMod.stdAddChar (-a * (f.nextCoeff / f.leadingCoeff) -
      b * (f.coeff 1 / f.coeff 0))
theorem harcosEta_zero (a b : ZMod p) : harcosEta a b 0 = 0 := by
  simp [harcosEta]
theorem harcosEta_C (a b c : ZMod p) :
    harcosEta a b (C c) = if c = 0 then 0 else 1 := by
  simp [harcosEta, nextCoeff_C_eq_zero]
theorem harcosEta_one (a b : ZMod p) : harcosEta a b 1 = 1 := by
  simpa using harcosEta_C a b 1
private theorem nextCoeff_div_leadingCoeff_mul (f g : (ZMod p)[X])
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).nextCoeff / (f * g).leadingCoeff =
      f.nextCoeff / f.leadingCoeff + g.nextCoeff / g.leadingCoeff := by
  have h := (monic_mul_leadingCoeff_inv hf).nextCoeff_mul
    (monic_mul_leadingCoeff_inv hg)
  rw [show (f * C f.leadingCoeff⁻¹) * (g * C g.leadingCoeff⁻¹) =
      (f * g) * C (f.leadingCoeff⁻¹ * g.leadingCoeff⁻¹) by
        rw [map_mul]; ring] at h
  simpa only [nextCoeff_mul_C, leadingCoeff_mul, mul_inv_rev, div_eq_mul_inv,
    mul_comm g.leadingCoeff⁻¹ f.leadingCoeff⁻¹] using h
theorem harcosEta_mul (a b : ZMod p) (f g : (ZMod p)[X]) :
    harcosEta a b (f * g) = harcosEta a b f * harcosEta a b g := by
  by_cases hf : f.coeff 0 = 0
  · simp [harcosEta, mul_coeff_zero, hf]
  by_cases hg : g.coeff 0 = 0
  · simp [harcosEta, mul_coeff_zero, hg]
  have hf' : f ≠ 0 := by intro h; apply hf; simp [h]
  have hg' : g ≠ 0 := by intro h; apply hg; simp [h]
  have hc : (f * g).coeff 1 / (f * g).coeff 0 =
      f.coeff 1 / f.coeff 0 + g.coeff 1 / g.coeff 0 := by
    rw [mul_coeff_one, mul_coeff_zero]
    field_simp
    ring
  rw [mul_coeff_zero] at hc
  simp only [harcosEta, mul_coeff_zero, mul_ne_zero hf hg, hf, hg, if_false]
  rw [nextCoeff_div_leadingCoeff_mul f g hf' hg', hc,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring
def harcosEtaHom (a b : ZMod p) : (ZMod p)[X] →*₀ ℂ where
  toFun := harcosEta a b
  map_zero' := harcosEta_zero a b
  map_one' := harcosEta_one a b
  map_mul' := harcosEta_mul a b
theorem harcosEta_X_add_C (a b c : ZMod p) :
    harcosEta a b (X + C c) =
      if c = 0 then 0 else ZMod.stdAddChar (-a * c - b * c⁻¹) := by
  simp [harcosEta, nextCoeff_X_add_C]
theorem harcosEta_X_sub_C (a b t : ZMod p) :
    harcosEta a b (X - C t) =
      if t = 0 then 0 else ZMod.stdAddChar (a * t + b * t⁻¹) := by
  simpa [sub_eq_add_neg] using harcosEta_X_add_C a b (-t)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosLPolynomial -/
section
noncomputable section
open Finset Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosMonic (n : ℕ) (v : Fin n → ZMod p) : (ZMod p)[X] :=
  X ^ n + Polynomial.ofFn n v
theorem harcosMonic_monic (n : ℕ) (v : Fin n → ZMod p) :
    (harcosMonic n v).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa using Polynomial.ofFn_degree_lt v
theorem harcosMonic_natDegree (n : ℕ) (v : Fin n → ZMod p) :
    (harcosMonic n v).natDegree = n := by
  unfold harcosMonic
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  simpa using Polynomial.ofFn_degree_lt v
theorem harcosMonic_coeff_lt (n : ℕ) (v : Fin n → ZMod p) (i : ℕ)
    (hi : i < n) : (harcosMonic n v).coeff i = v ⟨i, hi⟩ := by
  simp [harcosMonic, Polynomial.ofFn_coeff_eq_val_of_lt v hi, ne_of_lt hi]
theorem harcosMonic_unique (n : ℕ) (f : (ZMod p)[X])
    (hm : f.Monic) (hd : f.natDegree = n) :
    ∃! v : Fin n → ZMod p, harcosMonic n v = f := by
  refine ⟨fun i ↦ f.coeff i, ?_, ?_⟩
  · ext i
    rcases lt_trichotomy i n with hi | hi | hi
    · exact harcosMonic_coeff_lt n _ i hi
    · subst i
      have he : (harcosMonic n (fun i ↦ f.coeff i)).coeff n = 1 := by
        simpa only [Polynomial.leadingCoeff, harcosMonic_natDegree] using
          (harcosMonic_monic n (fun i ↦ f.coeff i)).leadingCoeff
      rw [he, ← hd, coeff_natDegree, hm.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [harcosMonic_natDegree]),
        coeff_eq_zero_of_natDegree_lt (by rwa [hd])]
  · intro v hv
    funext i
    have h := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i) hv
    simpa only [harcosMonic_coeff_lt n v i i.isLt] using h
theorem harcosMonic_injective (n : ℕ) :
    Function.Injective (harcosMonic (p := p) n) := by
  intro v w h
  funext i
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) h
  simpa only [harcosMonic_coeff_lt n v i i.isLt,
    harcosMonic_coeff_lt n w i i.isLt] using hc
def harcosMonicPolynomials (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  Finset.univ.image (harcosMonic n)
theorem mem_harcosMonicPolynomials (n : ℕ) (f : (ZMod p)[X]) :
    f ∈ harcosMonicPolynomials p n ↔ f.Monic ∧ f.natDegree = n := by
  classical
  constructor
  · intro hf
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨harcosMonic_monic n v, harcosMonic_natDegree n v⟩
  · rintro ⟨hm, hd⟩
    obtain ⟨v, hv, _⟩ := harcosMonic_unique n f hm hd
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩
theorem harcosMonic_zero (v : Fin 0 → ZMod p) : harcosMonic 0 v = 1 := by
  simp [harcosMonic]
theorem harcosMonic_one (v : Fin 1 → ZMod p) :
    harcosMonic 1 v = X + C (v 0) := by
  unfold harcosMonic
  rw [pow_one]
  congr 1
  ext i
  cases i with
  | zero => simp [Polynomial.ofFn_coeff_eq_val_of_lt]
  | succ i =>
    simp [Polynomial.ofFn_coeff_eq_zero_of_ge v (by omega : 1 ≤ i + 1)]
def harcosCoefficient (a b : ZMod p) (n : ℕ) : ℂ :=
  ∑ v : Fin n → ZMod p, harcosEta a b (harcosMonic n v)
theorem harcosCoefficient_eq_sum_monic (a b : ZMod p) (n : ℕ) :
    harcosCoefficient a b n =
      ∑ f ∈ harcosMonicPolynomials p n, harcosEta a b f := by
  classical
  rw [harcosMonicPolynomials, Finset.sum_image]
  · rfl
  · intro v _ w _ h
    exact harcosMonic_injective n h
theorem harcosCoefficient_zero (a b : ZMod p) : harcosCoefficient a b 0 = 1 := by
  simp [harcosCoefficient, harcosMonic_zero, harcosEta_one]
theorem harcosCoefficient_one (a : ZMod p) (b : ℤ) :
    harcosCoefficient a (b : ZMod p) 1 = completeKloosterman p a b := by
  classical
  rw [harcosCoefficient, completeKloosterman_eq]
  calc
    ∑ v : Fin 1 → ZMod p, harcosEta a (b : ZMod p) (harcosMonic 1 v) =
        ∑ t : ZMod p, harcosEta a (b : ZMod p) (X - C t) := by
      apply Fintype.sum_bijective (fun v : Fin 1 → ZMod p ↦ -v 0)
      · constructor
        · intro v w h
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          simpa only [hi] using neg_injective h
        · intro t
          exact ⟨fun _ ↦ -t, neg_neg t⟩
      · intro v
        simp [harcosMonic_one, sub_eq_add_neg]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [harcosEta_X_sub_C]
      by_cases ht : t = 0 <;> simp [ht, isUnit_iff_ne_zero]
theorem harcosEta_monic_coefficients (a b : ZMod p) (n : ℕ)
    (hn : 2 ≤ n) (v : Fin n → ZMod p) :
    harcosEta a b (harcosMonic n v) =
      if v ⟨0, by omega⟩ = 0 then 0 else
        ZMod.stdAddChar (-a * v ⟨n - 1, by omega⟩ -
          b * (v ⟨1, by omega⟩ / v ⟨0, by omega⟩)) := by
  have hn' : 0 < (harcosMonic n v).natDegree := by
    rw [harcosMonic_natDegree]; omega
  simp only [harcosEta, nextCoeff_of_natDegree_pos hn', harcosMonic_natDegree,
    (harcosMonic_monic n v).leadingCoeff, div_one,
    harcosMonic_coeff_lt n v 0 (by omega),
    harcosMonic_coeff_lt n v 1 (by omega),
    harcosMonic_coeff_lt n v (n - 1) (by omega)]
private theorem sum_snoc (n : ℕ) (f : (Fin (n + 1) → ZMod p) → ℂ) :
    ∑ v, f v = ∑ t : ZMod p, ∑ w : Fin n → ZMod p, f (Fin.snoc w t) := by
  calc
    _ = ∑ z : ZMod p × (Fin n → ZMod p), f (Fin.snoc z.2 z.1) :=
      Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ZMod p)).symm
        _ _ (fun _ ↦ by simp [Fin.snocEquiv])
    _ = _ := Fintype.sum_prod_type _
private theorem sum_char_mul (c : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (c * t) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [if_neg hc]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hc)
theorem harcosCoefficient_ge_three (a b : ZMod p) (ha : a ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) : harcosCoefficient a b n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m = (m + 2) + 1 by omega, harcosCoefficient, sum_snoc, sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  have he (t : ZMod p) :
      harcosEta a b (harcosMonic (m + 2 + 1) (Fin.snoc w t)) =
        if w ⟨0, by omega⟩ = 0 then 0 else
          ZMod.stdAddChar (-a * t) *
            ZMod.stdAddChar (-b * (w ⟨1, by omega⟩ / w ⟨0, by omega⟩)) := by
    rw [harcosEta_monic_coefficients a b _ (by omega)]
    simp [Fin.snoc, Fin.castLT, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp_rw [he]
  by_cases hw : w ⟨0, by omega⟩ = 0
  · simp only [hw, if_true, sum_const_zero]
  · simp only [hw, if_false, ← Finset.sum_mul, sum_char_mul, neg_ne_zero.mpr ha,
      if_false, zero_mul]
private theorem sum_fin_one (f : ZMod p → ℂ) :
    ∑ v : Fin 1 → ZMod p, f (v 0) = ∑ c : ZMod p, f c := by
  refine Fintype.sum_bijective (fun v : Fin 1 → ZMod p ↦ v 0) ?_ _ _ (fun _ ↦ rfl)
  constructor
  · intro v w h
    funext i
    simpa only [show i = 0 from Subsingleton.elim _ _] using h
  · intro c
    exact ⟨fun _ ↦ c, rfl⟩
theorem harcosCoefficient_two_sum (a b : ZMod p) :
    harcosCoefficient a b 2 =
      ∑ c : ZMod p, if c = 0 then 0 else
        ∑ t : ZMod p, ZMod.stdAddChar ((-a - b / c) * t) := by
  rw [harcosCoefficient, show 2 = 1 + 1 from rfl, sum_snoc]
  have he (t : ZMod p) (w : Fin 1 → ZMod p) :
      harcosEta a b (harcosMonic 2 (Fin.snoc w t)) =
        if w 0 = 0 then 0 else ZMod.stdAddChar ((-a - b / w 0) * t) := by
    rw [harcosEta_monic_coefficients a b 2 (by omega)]
    simp only [Fin.snoc, Fin.castLT, Fin.val_mk]
    simp
    congr 2
    ring
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext t
    rw [sum_fin_one (fun c ↦ if c = 0 then 0 else
      ZMod.stdAddChar ((-a - b / c) * t))]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hc : c = 0 <;> simp [hc]
theorem harcosCoefficient_two (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCoefficient a b 2 = (p : ℂ) := by
  classical
  rw [harcosCoefficient_two_sum]
  simp_rw [sum_char_mul]
  have hroot : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hz (c : ZMod p) (hc : c ≠ 0) : -a - b / c = 0 ↔ c = -b / a := by
    field_simp
    constructor <;> intro h <;> linear_combination -h
  rw [Finset.sum_eq_single (-b / a)]
  · rw [if_neg hroot, if_pos ((hz _ hroot).2 rfl)]
  · intro c _ hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [if_neg hc0, if_neg (fun h ↦ hc ((hz c hc0).1 h))]
  · simp
def harcosLSeries (a b : ZMod p) : PowerSeries ℂ :=
  PowerSeries.mk (harcosCoefficient a b)
def harcosLPolynomial (a b : ZMod p) : ℂ[X] :=
  ∑ n ∈ Finset.range 3, Polynomial.monomial n (harcosCoefficient a b n)
theorem harcosLPolynomial_coeff (a b : ZMod p) (ha : a ≠ 0) (n : ℕ) :
    (harcosLPolynomial a b).coeff n = harcosCoefficient a b n := by
  classical
  simp only [harcosLPolynomial, finsetSum_coeff, coeff_monomial]
  by_cases hn : n < 3
  · simp [hn]
  · rw [harcosCoefficient_ge_three a b ha n (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
theorem harcosLSeries_eq_polynomial (a b : ZMod p) (ha : a ≠ 0) :
    harcosLSeries a b = (harcosLPolynomial a b : PowerSeries ℂ) := by
  ext n
  simp [harcosLSeries, harcosLPolynomial_coeff a b ha]
theorem harcosLPolynomial_eq_coefficients (a b : ZMod p) :
    harcosLPolynomial a b =
      1 + C (harcosCoefficient a b 1) * X + C (harcosCoefficient a b 2) * X ^ 2 := by
  simp [harcosLPolynomial, Finset.sum_range_succ, harcosCoefficient_zero,
    ← C_mul_X_pow_eq_monomial]
def harcosReciprocalRootPlus (a b : ZMod p) : ℂ :=
  (-harcosCoefficient a b 1 +
    Complex.sqrt ((harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2)) / 2
def harcosReciprocalRootMinus (a b : ZMod p) : ℂ :=
  (-harcosCoefficient a b 1 -
    Complex.sqrt ((harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2)) / 2
theorem harcosReciprocalRoots_add (a b : ZMod p) :
    harcosReciprocalRootPlus a b + harcosReciprocalRootMinus a b =
      -harcosCoefficient a b 1 := by
  unfold harcosReciprocalRootPlus harcosReciprocalRootMinus
  ring
theorem harcosReciprocalRoots_mul (a b : ZMod p) :
    harcosReciprocalRootPlus a b * harcosReciprocalRootMinus a b =
      harcosCoefficient a b 2 := by
  have hs : Complex.sqrt ((harcosCoefficient a b 1) ^ 2 -
      4 * harcosCoefficient a b 2) ^ 2 =
        (harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2 := by
    exact Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold harcosReciprocalRootPlus harcosReciprocalRootMinus
  linear_combination -hs / 4
theorem harcosLPolynomial_factorization (a b : ZMod p) :
    harcosLPolynomial a b =
      (1 - C (harcosReciprocalRootPlus a b) * X) *
        (1 - C (harcosReciprocalRootMinus a b) * X) := by
  rw [harcosLPolynomial_eq_coefficients, ← harcosReciprocalRoots_mul,
    show harcosCoefficient a b 1 =
      -(harcosReciprocalRootPlus a b + harcosReciprocalRootMinus a b) by
        rw [harcosReciprocalRoots_add, neg_neg],
    map_neg, map_add, map_mul]
  ring
theorem harcosLSeries_factorization (a b : ZMod p) (ha : a ≠ 0) :
    harcosLSeries a b =
      (1 - PowerSeries.C (harcosReciprocalRootPlus a b) * PowerSeries.X) *
        (1 - PowerSeries.C (harcosReciprocalRootMinus a b) * PowerSeries.X) := by
  rw [harcosLSeries_eq_polynomial a b ha, harcosLPolynomial_factorization]
  simp
theorem harcosReciprocalRoots_mul_prime (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosReciprocalRootPlus a b * harcosReciprocalRootMinus a b = (p : ℂ) := by
  rw [harcosReciprocalRoots_mul, harcosCoefficient_two a b ha hb]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEuler -/
section
noncomputable section
open Finset Polynomial UniqueFactorizationMonoid
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosEulerCoefficient (η : (ZMod p)[X] →* ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ harcosMonicPolynomials p n, η f
def harcosEulerMarked (η : (ZMod p)[X] →* ℂ) (k : (ZMod p)[X]) (n : ℕ) : ℂ :=
  ∑ f ∈ harcosMonicPolynomials p n, ((normalizedFactors f).count k : ℂ) * η f
def harcosEulerPrimes (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact (range (n + 1)).biUnion fun d ↦
    (harcosMonicPolynomials p d).filter Irreducible
theorem mem_harcosEulerPrimes (n : ℕ) (k : (ZMod p)[X]) :
    k ∈ harcosEulerPrimes p n ↔ k.Monic ∧ Irreducible k ∧ k.natDegree ≤ n := by
  classical
  simp only [harcosEulerPrimes, mem_biUnion, mem_range, mem_filter,
    mem_harcosMonicPolynomials]
  constructor
  · rintro ⟨d, hd, ⟨hm, he⟩, hi⟩
    exact ⟨hm, hi, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨k.natDegree, by omega, ⟨hm, rfl⟩, hi⟩
private theorem euler_count_eq_zero_of_not_dvd (k f : (ZMod p)[X]) (h : ¬ k ∣ f) :
    (normalizedFactors f).count k = 0 := by
  classical
  apply Multiset.count_eq_zero.mpr
  intro hm
  exact h (dvd_of_mem_normalizedFactors hm)
private theorem euler_count_mul (k f : (ZMod p)[X]) (hk : k.Monic)
    (hi : Irreducible k) (hf : f.Monic) :
    (normalizedFactors (k * f)).count k = 1 + (normalizedFactors f).count k := by
  classical
  rw [normalizedFactors_mul hk.ne_zero hf.ne_zero,
    normalizedFactors_irreducible hi, hk.normalize_eq_self, Multiset.count_add]
  simp
theorem harcosEulerMarked_eq_zero (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (n : ℕ) (hn : n < k.natDegree) :
    harcosEulerMarked η k n = 0 := by
  classical
  apply sum_eq_zero
  intro f hf
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
  have hnd : ¬ k ∣ f := by
    intro h
    have := natDegree_le_of_dvd h hm.ne_zero
    omega
  simp [euler_count_eq_zero_of_not_dvd k f hnd]
theorem harcosEulerMarked_add_degree (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) (n : ℕ) :
    harcosEulerMarked η k (k.natDegree + n) =
      η k * (harcosEulerCoefficient η n + harcosEulerMarked η k n) := by
  classical
  unfold harcosEulerMarked harcosEulerCoefficient
  rw [← sum_add_distrib, mul_sum]
  have hfilter :
      (∑ f ∈ harcosMonicPolynomials p (k.natDegree + n),
          ((normalizedFactors f).count k : ℂ) * η f) =
        ∑ f ∈ (harcosMonicPolynomials p (k.natDegree + n)).filter (k ∣ ·),
          ((normalizedFactors f).count k : ℂ) * η f := by
    symm
    apply sum_subset (filter_subset _ _)
    intro f hf hnf
    have hnd : ¬ k ∣ f := by simpa [hf] using hnf
    simp [euler_count_eq_zero_of_not_dvd k f hnd]
  rw [hfilter]
  symm
  apply sum_bij (fun f _ ↦ k * f)
  · intro f hf
    obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
    exact mem_filter.mpr ⟨(mem_harcosMonicPolynomials _ _).mpr
      ⟨hk.mul hm, by rw [hk.natDegree_mul hm, hd]⟩, dvd_mul_right k f⟩
  · intro f _ g _ he
    exact mul_left_cancel₀ hk.ne_zero he
  · intro f hf
    obtain ⟨hfm, hd⟩ := (mem_harcosMonicPolynomials _ _).mp (mem_filter.mp hf).1
    obtain ⟨g, rfl⟩ := (mem_filter.mp hf).2
    have hg := hk.of_mul_monic_left hfm
    refine ⟨g, (mem_harcosMonicPolynomials _ _).mpr ⟨hg, ?_⟩, rfl⟩
    rw [hk.natDegree_mul hg] at hd
    omega
  · intro f hf
    have hm := ((mem_harcosMonicPolynomials n f).mp hf).1
    rw [euler_count_mul k f hk hi hm, map_mul, Nat.cast_add, Nat.cast_one]
    ring
private theorem euler_degree_sum (f : (ZMod p)[X]) (hf : f.Monic) :
    ((normalizedFactors f).map natDegree).sum = f.natDegree := by
  have hprod : (normalizedFactors f).prod = f := by
    simpa [hf.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors f
  rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors f), hprod]
theorem harcosEuler_degree_marked (η : (ZMod p)[X] →* ℂ) (n : ℕ) :
    (n : ℂ) * harcosEulerCoefficient η n =
      ∑ k ∈ harcosEulerPrimes p n, (k.natDegree : ℂ) * harcosEulerMarked η k n := by
  classical
  unfold harcosEulerCoefficient harcosEulerMarked
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
  have hsub : (normalizedFactors f).toFinset ⊆ harcosEulerPrimes p n := by
    intro k hk
    obtain ⟨hi, hkm, hkd⟩ :=
      (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hk)
    exact (mem_harcosEulerPrimes n k).mpr
      ⟨hkm, hi, hd ▸ natDegree_le_of_dvd hkd hm.ne_zero⟩
  have hs : ∑ k ∈ harcosEulerPrimes p n,
      k.natDegree * (normalizedFactors f).count k = n := by
    have hdeg := euler_degree_sum f hm
    rw [sum_multiset_map_count, hd] at hdeg
    calc
      _ = ∑ k ∈ (normalizedFactors f).toFinset,
          (normalizedFactors f).count k • k.natDegree := by
        simp only [nsmul_eq_mul, mul_comm]
        symm
        apply sum_subset hsub
        intro k _ hk
        simp [Multiset.count_eq_zero.mpr (show k ∉ normalizedFactors f from fun h => hk (Multiset.mem_toFinset.mpr h))]
      _ = n := hdeg
  have hsc := congrArg (fun x : ℕ ↦ (x : ℂ)) hs
  push_cast at hsc
  rw [← hsc, sum_mul]
  apply sum_congr rfl
  intro k _
  ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEulerSeries -/
section
noncomputable section
open Finset
open scoped Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def harcosEulerGeometric (d : ℕ) (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then c ^ (n / d) else 0
theorem harcosEulerGeometric_step (d : ℕ) (hd : 0 < d) (c : ℂ) :
    harcosEulerGeometric d c =
      1 + PowerSeries.C c * PowerSeries.X ^ d * harcosEulerGeometric d c := by
  apply PowerSeries.ext
  intro n
  rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : d ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hne : d + m ≠ 0 := by omega
    simp only [harcosEulerGeometric, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg hne, zero_add, Nat.le_add_right, if_true, Nat.add_sub_cancel_left,
      Nat.dvd_add_self_left, Nat.add_div_left _ hd]
    split_ifs <;> simp [pow_succ, mul_comm]
  · have hlt : n < d := by omega
    simp only [if_neg hn, mul_zero, add_zero, harcosEulerGeometric,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hz : n = 0
    · simp [hz]
    · rw [if_neg hz, if_neg]
      exact fun h ↦ (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h).not_gt hlt
theorem harcosEulerGeometric_mul (d : ℕ) (hd : 0 < d) (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) * harcosEulerGeometric d c = 1 := by
  have h := harcosEulerGeometric_step d hd c
  linear_combination h
variable {p : ℕ} [Fact p.Prime]
def harcosEulerSeries (η : (ZMod p)[X] →* ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (harcosEulerCoefficient η)
private def eulerMarkedSeries (η : (ZMod p)[X] →* ℂ) (k : (ZMod p)[X]) :
    PowerSeries ℂ :=
  PowerSeries.mk (harcosEulerMarked η k)
private theorem eulerMarkedSeries_step (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) :
    eulerMarkedSeries η k = PowerSeries.C (η k) * PowerSeries.X ^ k.natDegree *
      (harcosEulerSeries η + eulerMarkedSeries η k) := by
  apply PowerSeries.ext
  intro n
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : k.natDegree ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left,
      map_add, eulerMarkedSeries, harcosEulerSeries, PowerSeries.coeff_mk]
    exact harcosEulerMarked_add_degree η k hk hi m
  · simp only [if_neg hn, mul_zero, eulerMarkedSeries, PowerSeries.coeff_mk]
    exact harcosEulerMarked_eq_zero η k n (by omega)
theorem harcosEulerMarked_series (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) :
    PowerSeries.mk (harcosEulerMarked η k) =
      (harcosEulerGeometric k.natDegree (η k) - 1) * harcosEulerSeries η := by
  have hd : 0 < k.natDegree := hi.natDegree_pos
  have hs := eulerMarkedSeries_step η k hk hi
  have hg := harcosEulerGeometric_mul k.natDegree hd (η k)
  change eulerMarkedSeries η k = _
  calc
    eulerMarkedSeries η k =
        ((1 - PowerSeries.C (η k) * PowerSeries.X ^ k.natDegree) *
          harcosEulerGeometric k.natDegree (η k)) * eulerMarkedSeries η k := by rw [hg, one_mul]
    _ = (harcosEulerGeometric k.natDegree (η k) - 1) * harcosEulerSeries η := by
      linear_combination harcosEulerGeometric k.natDegree (η k) * hs -
        harcosEulerSeries η * hg
def harcosEulerLog (η : (ZMod p)[X] →* ℂ) (N : ℕ) : PowerSeries ℂ :=
  ∑ k ∈ harcosEulerPrimes p N, PowerSeries.C (k.natDegree : ℂ) *
    (harcosEulerGeometric k.natDegree (η k) - 1)
theorem harcosEulerLog_mul_coeff (η : (ZMod p)[X] →* ℂ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (harcosEulerLog η N * harcosEulerSeries η) =
      (n : ℂ) * harcosEulerCoefficient η n := by
  classical
  rw [harcosEulerLog, sum_mul, map_sum]
  calc
    _ = ∑ k ∈ harcosEulerPrimes p N,
        (k.natDegree : ℂ) * harcosEulerMarked η k n := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hkm, hki, _⟩ := (mem_harcosEulerPrimes N k).mp hk
      rw [mul_assoc, ← harcosEulerMarked_series η k hkm hki,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    _ = _ := by
      rw [harcosEuler_degree_marked η n]
      symm
      apply sum_subset
      · intro k hk
        obtain ⟨hkm, hki, hkd⟩ := (mem_harcosEulerPrimes n k).mp hk
        exact (mem_harcosEulerPrimes N k).mpr ⟨hkm, hki, hkd.trans hn⟩
      · intro k hk hkn
        obtain ⟨hkm, hki, _⟩ := (mem_harcosEulerPrimes N k).mp hk
        have hd : n < k.natDegree := by
          by_contra! h
          exact hkn ((mem_harcosEulerPrimes n k).mpr ⟨hkm, hki, h⟩)
        rw [harcosEulerMarked_eq_zero η k n hd, mul_zero]
def harcosEulerLogCoefficient (η : (ZMod p)[X] →* ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d ∈ n.divisors, (d : ℂ) *
    ∑ k ∈ (harcosMonicPolynomials p d).filter Irreducible, η k ^ (n / d)
theorem harcosEulerLog_coeff (η : (ZMod p)[X] →* ℂ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (harcosEulerLog η N) = harcosEulerLogCoefficient η n := by
  classical
  by_cases hz : n = 0
  · subst n
    simp [harcosEulerLog, harcosEulerGeometric, harcosEulerLogCoefficient]
  rw [harcosEulerLog, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, map_sub, harcosEulerGeometric,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg hz, sub_zero]
  rw [harcosEulerPrimes, sum_biUnion]
  · have hfilter : (range (N + 1)).filter (· ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      constructor
      · exact fun h ↦ ⟨h.2, hz⟩
      · intro h
        exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.1; omega, h.1⟩
    calc
      _ = ∑ d ∈ range (N + 1), if d ∣ n then (d : ℂ) *
          ∑ k ∈ (harcosMonicPolynomials p d).filter Irreducible,
            η k ^ (n / d) else 0 := by
        apply sum_congr rfl
        intro d _
        by_cases hd : d ∣ n
        · rw [if_pos hd, mul_sum]
          apply sum_congr rfl
          intro k hk
          have hkdeg := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
          rw [hkdeg, if_pos hd]
        · rw [if_neg hd]
          apply sum_eq_zero
          intro k hk
          have hkdeg := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
          rw [hkdeg, if_neg hd, mul_zero]
      _ = _ := by rw [← sum_filter, hfilter]; rfl
  · intro d _ e _ hde
    apply disjoint_left.mpr
    intro k hk hk'
    have hd := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
    have he := ((mem_harcosMonicPolynomials e k).mp (mem_filter.mp hk').1).2
    exact hde (hd.symm.trans he)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEulerRoots -/
section
noncomputable section
open Finset
open scoped Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem euler_coeff_cancel (A F G : PowerSeries ℂ)
    (hA : PowerSeries.constantCoeff A = 1) (N : ℕ)
    (h : ∀ n ≤ N, PowerSeries.coeff n (F * A) = PowerSeries.coeff n (G * A)) :
    PowerSeries.coeff N F = PowerSeries.coeff N G := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff A) by rw [hA]; exact isUnit_one)
  have he : PowerSeries.coeff N ((F * A) * (↑u⁻¹ : PowerSeries ℂ)) =
      PowerSeries.coeff N ((G * A) * (↑u⁻¹ : PowerSeries ℂ)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    rw [h ij.1 (by have := mem_antidiagonal.mp hij; omega)]
  simpa [mul_assoc, ← hu] using he
private def eulerRootLog (α β : ℂ) : PowerSeries ℂ :=
  -((harcosEulerGeometric 1 α - 1) + (harcosEulerGeometric 1 β - 1))
private theorem eulerRootLog_mul (α β : ℂ) :
    eulerRootLog α β *
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) =
      PowerSeries.X * (PowerSeries.derivative ℂ)
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) := by
  have ha := harcosEulerGeometric_mul 1 (by omega) α
  have hb := harcosEulerGeometric_mul 1 (by omega) β
  simp only [pow_one] at ha hb
  simp only [eulerRootLog, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul,
    mul_zero, mul_one, zero_sub]
  linear_combination
    -(1 - PowerSeries.C β * PowerSeries.X) * ha -
    (1 - PowerSeries.C α * PowerSeries.X) * hb
private theorem eulerRootLog_coeff (α β : ℂ) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (eulerRootLog α β) = -(α ^ n + β ^ n) := by
  simp [eulerRootLog, harcosEulerGeometric, PowerSeries.coeff_one, hn]
variable {p : ℕ} [Fact p.Prime]
theorem harcosEulerCoefficient_zero (η : (ZMod p)[X] →* ℂ) :
    harcosEulerCoefficient η 0 = 1 := by
  classical
  simp [harcosEulerCoefficient, harcosMonicPolynomials, harcosMonic_zero]
theorem harcosEulerLogCoefficient_eq_powerSum (η : (ZMod p)[X] →* ℂ) (α β : ℂ)
    (hA : harcosEulerSeries η =
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X))
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient η n = -(α ^ n + β ^ n) := by
  have h0 : PowerSeries.constantCoeff (harcosEulerSeries η) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, harcosEulerSeries,
      PowerSeries.coeff_mk, harcosEulerCoefficient_zero]
  have he := euler_coeff_cancel (harcosEulerSeries η)
    (harcosEulerLog η n) (eulerRootLog α β) h0 n (by
      intro j hj
      rw [harcosEulerLog_mul_coeff η n j hj, hA, eulerRootLog_mul, ← hA]
      cases j with
      | zero => simp
      | succ j =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
            harcosEulerSeries, PowerSeries.coeff_mk]
          push_cast
          ring)
  rw [harcosEulerLog_coeff η n n le_rfl, eulerRootLog_coeff α β n hn] at he
  exact he
theorem harcosEulerSeries_character (a b : ZMod p) :
    harcosEulerSeries (harcosEtaHom a b).toMonoidHom = harcosLSeries a b := by
  apply PowerSeries.ext
  intro n
  rw [harcosEulerSeries, harcosLSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    harcosCoefficient_eq_sum_monic]
  rfl
theorem harcosEuler_character_reciprocalRoots (a b : ZMod p) (ha : a ≠ 0)
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient (harcosEtaHom a b).toMonoidHom n =
      -(harcosReciprocalRootPlus a b ^ n + harcosReciprocalRootMinus a b ^ n) := by
  apply harcosEulerLogCoefficient_eq_powerSum _ _ _ _ n hn
  rw [harcosEulerSeries_character]
  exact harcosLSeries_factorization a b ha
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEulerIndex -/
section
noncomputable section
open Finset
open scoped Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosEulerNonzeroPrimes (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact (harcosEulerPrimes p n).filter fun k ↦ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n
theorem mem_harcosEulerNonzeroPrimes (n : ℕ) (hn : n ≠ 0) (k : (ZMod p)[X]) :
    k ∈ harcosEulerNonzeroPrimes p n ↔
      k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n := by
  classical
  simp only [harcosEulerNonzeroPrimes, mem_filter, mem_harcosEulerPrimes]
  constructor
  · exact fun ⟨⟨hm, hi, _⟩, hc, hd⟩ ↦ ⟨hm, hi, hc, hd⟩
  · rintro ⟨hm, hi, hc, hd⟩
    exact ⟨⟨hm, hi, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hc, hd⟩
theorem harcosEulerLogCoefficient_eq_flat (η : (ZMod p)[X] →* ℂ) (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient η n =
      ∑ k ∈ (harcosEulerPrimes p n).filter (fun k ↦ k.natDegree ∣ n),
        (k.natDegree : ℂ) * η k ^ (n / k.natDegree) := by
  classical
  rw [← harcosEulerLog_coeff η n n le_rfl, harcosEulerLog, map_sum, sum_filter]
  apply sum_congr rfl
  intro k _
  simp only [PowerSeries.coeff_C_mul, map_sub, harcosEulerGeometric,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg hn, sub_zero]
  split_ifs <;> simp
theorem harcosEuler_character_eq_nonzeroPrime_sum (a b : ZMod p)
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient (harcosEtaHom a b).toMonoidHom n =
      ∑ k ∈ harcosEulerNonzeroPrimes p n,
        (k.natDegree : ℂ) * harcosEta a b k ^ (n / k.natDegree) := by
  classical
  rw [harcosEulerLogCoefficient_eq_flat _ n hn]
  change (∑ k ∈ (harcosEulerPrimes p n).filter (fun k ↦ k.natDegree ∣ n),
    (k.natDegree : ℂ) * harcosEta a b k ^ (n / k.natDegree)) = _
  symm
  apply sum_subset
  · intro k hk
    obtain ⟨hkm, hki, hc, hd⟩ := (mem_harcosEulerNonzeroPrimes n hn k).mp hk
    exact mem_filter.mpr ⟨(mem_harcosEulerPrimes n k).mpr
      ⟨hkm, hki, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd⟩
  · intro k hk hkn
    obtain ⟨hkp, hd⟩ := mem_filter.mp hk
    obtain ⟨hkm, hki, hle⟩ := (mem_harcosEulerPrimes n k).mp hkp
    have hc : k.coeff 0 = 0 := by
      by_contra h
      exact hkn ((mem_harcosEulerNonzeroPrimes n hn k).mpr ⟨hkm, hki, h, hd⟩)
    have he : n / k.natDegree ≠ 0 := by
      have := Nat.div_pos hle hki.natDegree_pos
      omega
    simp [harcosEta, hc, he]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosMinpoly -/
section
noncomputable section
open Polynomial IntermediateField Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
section General
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]
private theorem adjoin_inv_eq (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (t : L) : K⟮t⁻¹⟯ = K⟮t⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr ((K⟮t⟯).inv_mem (mem_adjoin_simple_self K t))
  · apply adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using
      (K⟮t⁻¹⟯).inv_mem (mem_adjoin_simple_self K t⁻¹)
theorem harcos_minpoly_inv_natDegree (t : L) :
    (minpoly K t⁻¹).natDegree = (minpoly K t).natDegree := by
  rw [← adjoin.finrank (IsIntegral.of_finite K t⁻¹),
    ← adjoin.finrank (IsIntegral.of_finite K t), adjoin_inv_eq]
theorem harcos_minpoly_inv (t : L) (ht : t ≠ 0) :
    minpoly K t⁻¹ = (minpoly K t).reverse * C ((minpoly K t).coeff 0)⁻¹ := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K t) ht
  have hl : (minpoly K t).reverse.leadingCoeff = (minpoly K t).coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc]
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite K t⁻¹))
  · rw [← hl]
    exact monic_mul_leadingCoeff_inv
      (reverse_eq_zero.not.mpr (minpoly.ne_zero (IsIntegral.of_finite K t)))
  · apply minpoly.dvd
    rw [map_mul]
    have hr : aeval t⁻¹ (minpoly K t).reverse = 0 := by
      let : Invertible t := invertibleOfNonzero ht
      simpa only [invOf_eq_inv, ← aeval_def] using
        (eval₂_reverse_eq_zero_iff (algebraMap K L) t (minpoly K t)).mpr
          (minpoly.aeval K t)
    rw [hr, zero_mul]
  · rw [natDegree_mul_C (inv_ne_zero hc), harcos_minpoly_inv_natDegree]
    exact reverse_natDegree_le _
theorem harcos_minpoly_inv_nextCoeff (t : L) (ht : t ≠ 0) :
    (minpoly K t⁻¹).nextCoeff = (minpoly K t).coeff 1 / (minpoly K t).coeff 0 := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K t) ht
  have hd : (minpoly K t).reverse.natDegree = (minpoly K t).natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hc), Nat.sub_zero]
  have hp := minpoly.natDegree_pos (IsIntegral.of_finite K t)
  rw [harcos_minpoly_inv K t ht, nextCoeff_mul_C,
    nextCoeff_of_natDegree_pos (hd.symm ▸ hp), hd, coeff_reverse,
    revAt_le (Nat.sub_le _ _)]
  have hi : (minpoly K t).natDegree - ((minpoly K t).natDegree - 1) = 1 := by omega
  rw [hi, div_eq_mul_inv]
theorem harcos_minpoly_extension_index (t : L) :
    Module.finrank K⟮t⟯ L = Module.finrank K L / (minpoly K t).natDegree := by
  rw [← Module.finrank_mul_finrank K K⟮t⟯ L,
    adjoin.finrank (IsIntegral.of_finite K t),
    Nat.mul_div_right _ (minpoly.natDegree_pos (IsIntegral.of_finite K t))]
theorem harcos_trace_inv_minpoly (t : L) (ht : t ≠ 0) :
    Algebra.trace K L t⁻¹ =
      ((Module.finrank K L / (minpoly K t).natDegree : ℕ) : K) *
        (-(minpoly K t).coeff 1 / (minpoly K t).coeff 0) := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,
    harcos_minpoly_extension_index, harcos_minpoly_inv_natDegree,
    harcos_minpoly_inv_nextCoeff K t ht, neg_div]
theorem harcos_trace_minpoly_phase (a b : K) (t : L) (ht : t ≠ 0) :
    Algebra.trace K L (algebraMap K L a * t + algebraMap K L b / t) =
      ((Module.finrank K L / (minpoly K t).natDegree : ℕ) : K) *
        (-a * (minpoly K t).nextCoeff -
          b * (minpoly K t).coeff 1 / (minpoly K t).coeff 0) := by
  rw [div_eq_mul_inv, ← Algebra.smul_def, ← Algebra.smul_def, map_add,
    map_smul, map_smul, trace_eq_finrank_mul_minpoly_nextCoeff,
    harcos_minpoly_extension_index, harcos_trace_inv_minpoly K t ht,
    smul_eq_mul, smul_eq_mul]
  ring
end General
section PrimeField
variable (p : ℕ) [Fact p.Prime]
variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
theorem harcos_minpoly_eta_power (a b : ZMod p) (m : ℕ) (t : F) (ht : t ≠ 0) :
    ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a * t + algebraMap (ZMod p) F b / t)) =
      harcosEta a b (minpoly (ZMod p) t) ^
        (m * (Module.finrank (ZMod p) F / (minpoly (ZMod p) t).natDegree)) := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite (ZMod p) t) ht
  rw [harcos_trace_minpoly_phase (ZMod p) a b t ht]
  simp only [harcosEta, hc, if_false,
    (minpoly.monic (IsIntegral.of_finite (ZMod p) t)).leadingCoeff, div_one]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  ring
def harcosMinpolyOrbits : Finset (ZMod p)[X] := by
  classical
  exact univ.image fun t : Fˣ => minpoly (ZMod p) (t : F)
def harcosMinpolyFiber (k : (ZMod p)[X]) : Finset Fˣ := by
  classical
  exact univ.filter fun t : Fˣ => minpoly (ZMod p) (t : F) = k
theorem harcos_mem_minpolyOrbits (k : (ZMod p)[X]) :
    k ∈ harcosMinpolyOrbits p F ↔ ∃ t : Fˣ, minpoly (ZMod p) (t : F) = k := by
  classical
  simp [harcosMinpolyOrbits]
theorem harcos_mem_minpolyFiber (k : (ZMod p)[X]) (t : Fˣ) :
    t ∈ harcosMinpolyFiber p F k ↔ minpoly (ZMod p) (t : F) = k := by
  classical
  simp [harcosMinpolyFiber]
private theorem irreducible_splits_of_degree_dvd (k : (ZMod p)[X])
    (hi : Irreducible k) (hd : k.natDegree ∣ Module.finrank (ZMod p) F) :
    (k.map (algebraMap (ZMod p) F)).Splits := by
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  have hc : Nat.card (ZMod p) ^ Module.finrank (ZMod p) F = Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using
      (Module.card_eq_pow_finrank (K := ZMod p) (V := F)).symm
  rw [hc] at hdiv
  apply (FiniteField.splits_X_pow_card_sub_X p (K := F)).of_dvd
  · simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
      FiniteField.X_pow_card_sub_X_ne_zero F (Fintype.one_lt_card (α := F))
  · exact Polynomial.map_dvd (algebraMap (ZMod p) F) hdiv
private theorem root_ne_zero (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] (k : (ZMod p)[X]) (hc : k.coeff 0 ≠ 0)
    (x : F) (hx : aeval x k = 0) : x ≠ 0 := by
  intro he
  subst x
  apply hc
  apply (algebraMap (ZMod p) F).injective
  simpa only [aeval_def, eval₂_at_zero, map_zero] using hx
theorem harcos_mem_minpolyOrbits_iff (k : (ZMod p)[X]) :
    k ∈ harcosMinpolyOrbits p F ↔ k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧
      k.natDegree ∣ Module.finrank (ZMod p) F := by
  rw [harcos_mem_minpolyOrbits]
  constructor
  · rintro ⟨t, rfl⟩
    have hi := IsIntegral.of_finite (ZMod p) (t : F)
    exact ⟨minpoly.monic hi, minpoly.irreducible hi,
      minpoly.coeff_zero_ne_zero hi t.ne_zero, minpoly.degree_dvd hi⟩
  · rintro ⟨hm, hi, hc, hd⟩
    have hs := irreducible_splits_of_degree_dvd p F k hi hd
    have hdeg : (k.map (algebraMap (ZMod p) F)).degree ≠ 0 := by
      rw [degree_map]
      exact hi.degree_pos.ne'
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    rw [eval_map_algebraMap] at hx
    refine ⟨Units.mk0 x (root_ne_zero p F k hc x hx), ?_⟩
    exact (minpoly.eq_of_irreducible_of_monic hi hx hm).symm
theorem harcos_minpolyFiber_card (k : (ZMod p)[X])
    (hk : k ∈ harcosMinpolyOrbits p F) :
    (harcosMinpolyFiber p F k).card = k.natDegree := by
  classical
  obtain ⟨hm, hi, hc, hd⟩ := (harcos_mem_minpolyOrbits_iff p F k).mp hk
  let e : ↥(harcosMinpolyFiber p F k) ≃ k.rootSet F :=
    { toFun := fun t =>
        ⟨(t.1 : F), (mem_rootSet_of_ne hi.ne_zero).mpr (by
          have ht := (harcos_mem_minpolyFiber p F k t.1).mp t.2
          exact (congrArg (aeval (t.1 : F)) ht).symm.trans
            (minpoly.aeval (ZMod p) (t.1 : F)))⟩
      invFun := fun x =>
        ⟨Units.mk0 x.1 (root_ne_zero p F k hc x.1
          ((mem_rootSet_of_ne hi.ne_zero).mp x.2)),
          (harcos_mem_minpolyFiber p F k _).mpr
            (minpoly.eq_of_irreducible_of_monic hi
              ((mem_rootSet_of_ne hi.ne_zero).mp x.2) hm).symm⟩
      left_inv := fun t => by apply Subtype.ext; apply Units.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  calc
    (harcosMinpolyFiber p F k).card = Fintype.card ↥(harcosMinpolyFiber p F k) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (k.rootSet F) := Fintype.card_congr e
    _ = k.natDegree := card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi)
      (irreducible_splits_of_degree_dvd p F k hi hd)
theorem harcos_minpolyFiber_character_sum (a b : ZMod p) (m : ℕ)
    (k : (ZMod p)[X]) (hk : k ∈ harcosMinpolyOrbits p F) :
    ∑ t ∈ harcosMinpolyFiber p F k,
      ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
        (algebraMap (ZMod p) F a * (t : F) + algebraMap (ZMod p) F b / (t : F))) =
      (k.natDegree : ℂ) *
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
  classical
  calc
    _ = ∑ _t ∈ harcosMinpolyFiber p F k,
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
      apply sum_congr rfl
      intro t ht
      rw [harcos_minpoly_eta_power p F a b m (t : F) t.ne_zero,
        (harcos_mem_minpolyFiber p F k t).mp ht]
    _ = _ := by rw [sum_const, harcos_minpolyFiber_card p F k hk, nsmul_eq_mul]
theorem harcos_trace_character_minpoly_sum [DecidableEq F] (a b : ZMod p) (m : ℕ) :
    ∑ t : Fˣ, ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a * (t : F) + algebraMap (ZMod p) F b / (t : F))) =
      ∑ k ∈ harcosMinpolyOrbits p F, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
  classical
  calc
    _ = ∑ k ∈ harcosMinpolyOrbits p F, ∑ t ∈ harcosMinpolyFiber p F k,
        ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b / (t : F))) := by
      have h := (sum_fiberwise_of_maps_to
        (s := univ) (t := harcosMinpolyOrbits p F)
        (g := fun t : Fˣ => minpoly (ZMod p) (t : F))
        (fun t _ => (harcos_mem_minpolyOrbits p F _).mpr ⟨t, rfl⟩)
        (fun t => ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b / (t : F))))).symm
      refine h.trans (sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl)
      ext t
      simp [harcos_mem_minpolyFiber]
    _ = _ := sum_congr rfl fun k hk => harcos_minpolyFiber_character_sum p F a b m k hk
theorem harcosTraceKloosterman_minpoly_sum [DecidableEq F] (a b m : ZMod p) :
    harcosTraceKloosterman p F a b m =
      ∑ k ∈ harcosMinpolyOrbits p F, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m.val * (Module.finrank (ZMod p) F / k.natDegree)) := by
  simpa only [harcosTraceKloosterman, ZMod.natCast_zmod_val, div_eq_mul_inv] using
    harcos_trace_character_minpoly_sum p F a b m.val
end PrimeField
section ExtensionSequence
variable (p : ℕ) [Fact p.Prime]
theorem harcosEta_frequency_of_coeff_zero_ne (a b m : ZMod p)
    (k : (ZMod p)[X]) (hk : k.coeff 0 ≠ 0) :
    harcosEta (m * a) (m * b) k = harcosEta a b k ^ m.val := by
  simp only [harcosEta, hk, if_false]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  congr 1
  ring
def harcosExtensionMinpolyOrbits (n : ℕ) : Finset (ZMod p)[X] := by
  letI := Fintype.ofFinite (GaloisField p n)
  exact harcosMinpolyOrbits p (GaloisField p n)
theorem harcos_mem_extensionMinpolyOrbits_iff (n : ℕ) (hn : 0 < n)
    (k : (ZMod p)[X]) :
    k ∈ harcosExtensionMinpolyOrbits p n ↔
      k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n := by
  let := Fintype.ofFinite (GaloisField p n)
  simpa only [harcosExtensionMinpolyOrbits, GaloisField.finrank p hn.ne'] using
    harcos_mem_minpolyOrbits_iff p (GaloisField p n) k
theorem harcosExtensionKloosterman_minpoly_sum (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      ∑ k ∈ harcosExtensionMinpolyOrbits p n, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m.val * (n / k.natDegree)) := by
  let := Fintype.ofFinite (GaloisField p n)
  let := Classical.decEq (GaloisField p n)
  simpa only [harcosExtensionKloosterman, harcosExtensionMinpolyOrbits,
    GaloisField.finrank p hn.ne'] using
    harcosTraceKloosterman_minpoly_sum p (GaloisField p n) a b m
theorem harcosExtensionKloosterman_minpoly_sum_scaled (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      ∑ k ∈ harcosExtensionMinpolyOrbits p n, (k.natDegree : ℂ) *
        harcosEta (m * a) (m * b) k ^ (n / k.natDegree) := by
  rw [harcosExtensionKloosterman_minpoly_sum p a b m n hn]
  apply sum_congr rfl
  intro k hk
  have hc := ((harcos_mem_extensionMinpolyOrbits_iff p n hn k).mp hk).2.2.1
  rw [harcosEta_frequency_of_coeff_zero_ne p a b m k hc, pow_mul]
theorem harcosExtensionMinpolyOrbits_eq_euler (n : ℕ) (hn : 0 < n) :
    harcosExtensionMinpolyOrbits p n = harcosEulerNonzeroPrimes p n := by
  ext k
  rw [harcos_mem_extensionMinpolyOrbits_iff p n hn k,
    mem_harcosEulerNonzeroPrimes n hn.ne' k]
theorem harcosExtensionKloosterman_eq_eulerLogCoefficient (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      harcosEulerLogCoefficient (harcosEtaHom (m * a) (m * b)).toMonoidHom n := by
  rw [harcosExtensionKloosterman_minpoly_sum_scaled p a b m n hn,
    harcosExtensionMinpolyOrbits_eq_euler p n hn,
    harcosEuler_character_eq_nonzeroPrime_sum (m * a) (m * b) n hn.ne']
theorem harcosExtensionKloosterman_eq_reciprocalRoots (a b m : ZMod p)
    (ha : a ≠ 0) (hm : m ≠ 0) (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      -(harcosReciprocalRootPlus (m * a) (m * b) ^ n +
        harcosReciprocalRootMinus (m * a) (m * b) ^ n) := by
  rw [harcosExtensionKloosterman_eq_eulerLogCoefficient p a b m n hn]
  exact harcosEuler_character_reciprocalRoots (m * a) (m * b) (mul_ne_zero hm ha) n hn.ne'
end ExtensionSequence
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosPowerSum -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Filter Finset
open scoped Topology
theorem harcos_cesaro_powers_tendsto_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k‖ ≤
        (n : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), geom_sum_eq hz1, norm_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_pow, norm_one]
        have := pow_le_one₀ (n := n) (norm_nonneg z) hz
        linarith
  apply squeeze_zero_norm hbound
  simpa using
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (2 / ‖z - 1‖))
theorem harcos_cesaro_powers_tendsto {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 (if z = 1 then 1 else 0)) := by
  classical
  by_cases hz1 : z = 1
  · subst z
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1)).cesaro_smul
  · simpa only [if_neg hz1] using harcos_cesaro_powers_tendsto_zero hz hz1
theorem harcos_norm_le_of_finset_power_sum_bound {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {R C : ℝ} (hR : 0 < R)
    (hbound : ∀ᶠ n : ℕ in atTop, ‖∑ i ∈ s, z i ^ n‖ ≤ C * R ^ n) :
    ∀ i ∈ s, ‖z i‖ ≤ R := by
  classical
  intro i hi
  by_contra hbad
  have hiR : R < ‖z i‖ := lt_of_not_ge hbad
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k ↦ ‖z k‖) ⟨i, hi⟩
  have hjR : R < ‖z j‖ := hiR.trans_le (hmax i hi)
  have hjpos : 0 < ‖z j‖ := hR.trans hjR
  have hj0 : z j ≠ 0 := norm_pos_iff.mp hjpos
  have hratio : 0 ≤ R / ‖z j‖ := div_nonneg hR.le (norm_nonneg _)
  have hratio1 : R / ‖z j‖ < 1 := (div_lt_one hjpos).mpr hjR
  have hdecay : Tendsto (fun n : ℕ ↦ C * (R / ‖z j‖) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratio1).const_mul C
  have hzero : Tendsto (fun n : ℕ ↦ ∑ k ∈ s, (z k / z j) ^ n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [hbound] with n hn
    calc
      ‖∑ k ∈ s, (z k / z j) ^ n‖ = ‖∑ k ∈ s, z k ^ n‖ / ‖z j‖ ^ n := by
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul, norm_mul, norm_inv, norm_pow]
      _ ≤ C * R ^ n / ‖z j‖ ^ n :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = C * (R / ‖z j‖) ^ n := by rw [div_pow]; ring
  have hterm (k : ι) (hk : k ∈ s) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m)
        atTop (𝓝 (if z k / z j = 1 then 1 else 0)) := by
    apply harcos_cesaro_powers_tendsto
    rw [norm_div]
    exact (div_le_one hjpos).mpr (hmax k hk)
  have hlimit := tendsto_finsetSum s hterm
  have hmeans :
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, ∑ k ∈ s, (z k / z j) ^ m) =
      (fun n : ℕ ↦ ∑ k ∈ s, ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m) := by
    funext n
    rw [Finset.sum_comm, Finset.smul_sum]
  have heq := tendsto_nhds_unique (hmeans ▸ hzero.cesaro_smul) hlimit
  rw [Finset.sum_boole] at heq
  have hcard : 0 < (s.filter (fun k ↦ z k / z j = 1)).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj, hj0]⟩
  exact (Nat.ne_of_gt hcard) (by exact_mod_cast heq.symm)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosPrimeWeil -/
section
noncomputable section
open Finset Filter
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable (p : ℕ) [Fact p.Prime]
theorem harcosReciprocalRoots_norm_le (hp2 : p ≠ 2) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (m : ZMod p) (hm : m ≠ 0) :
    ‖harcosReciprocalRootPlus (m * a) (m * b)‖ ≤ Real.sqrt (p : ℝ) ∧
      ‖harcosReciprocalRootMinus (m * a) (m * b)‖ ≤ Real.sqrt (p : ℝ) := by
  let s := (univ : Finset (ZMod p)).erase 0 ×ˢ (univ : Finset Bool)
  let z : ZMod p × Bool → ℂ := fun i =>
    if i.2 then harcosReciprocalRootPlus (i.1 * a) (i.1 * b)
      else harcosReciprocalRootMinus (i.1 * a) (i.1 * b)
  have hsum (n : ℕ) (hn : 4 ≤ n) :
      (∑ i ∈ s, z i ^ n) =
        -(∑ k ∈ (univ : Finset (ZMod p)).erase 0,
          harcosExtensionKloosterman p a b k n) := by
    simp only [s, z, sum_product, Fintype.sum_bool, Bool.false_eq_true,
      if_false, if_true]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [harcosExtensionKloosterman_eq_reciprocalRoots p a b k ha
      (mem_erase.mp hk).1 n (by omega), neg_neg]
  have hg : ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ s, z i ^ n‖ ≤ (16 * (p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [hsum n hn, norm_neg]
    exact harcosExtensionKloosterman_total_growth p hp2 a b ha hb n hn
  have hz := harcos_norm_le_of_finset_power_sum_bound s z
    (Real.sqrt_pos.mpr (show (0 : ℝ) < p by
      exact_mod_cast (Fact.out : p.Prime).pos)) hg
  exact ⟨hz (m, true) (by simp [s, hm]), hz (m, false) (by simp [s, hm])⟩
theorem harcosReciprocalRoots_norm_eq (hp2 : p ≠ 2) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖harcosReciprocalRootPlus a b‖ = Real.sqrt (p : ℝ) ∧
      ‖harcosReciprocalRootMinus a b‖ = Real.sqrt (p : ℝ) := by
  have hle := harcosReciprocalRoots_norm_le p hp2 a b ha hb 1 one_ne_zero
  simp only [one_mul] at hle
  have hprod := congrArg norm (harcosReciprocalRoots_mul_prime a b ha hb)
  rw [norm_mul, Complex.norm_natCast] at hprod
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hpos : 0 < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hl := mul_le_mul_of_nonneg_left hle.2
    (norm_nonneg (harcosReciprocalRootPlus a b))
  have hr := mul_le_mul_of_nonneg_right hle.1
    (norm_nonneg (harcosReciprocalRootMinus a b))
  constructor <;> nlinarith [hle.1, hle.2]
theorem completeKloosterman_odd_prime_weil (hp2 : p ≠ 2)
    (a : ZMod p) (d : ℤ) (ha : a ≠ 0) (hd : (d : ZMod p) ≠ 0) :
    ‖completeKloosterman p a d‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hs : harcosReciprocalRootPlus a (d : ZMod p) +
      harcosReciprocalRootMinus a (d : ZMod p) = -completeKloosterman p a d := by
    rw [harcosReciprocalRoots_add, harcosCoefficient_one]
  have hn := harcosReciprocalRoots_norm_eq p hp2 a (d : ZMod p) ha hd
  calc
    ‖completeKloosterman p a d‖ =
        ‖harcosReciprocalRootPlus a (d : ZMod p) +
          harcosReciprocalRootMinus a (d : ZMod p)‖ := by rw [hs, norm_neg]
    _ ≤ ‖harcosReciprocalRootPlus a (d : ZMod p)‖ +
        ‖harcosReciprocalRootMinus a (d : ZMod p)‖ := norm_add_le _ _
    _ = _ := by rw [hn.1, hn.2]; ring
theorem completeKloosterman_prime_primitive_weil (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman p (a : ZMod p) d‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hone : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  by_cases hp2 : p = 2
  · subst p
    rw [completeKloosterman_eq_sum_units]
    calc
      _ ≤ ∑ u : (ZMod 2)ˣ, ‖ZMod.stdAddChar
        ((a : ZMod 2) * (u : ZMod 2) + (d : ZMod 2) * (↑u⁻¹ : ZMod 2))‖ :=
          norm_sum_le _ _
      _ = 1 := by simp only [stdAddChar_norm, sum_const, card_univ,
        ZMod.card_units, nsmul_eq_mul]; norm_num
      _ ≤ _ := by linarith
  by_cases ha : (a : ZMod p) = 0
  · have hd : ¬ (p : ℤ) ∣ d :=
      hprimitive.resolve_left (not_not.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha))
    rw [ha, completeKloosterman_prime_zero_left p d hd, norm_neg, norm_one]
    linarith
  by_cases hd : (d : ZMod p) = 0
  · have he : completeKloosterman p (a : ZMod p) d =
        completeKloosterman p (a : ZMod p) 0 := by
      simp only [completeKloosterman_eq, hd, Int.cast_zero]
    rw [he, completeKloosterman_prime_zero_frequency p _ ha, norm_neg, norm_one]
    linarith
  exact completeKloosterman_odd_prime_weil p hp2 (a : ZMod p) d ha hd
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePower -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_modulus_congr (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
private theorem oddPrimePower_unit_frequencies_sqrt (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 2 ≤ k) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrpos : 1 ≤ r := by omega
    subst k
    rw [oddPrimePower_modulus_congr _ _ (pow_add p r r) a d]
    have hs : Real.sqrt (((p ^ r * p ^ r : ℕ) : ℝ)) = (p : ℝ) ^ r := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
    rw [pow_add, hs]
    exact completeKloosterman_odd_even_power_norm_le p r hp2 hrpos a d ha hd
  · have hrpos : 1 ≤ r := by omega
    subst k
    have hq : p ^ (2 * r + 1) = p * (p ^ r * p ^ r) := by
      rw [pow_succ, mul_comm 2 r, pow_mul, pow_two]
      ring
    rw [oddPrimePower_modulus_congr _ _ hq a d]
    have hs : Real.sqrt (((p * (p ^ r * p ^ r) : ℕ) : ℝ)) =
        (p : ℝ) ^ r * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p),
        Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
      ring
    rw [hq, hs]
    simpa only [mul_assoc] using
      completeKloosterman_odd_odd_power_norm_le p r hp2 hrpos a d ha hd
theorem completeKloosterman_odd_prime_power_primitive_sqrt (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  by_cases hk1 : k = 1
  · subst k
    rw [oddPrimePower_modulus_congr _ _ (pow_one p) a d]
    simpa only [pow_one] using completeKloosterman_prime_primitive_weil p a d hprimitive
  have hk2 : 2 ≤ k := by omega
  have hq : p ^ k = p * p ^ ((k - 2) + 1) := by
    rw [← pow_succ']
    congr 1
    omega
  by_cases ha : (p : ℤ) ∣ a
  · have hd := hprimitive.resolve_left (not_not.mpr ha)
    rw [oddPrimePower_modulus_congr _ _ hq a d,
      completeKloosterman_prime_power_vanish_left p (k - 2) a d ha hd, norm_zero]
    positivity
  by_cases hd : (p : ℤ) ∣ d
  · rw [oddPrimePower_modulus_congr _ _ hq a d,
      completeKloosterman_prime_power_vanish p (k - 2) a d ha hd, norm_zero]
    positivity
  exact oddPrimePower_unit_frequencies_sqrt p k hp2 hk2 a d ha hd
theorem completeKloosterman_odd_prime_power_primitive_weil (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases k with _ | k
  · rw [oddPrimePower_modulus_congr _ _ (pow_zero p) a d,
      completeKloosterman_modulus_one, norm_one]
    norm_num
  · refine (completeKloosterman_odd_prime_power_primitive_sqrt p (k + 1) hp2
      (by omega) a d hprimitive).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ k + 1 + 1 by omega))
      (Real.sqrt_nonneg _)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTwoPowerRoots -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem two_power_dvd_factor (n : ℕ) (x y : ℤ)
    (hx : ¬ 4 ∣ x) (hxy : (2 : ℤ) ^ (n + 1) ∣ x * y) :
    (2 : ℤ) ^ n ∣ y := by
  by_cases hx2 : (2 : ℤ) ∣ x
  · obtain ⟨z, rfl⟩ := hx2
    have hz : ¬ (2 : ℤ) ∣ z := by
      rintro ⟨w, rfl⟩
      apply hx
      exact ⟨w, by ring⟩
    have hh : (2 : ℤ) ^ n ∣ z * y := by
      apply (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp
      simpa only [pow_succ', mul_assoc] using hxy
    exact Int.prime_two.pow_dvd_of_dvd_mul_left n hz hh
  · exact (pow_dvd_pow 2 (Nat.le_succ n)).trans
      (Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1) hx2 hxy)
private theorem two_power_square_congruence (n : ℕ) (x y : ℤ)
    (hy : ¬ (2 : ℤ) ∣ y) (hxy : (2 : ℤ) ^ (n + 1) ∣ x ^ 2 - y ^ 2) :
    (2 : ℤ) ^ n ∣ x - y ∨ (2 : ℤ) ^ n ∣ x + y := by
  have hp : (2 : ℤ) ^ (n + 1) ∣ (x - y) * (x + y) := by
    convert hxy using 1
    ring
  by_cases hm : (4 : ℤ) ∣ x - y
  · have hn : ¬ (4 : ℤ) ∣ x + y := by
      intro hn
      obtain ⟨u, hu⟩ := hm
      obtain ⟨v, hv⟩ := hn
      exact hy ⟨v - u, by omega⟩
    exact Or.inl (two_power_dvd_factor n (x + y) (x - y) hn
      (by simpa only [mul_comm] using hp))
  · exact Or.inr (two_power_dvd_factor n (x - y) (x + y) hm hp)
theorem two_power_unit_quadratic_root_card_le_four (n : ℕ) (a d : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) :
    (univ.filter fun v : ZMod (2 ^ n * 2) ↦
      IsUnit v ∧ (a : ZMod (2 ^ n * 2)) * v ^ 2 = (d : ZMod (2 ^ n * 2))).card ≤
      4 := by
  classical
  let s := univ.filter fun v : ZMod (2 ^ n * 2) ↦
    IsUnit v ∧ (a : ZMod (2 ^ n * 2)) * v ^ 2 = (d : ZMod (2 ^ n * 2))
  let f := ZMod.castHom (Nat.dvd_mul_right (2 ^ n) 2) (ZMod (2 ^ n))
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective v
    have hv' := (mem_filter.mp hv).2
    have hy : ¬ (2 : ℤ) ∣ y := by
      intro hy
      have hunit := hv'.1.map
        (ZMod.castHom (show 2 ∣ 2 ^ n * 2 from dvd_mul_left 2 _) (ZMod 2))
      have hz : (y : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mpr hy
      exact hunit.ne_zero (by simpa only [map_intCast] using hz)
    have hsub : s ⊆ univ.filter fun u ↦ f u ∈ ({f (y : ZMod (2 ^ n * 2)),
        -f (y : ZMod (2 ^ n * 2))} : Finset (ZMod (2 ^ n))) := by
      intro u hu
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
      have hu' := (mem_filter.mp hu).2
      have hz : ((a * (x ^ 2 - y ^ 2) : ℤ) : ZMod (2 ^ n * 2)) = 0 := by
        push_cast
        linear_combination hu'.2 - hv'.2
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have hsq : (2 : ℤ) ^ (n + 1) ∣ x ^ 2 - y ^ 2 := by
        apply Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1) ha
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ] using hdvd
      have he := two_power_square_congruence n x y hy hsq
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        f, map_intCast]
      rcases he with hm | hp
      · left
        apply sub_eq_zero.mp
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (2 ^ n)).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm)
        simpa only [Int.cast_sub] using this
      · right
        apply eq_neg_iff_add_eq_zero.mpr
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) (2 ^ n)).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hp)
        simpa only [Int.cast_add] using this
    have hc := card_le_card hsub
    rw [zmod_reduction_preimage_card] at hc
    have hcard : ({f (y : ZMod (2 ^ n * 2)),
        -f (y : ZMod (2 ^ n * 2))} : Finset (ZMod (2 ^ n))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact hc.trans (Nat.mul_le_mul_right 2 hcard)
  · change s.card ≤ 4
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTwoPower -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem two_power_modulus_congr (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d =
      completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
private theorem two_power_layer_norm_le (q r : ℕ) [NeZero q] [NeZero r]
    (hqr : q ∣ r) (a d : ℤ) :
    ‖completeKloosterman (q * r) (a : ZMod (q * r)) d‖ ≤
      (r : ℝ) * ((univ.filter fun v : ZMod q ↦
        IsUnit v ∧ (a : ZMod q) * v ^ 2 = (d : ZMod q)).card : ℝ) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  let s := univ.filter fun v : ZMod q ↦
    IsUnit v ∧ (a : ZMod q) * v ^ 2 = (d : ZMod q)
  have ht : (r : ZMod (q * r)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    obtain ⟨c, hc⟩ := hqr
    exact ⟨c, by rw [hc]; ring⟩
  have hloc := completeKloosterman_square_zero_localization (q * r)
    (a : ZMod (q * r)) (r : ZMod (q * r)) d ht
  simp only [zmod_mul_modulus_eq_zero_iff, map_sub, map_mul, map_pow, map_intCast,
    sub_eq_zero] at hloc
  have hnorm :
      ‖completeKloosterman (q * r) (a : ZMod (q * r)) d‖ ≤
        ((univ.filter fun u : ZMod (q * r) ↦
          IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)).card : ℝ) := by
    rw [hloc]
    convert norm_sum_le univ (fun u : ZMod (q * r) ↦
      if IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)
      then ZMod.stdAddChar ((a : ZMod (q * r)) * u + (d : ZMod (q * r)) * u⁻¹)
      else 0) using 1
    simp only [apply_ite norm, stdAddChar_norm, norm_zero, sum_boole]
  have hcard :
      (univ.filter fun u : ZMod (q * r) ↦
        IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)).card ≤ s.card * r := by
    rw [← zmod_reduction_preimage_card]
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and, s] at hu ⊢
    exact ⟨hu.1.map f, hu.2⟩
  exact hnorm.trans (by exact_mod_cast hcard.trans_eq (Nat.mul_comm s.card r))
private theorem two_power_stationary_bound (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (a d : ℤ) (ha : ¬ (2 : ℤ) ∣ a) :
    ‖completeKloosterman (2 ^ (n + m)) (a : ZMod (2 ^ (n + m))) d‖ ≤
      4 * (2 : ℝ) ^ m := by
  have hroot :
      (univ.filter fun v : ZMod (2 ^ n) ↦
        IsUnit v ∧ (a : ZMod (2 ^ n)) * v ^ 2 = (d : ZMod (2 ^ n))).card ≤ 4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    convert! two_power_unit_quadratic_root_card_le_four j a d ha using 1
  have hl := two_power_layer_norm_le (2 ^ n) (2 ^ m) (pow_dvd_pow 2 hnm) a d
  suffices h : ‖completeKloosterman (2 ^ n * 2 ^ m)
      (a : ZMod (2 ^ n * 2 ^ m)) d‖ ≤ 4 * (2 : ℝ) ^ m by
    convert! h using 1
    exact congrArg norm (two_power_modulus_congr _ _ (pow_add 2 n m) a d)
  refine hl.trans ?_
  have hr : ((univ.filter fun v : ZMod (2 ^ n) ↦
      IsUnit v ∧ (a : ZMod (2 ^ n)) * v ^ 2 = (d : ZMod (2 ^ n))).card : ℝ) ≤ 4 :=
    by exact_mod_cast hroot
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
    mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (2 ^ m : ℕ) by positivity)
private theorem two_power_trivial_norm_le (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤ (q : ℝ) := by
  classical
  rw [completeKloosterman_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : ZMod q, (1 : ℝ) := by
      apply sum_le_sum
      intro u _
      split_ifs <;> simp
    _ = (q : ℝ) := by simp
private theorem two_power_sqrt_even (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * n)) = (2 : ℝ) ^ n := by
  rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]
private theorem two_power_sqrt_odd (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * n + 1)) = (2 : ℝ) ^ n * Real.sqrt 2 := by
  rw [pow_succ, Real.sqrt_mul (by positivity), two_power_sqrt_even]
private theorem two_power_odd_coefficient_bound :
    (8 : ℝ) ≤ 6 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith
private theorem two_power_primitive_odd_left (k : ℕ) (a d : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) :
    ‖completeKloosterman (2 ^ k) (a : ZMod (2 ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
  by_cases hk : k < 4
  · have ht := two_power_trivial_norm_le (2 ^ k) a d
    have hs : (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num only [pow_one, Nat.cast_add, Nat.cast_one]
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_nonneg (2 : ℝ)
        nlinarith
      · norm_num [show Real.sqrt (4 : ℝ) = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      · norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ,
          pow_zero, one_mul]
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
        have hp := Real.sqrt_nonneg (8 : ℝ)
        nlinarith
    exact ht.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs)
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨n, he | ho⟩ := Nat.even_or_odd' k
    · subst k
      have hn : 2 ≤ n := by omega
      have ht := two_power_stationary_bound n n (by omega) le_rfl a d ha
      rw [show n + n = 2 * n by omega] at ht
      rw [two_power_sqrt_even]
      refine ht.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show 4 ≤ 2 * n + 1 by omega)
    · subst k
      have hn : 2 ≤ n := by omega
      have ht := two_power_stationary_bound n (n + 1) (by omega) (by omega) a d ha
      rw [show n + (n + 1) = 2 * n + 1 by omega] at ht
      rw [two_power_sqrt_odd]
      refine ht.trans ?_
      have hc : (6 : ℝ) ≤ ((2 * n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * n + 1 + 1)
      have hcoef := two_power_odd_coefficient_bound.trans
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg 2))
      calc
        4 * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 8 := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ n * (((2 * n + 1 + 1 : ℕ) : ℝ) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by ring
theorem completeKloosterman_two_power_primitive_weil (k : ℕ) (a d : ℤ)
    (hprimitive : ¬ (2 : ℤ) ∣ a ∨ ¬ (2 : ℤ) ∣ d) :
    ‖completeKloosterman (2 ^ k) (a : ZMod (2 ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
  rcases hprimitive with ha | hd
  · exact two_power_primitive_odd_left k a d ha
  · rw [completeKloosterman_symm]
    exact two_power_primitive_odd_left k d a hd
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobalPrimePower -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_completeKloosterman_congr_modulus (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
theorem localGlobal_completeKloosterman_one (a d : ℤ) :
    completeKloosterman 1 (a : ZMod 1) d = 1 := by
  rw [completeKloosterman_eq_sum_units]
  have hz (z : ZMod 1) : z = 0 := Subsingleton.elim _ _
  simp [hz]
theorem localGlobal_prime_power_descent_norm (p k : ℕ) [Fact p.Prime] (a d : ℤ) :
    ‖completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
        (p * d)‖ ≤
      (p : ℝ) * ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ := by
  have hp : p.Prime := Fact.out
  have hφ : (p ^ (k + 1)).totient ≤ p * (p ^ k).totient := by
    cases k with
    | zero => simpa using Nat.totient_le p
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ]
      exact le_of_eq (by ring)
  have hpos : (0 : ℝ) < (p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hs : completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
      (p * d) = ((p ^ (k + 1)).totient : ℂ) / ((p ^ k).totient : ℂ) *
        completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d := by
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ p k),
      completeKloosterman_common_factor]
    rw [pow_succ]
  rw [hs, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast hφ
theorem localGlobal_gcd_scale (p n : ℕ) (a d : ℤ) :
    (p * n).gcd ((p * a : ℤ).natAbs.gcd (p * d : ℤ).natAbs) =
      p * n.gcd (a.natAbs.gcd d.natAbs) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
theorem localGlobal_sqrt_scale (p n g : ℕ) :
    Real.sqrt (p * g : ℕ) * Real.sqrt (p * n : ℕ) =
      (p : ℝ) * Real.sqrt g * Real.sqrt n := by
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt g * Real.sqrt n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring
theorem completeKloosterman_prime_power_weil_of_primitive
    (p : ℕ) [Fact p.Prime]
    (hlocal : ∀ (k : ℕ) (a d : ℤ), (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (k : ℕ) (a d : ℤ) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k).gcd (a.natAbs.gcd d.natAbs)) *
        Real.sqrt (p ^ k : ℕ) := by
  induction k generalizing a d with
  | zero =>
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p),
      localGlobal_completeKloosterman_one]
    simp
  | succ k ih =>
    by_cases hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d
    · apply (hlocal (k + 1) a d hprimitive).trans
      have hg : (1 : ℝ) ≤ Real.sqrt ((p ^ (k + 1)).gcd (a.natAbs.gcd d.natAbs)) :=
        Real.one_le_sqrt.mpr (by
          exact_mod_cast Nat.gcd_pos_of_pos_left (a.natAbs.gcd d.natAbs)
            (pow_pos (Fact.out : p.Prime).pos (k + 1)))
      have hs := mul_le_mul_of_nonneg_left hg
        (show (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ (k + 1) : ℕ))
    · obtain ⟨a', rfl⟩ := (not_or.mp hprimitive).1 |> not_not.mp
      obtain ⟨d', rfl⟩ := (not_or.mp hprimitive).2 |> not_not.mp
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) (a' : ZMod (p ^ k)) d'‖ :=
          localGlobal_prime_power_descent_norm p k a' d'
        _ ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) *
            Real.sqrt ((p ^ k).gcd (a'.natAbs.gcd d'.natAbs)) *
            Real.sqrt (p ^ k : ℕ)) :=
          mul_le_mul_of_nonneg_left (ih a' d') (Nat.cast_nonneg p)
        _ = ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((p ^ (k + 1)).gcd
              ((p * a' : ℤ).natAbs.gcd (p * d' : ℤ).natAbs)) *
              Real.sqrt (p ^ (k + 1) : ℕ)) := by
          rw [pow_succ', localGlobal_gcd_scale, localGlobal_sqrt_scale]
          ring
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact_mod_cast Nat.le_succ k
theorem localGlobal_card_divisors_prime_power (p k : ℕ) [Fact p.Prime] :
    (p ^ k).divisors.card = k + 1 := by
  simp [Nat.divisors_prime_pow (Fact.out : p.Prime)]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobal -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_bezout_coprime (m n : ℕ) (h : m.Coprime n) :
    m.Coprime (m.gcdB n).natAbs ∧ n.Coprime (m.gcdA n).natAbs := by
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hb : IsCoprime (m : ℤ) (m.gcdB n) :=
    ⟨m.gcdA n, (n : ℤ), by simpa only [mul_comm] using he⟩
  have ha : IsCoprime (n : ℤ) (m.gcdA n) :=
    ⟨m.gcdB n, (m : ℤ), by simpa only [mul_comm, add_comm] using he⟩
  constructor
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hb
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp ha
theorem localGlobal_gcd_twist (q : ℕ) (b a d : ℤ) (hb : q.Coprime b.natAbs) :
    q.gcd ((a * b).natAbs.gcd (d * b).natAbs) = q.gcd (a.natAbs.gcd d.natAbs) := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_right]
  exact hb.symm.gcd_mul_right_cancel_right _
theorem localGlobal_gcd_coprime_mul (m n g : ℕ) (h : m.Coprime n) :
    (m * n).gcd g = m.gcd g * n.gcd g := by
  simpa only [Nat.gcd_comm] using h.gcd_mul g
theorem localGlobal_weil_envelope_mul (m n g : ℕ) (h : m.Coprime n) :
    ((m * n).divisors.card : ℝ) * Real.sqrt ((m * n).gcd g) * Real.sqrt (m * n : ℕ) =
      ((m.divisors.card : ℝ) * Real.sqrt (m.gcd g) * Real.sqrt m) *
        ((n.divisors.card : ℝ) * Real.sqrt (n.gcd g) * Real.sqrt n) := by
  rw [h.card_divisors_mul, localGlobal_gcd_coprime_mul m n g h]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (m.gcd g)),
    Real.sqrt_mul (Nat.cast_nonneg m)]
  ring
theorem completeKloosterman_weil_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) * Real.sqrt q := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (a d : ℤ),
      ‖completeKloosterman q (a : ZMod q) d‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) *
          Real.sqrt q := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq a d
      let : Fact p.Prime := ⟨hp⟩
      rw [localGlobal_card_divisors_prime_power]
      exact completeKloosterman_prime_power_weil_of_primitive p
        (fun k a d ↦ hlocal p k inferInstance a d) k a d
    · intro m n hm hn hmn hmBound hnBound hq a d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      rw [completeKloosterman_crt m n hmn, norm_mul]
      have hleft := hmBound inferInstance (a * m.gcdB n) (d * m.gcdB n)
      have hright := hnBound inferInstance (a * m.gcdA n) (d * m.gcdA n)
      rw [localGlobal_gcd_twist m _ a d htwist.1] at hleft
      rw [localGlobal_gcd_twist n _ a d htwist.2] at hright
      rw [localGlobal_weil_envelope_mul m n _ hmn]
      exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
  exact hall q inferInstance a d
theorem completeKloosterman_weil_zmod_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q := by
  simpa only [Int.natAbs_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using
    completeKloosterman_weil_of_primitive_prime_power hlocal q (m.val : ℤ) d
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_prime_power_primitive_weil (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ) := by
  by_cases hp : p = 2
  · subst p
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      completeKloosterman_two_power_primitive_weil k a d hprimitive
  · exact completeKloosterman_odd_prime_power_primitive_weil p k hp a d hprimitive
theorem completeKloosterman_weil_zmod (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  exact completeKloosterman_weil_zmod_of_primitive_prime_power
    (fun p k _ a d ↦ completeKloosterman_prime_power_primitive_weil p k a d) q m d
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
/-!
The dyadic rank-three pair-mass bound for the actual coprime multiplier.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIIMovingPair
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1Transfer.TypeIII
end H1Transfer.TypeIII
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
theorem completeKloosterman_modulus_one (m : ZMod 1) (d : ℤ) :
    completeKloosterman 1 m d = 1 := by
  have hu (u : ZMod 1) : IsUnit u := by
    rw [Subsingleton.elim u 1]; exact isUnit_one
  have he (u : ZMod 1) : ZMod.stdAddChar u = 1 := by
    rw [Subsingleton.elim u 0]; simp
  rw [completeKloosterman_eq]
  simp only [hu, if_true, he, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_one, one_mul]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_weil_zmod (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  exact _root_.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.completeKloosterman_weil_zmod q m d
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
@[simp]
theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- BombieriVinogradov.Proof.LargeSieve.AdditiveOrthogonality -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
theorem stdAddCharOrthogonality {q : Nat} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q : Complex) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
end BombieriVinogradov.LargeSieve
end
end
/- H2WeilBridge -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Kloosterman
theorem complete_weil_literal (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖∑ u : ZMod q, if IsUnit u then
      ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  rw [← completeKloosterman_eq]
  exact completeKloosterman_weil_zmod q m d
end TwinH2.Kloosterman
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h
theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, if_neg hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, if_pos hh]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1BTypeIIICompletionCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
variable {m n : ℕ}
abbrev CompletionIntegerUnit (n : ℕ) (z : ℤ) :=
  {u : (ZMod n)ˣ // (u : ZMod n) = (z : ZMod n)}
def CompletionIntegerUnit.ofIsUnit {k : ℕ} {z : ℤ} (h : IsUnit (z : ZMod k)) :
    CompletionIntegerUnit k z := ⟨h.unit, h.unit_spec⟩
private theorem stdAddChar_lift_fst [NeZero m] [NeZero n] [NeZero (m*n)] (u : ℕ) :
    ZMod.stdAddChar (↑(n*u) : ZMod (m*n)) = ZMod.stdAddChar (u : ZMod m) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_mul]
  congr 1
  field_simp [hm, hn] <;> ring
private theorem stdAddChar_lift_snd [NeZero m] [NeZero n] [NeZero (m*n)] (u : ℕ) :
    ZMod.stdAddChar (↑(m*u) : ZMod (m*n)) = ZMod.stdAddChar (u : ZMod n) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_mul]
  congr 1
  field_simp [hm, hn] <;> ring
theorem stdAddChar_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (z : ZMod (m*n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (n : ZMod m)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (m : ZMod n)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let x := (e z).1 * (n : ZMod m)⁻¹
  let y := (e z).2 * (m : ZMod n)⁻¹
  have hx : (n : ZMod m)*x = (e z).1 := by
    calc
      _ = (e z).1 * ((n : ZMod m) * (n : ZMod m)⁻¹) := by dsimp only [x]; ac_rfl
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one n h.symm, mul_one]
  have hy : (m : ZMod n)*y = (e z).2 := by
    calc
      _ = (e z).2 * ((m : ZMod n) * (m : ZMod n)⁻¹) := by dsimp only [y]; ac_rfl
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one m h, mul_one]
  have hz : z = (↑(n*x.val) : ZMod (m*n)) + (↑(m*y.val) : ZMod (m*n)) := by
    apply e.injective
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    apply Prod.ext
    · change (e z).1 = (n : ZMod m) * (x.val : ZMod m) + (m : ZMod m) * (y.val : ZMod m)
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] using hx.symm
    · change (e z).2 = (n : ZMod n) * (x.val : ZMod n) + (m : ZMod n) * (y.val : ZMod n)
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add] using hy.symm
  calc
    ZMod.stdAddChar z =
      ZMod.stdAddChar (↑(n*x.val) : ZMod (m*n)) *
        ZMod.stdAddChar (↑(m*y.val) : ZMod (m*n)) := by
      rw [← AddChar.map_add_eq_mul, ← hz]
    _ = _ := by
      simp only [stdAddChar_lift_fst, stdAddChar_lift_snd, ZMod.natCast_zmod_val, x, y, e]
def completedUnitsCRT (h : m.Coprime n) : (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
theorem completedUnitsCRT_fst (h : m.Coprime n) (b : (ZMod (m*n))ˣ) :
    (↑(completedUnitsCRT h b).1 : ZMod m) =
      (ZMod.chineseRemainder h (b : ZMod (m*n))).1 := rfl
theorem completedUnitsCRT_snd (h : m.Coprime n) (b : (ZMod (m*n))ˣ) :
    (↑(completedUnitsCRT h b).2 : ZMod n) =
      (ZMod.chineseRemainder h (b : ZMod (m*n))).2 := rfl
theorem completedUnit_sum_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (ℓ : ZMod (m*n))
    (F : (ZMod m)ˣ → ℂ) (G : (ZMod n)ˣ → ℂ) :
    (∑ b : (ZMod (m*n))ˣ, ZMod.stdAddChar (ℓ * (b : ZMod (m*n))) *
        F (completedUnitsCRT h b).1 * G (completedUnitsCRT h b).2) =
      (∑ b : (ZMod m)ˣ, ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).1 *
          (n : ZMod m)⁻¹ * (b : ZMod m)) * F b) *
        (∑ b : (ZMod n)ˣ, ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).2 *
          (m : ZMod n)⁻¹ * (b : ZMod n)) * G b) := by
  let FL (b : (ZMod m)ˣ) := ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).1 *
          (n : ZMod m)⁻¹ * (b : ZMod m)) * F b
  let GR (b : (ZMod n)ˣ) := ZMod.stdAddChar ((ZMod.chineseRemainder h ℓ).2 *
          (m : ZMod n)⁻¹ * (b : ZMod n)) * G b
  calc
    _ = ∑ b : (ZMod (m*n))ˣ, FL (completedUnitsCRT h b).1 * GR (completedUnitsCRT h b).2 := by
      apply sum_congr rfl
      intro b _
      rw [stdAddChar_crt h]
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, FL, GR,
        completedUnitsCRT_fst, completedUnitsCRT_snd]
      rw [mul_right_comm (ZMod.chineseRemainder h ℓ).1,
        mul_right_comm (ZMod.chineseRemainder h ℓ).2]
      ring
    _ = ∑ b : (ZMod m)ˣ × (ZMod n)ˣ, FL b.1 * GR b.2 :=
      Equiv.sum_comp (completedUnitsCRT h).toEquiv (fun b => FL b.1 * GR b.2)
    _ = _ := by
      change (∑ b : (ZMod m)ˣ × (ZMod n)ˣ, FL b.1 * GR b.2) = (∑ b, FL b) * ∑ b, GR b
      rw [Fintype.sum_prod_type, sum_mul]
      simp_rw [mul_sum]
end H1Tail.TypeIII
end
end
/- H1TripleKloosterman -/
section
noncomputable section
open Finset
open BombieriVinogradov.LargeSieve
namespace H1Transfer.TypeIII
variable {p : ℕ} [Fact p.Prime]
private abbrev phase (z : ZMod p) : ℂ := ZMod.stdAddChar z
private theorem sum_phase (a : ZMod p) :
    (∑ b : ZMod p, phase (a*b)) = if a = 0 then (p : ℂ) else 0 := by
  simpa [phase, eq_comm] using stdAddCharOrthogonality (0 : ZMod p) a
private theorem sum_units_add_zero (f : ZMod p → ℂ) :
    (∑ u : (ZMod p)ˣ, f (u : ZMod p)) + f 0 = ∑ b : ZMod p, f b := by
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, fun _ _ h => Units.ext h⟩
  have he : univ.map e = (univ : Finset (ZMod p)).erase 0 := by
    ext z
    simp only [Finset.mem_map, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨u, h⟩ => h ▸ u.ne_zero, fun hz => ⟨Units.mk0 z hz, rfl⟩⟩
  have hzero : (0 : ZMod p) ∈ (univ : Finset (ZMod p)) := mem_univ _
  have h := sum_erase_add univ f hzero
  rw [← he, sum_map] at h
  change (∑ u : (ZMod p)ˣ, f (u : ZMod p)) + f 0 = ∑ b : ZMod p, f b at h
  exact h
private theorem sum_unit_phase (a : ZMod p) :
    (∑ b : (ZMod p)ˣ, phase (a*(b : ZMod p))) =
      (if a = 0 then (p : ℂ) else 0) - 1 := by
  have h := sum_units_add_zero (fun b => phase (a*b))
  rw [sum_phase] at h
  simpa [eq_sub_iff_add_eq, phase] using h
def rankTwo (a : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, phase ((u : ZMod p) + a*(↑u⁻¹ : ZMod p))
def rankThree (a : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ r : (ZMod p)ˣ, rankTwo (r : ZMod p) * phase (a*(↑r⁻¹ : ZMod p))
theorem rankThree_eq_double (a : ZMod p) : rankThree a = (p : ℂ)⁻¹ *
    ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
      phase ((x : ZMod p)+(y : ZMod p)+a*(↑(x*y)⁻¹ : ZMod p)) := by
  unfold rankThree
  congr 1
  simp_rw [rankTwo, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  let f (r : (ZMod p)ˣ) :=
    phase ((x : ZMod p)+(r : ZMod p)*(↑x⁻¹ : ZMod p)) * phase (a*(↑r⁻¹ : ZMod p))
  calc
    (∑ r, f r) = ∑ y : (ZMod p)ˣ, f (x*y) := (Equiv.sum_comp (Equiv.mulLeft x) f).symm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have he : (↑(x*y) : ZMod p)*(↑x⁻¹ : ZMod p) = (y : ZMod p) := by
        rw [← Units.val_mul, mul_comm x y, mul_assoc, mul_inv_cancel, mul_one]
      dsimp only [f]
      rw [← AddChar.map_add_eq_mul, he]
private theorem rankTwo_sum : (∑ r : (ZMod p)ˣ, rankTwo (r : ZMod p)) = 1 := by
  unfold rankTwo
  rw [sum_comm]
  have h (u : (ZMod p)ˣ) :
      (∑ r : (ZMod p)ˣ, phase ((u : ZMod p) + (r : ZMod p)*(↑u⁻¹ : ZMod p))) =
        phase (u : ZMod p) * (-1) := by
    calc
      _ = phase (u : ZMod p) * ∑ r : (ZMod p)ˣ, phase ((↑u⁻¹ : ZMod p)*(r : ZMod p)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        rw [← AddChar.map_add_eq_mul, mul_comm (r : ZMod p) (↑u⁻¹ : ZMod p)]
      _ = _ := by rw [sum_unit_phase, if_neg (u⁻¹).ne_zero, zero_sub]
  simp_rw [h]
  rw [← sum_mul]
  have hsum : (∑ u : (ZMod p)ˣ, phase (u : ZMod p)) = -1 := by
    simpa using (sum_unit_phase (1 : ZMod p))
  rw [hsum]
  norm_num
theorem rankThree_zero : rankThree (0 : ZMod p) = (p : ℂ)⁻¹ := by
  simp only [rankThree, zero_mul, phase, AddChar.map_zero_eq_one, mul_one]
  rw [rankTwo_sum, mul_one]
private theorem rankThree_full_transform (t c : ZMod p) :
    (∑ b : ZMod p, phase (t*b) * rankThree (c*b)) =
      ∑ r : (ZMod p)ˣ, if t+c*(↑r⁻¹ : ZMod p) = 0 then rankTwo (r : ZMod p) else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hterm (b : ZMod p) :
      phase (t*b) * rankThree (c*b) = (p : ℂ)⁻¹ *
        ∑ r : (ZMod p)ˣ, rankTwo (r : ZMod p) * phase ((t+c*(↑r⁻¹ : ZMod p))*b) := by
    unfold rankThree
    rw [mul_left_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hterm]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, sum_phase]
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  split_ifs
  · field_simp
  · simp only [mul_zero]
theorem rankThree_single_transform (t : ZMod p) (c : (ZMod p)ˣ) :
    (∑ b : (ZMod p)ˣ, phase (t*(b : ZMod p)) * rankThree ((c : ZMod p)*(b : ZMod p))) =
      (if t = 0 then 0 else rankTwo (-(c : ZMod p)/t)) - (p : ℂ)⁻¹ := by
  have hsum : (∑ r : (ZMod p)ˣ,
      if t+(c : ZMod p)*(↑r⁻¹ : ZMod p) = 0 then rankTwo (r : ZMod p) else 0) =
      if t = 0 then 0 else rankTwo (-(c : ZMod p)/t) := by
    by_cases ht : t = 0
    · subst t
      have hne (r : (ZMod p)ˣ) : (c : ZMod p)*(↑r⁻¹ : ZMod p) ≠ 0 :=
        mul_ne_zero c.ne_zero (r⁻¹).ne_zero
      simp only [zero_add, if_neg (hne _), sum_const_zero, if_true]
    · let r₀ := Units.mk0 (-(c : ZMod p)/t) (div_ne_zero (neg_ne_zero.mpr c.ne_zero) ht)
      have hrel (r : (ZMod p)ˣ) : t+(c : ZMod p)*(↑r⁻¹ : ZMod p) = 0 ↔ r = r₀ := by
        have hmul : t+(c : ZMod p)*(↑r⁻¹ : ZMod p) = 0 ↔ t*(r : ZMod p)+(c : ZMod p) = 0 := by
          have he : t+(c : ZMod p)*(↑r⁻¹ : ZMod p) =
              (t*(r : ZMod p)+(c : ZMod p))/(r : ZMod p) := by
            rw [← ZMod.inv_coe_unit]
            field_simp [r.ne_zero]
          rw [he, div_eq_zero_iff, or_iff_left r.ne_zero]
        rw [hmul, add_eq_zero_iff_eq_neg, mul_comm t (r : ZMod p), ← eq_div_iff ht]
        change (r : ZMod p) = (r₀ : ZMod p) ↔ r = r₀
        exact ⟨Units.ext, congrArg Units.val⟩
      simp_rw [hrel, if_neg ht]
      rw [Fintype.sum_eq_single r₀ (fun r hr => if_neg hr), if_pos rfl]
      rfl
  have h := sum_units_add_zero (fun b => phase (t*b) * rankThree ((c : ZMod p)*b))
  simp only [mul_zero, phase, AddChar.map_zero_eq_one, rankThree_zero, one_mul] at h
  rw [rankThree_full_transform, hsum] at h
  exact (eq_sub_iff_add_eq).2 h
private theorem rankTwo_bound (a : ZMod p) : ‖rankTwo a‖ ≤ 2*Real.sqrt p := by
  let f (u : ZMod p) : ℂ := if IsUnit u then phase (u+a*u⁻¹) else 0
  have hrepr : (∑ u : ZMod p, f u) = rankTwo a := by
    have h := sum_units_add_zero f
    have hzero : f 0 = 0 := if_neg not_isUnit_zero
    rw [hzero, add_zero] at h
    have hf (u : (ZMod p)ˣ) : f (u : ZMod p) = phase ((u : ZMod p)+a*(↑u⁻¹ : ZMod p)) := by
      unfold f
      rw [if_pos u.isUnit, ZMod.inv_coe_unit]
    simp_rw [hf] at h
    exact h.symm
  have hp : p.Prime := Fact.out
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  have hv : (1 : ZMod p).val = 1 := by simpa using (ZMod.val_natCast_of_lt hp.one_lt)
  have hwe := TwinH2.Kloosterman.complete_weil_literal p (1 : ZMod p) (a.val : ℤ)
  rw [← hrepr]
  simpa [f, hcard, hv, ZMod.natCast_zmod_val] using hwe
theorem rankThree_single_transform_le (t : ZMod p) (c : (ZMod p)ˣ) :
    ‖∑ b : (ZMod p)ˣ, phase (t*(b : ZMod p)) * rankThree ((c : ZMod p)*(b : ZMod p))‖ ≤
      2*Real.sqrt p+(p : ℝ)⁻¹ := by
  rw [rankThree_single_transform]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_inv, Complex.norm_natCast]
  refine add_le_add ?_ le_rfl
  split_ifs
  · simp only [norm_zero]
    positivity
  · exact rankTwo_bound _
private theorem fourier_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℂ) (g : κ → ℂ) (u : ι → ZMod p) (v : κ → ZMod p) (t : ZMod p) :
    (∑ b : ZMod p, (∑ r, f r*phase (u r*b)) * star (∑ s, g s*phase (v s*b)) * phase (t*b)) =
      (p : ℂ) * ∑ r, ∑ s, if t+u r-v s = 0 then f r*star (g s) else 0 := by
  calc
    _ = ∑ r, ∑ s, (f r*star (g s)) * ∑ b : ZMod p, phase ((t+u r-v s)*b) := by
      simp_rw [star_sum, star_mul, star_stdAddChar_apply, sum_mul_sum, sum_mul]
      rw [sum_comm (s := (univ : Finset (ZMod p))) (t := (univ : Finset ι))]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      calc
        _ = (f r*star (g s)) * ((phase (u r*b)*phase (-(v s*b)))*phase (t*b)) := by ring
        _ = _ := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 2
          ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [sum_phase]
      split_ifs <;> ring
private theorem shared_relation (t c : ZMod p) (r s : (ZMod p)ˣ) :
    t+(↑r⁻¹ : ZMod p)-c*(↑s⁻¹ : ZMod p) = 0 ↔
      (1+t*(r : ZMod p))*(s : ZMod p) = c*(r : ZMod p) := by
  rw [← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit]
  have he : t+(r : ZMod p)⁻¹-c*(s : ZMod p)⁻¹ =
      (((1+t*(r : ZMod p))*(s : ZMod p))-c*(r : ZMod p))/((r : ZMod p)*(s : ZMod p)) := by
    field_simp [r.ne_zero, s.ne_zero]
    ring
  rw [he, div_eq_zero_iff, or_iff_left (mul_ne_zero r.ne_zero s.ne_zero), sub_eq_zero]
private def unitTransform (f : (ZMod p)ˣ → ℂ) (b : ZMod p) : ℂ :=
  ∑ r : (ZMod p)ˣ, f r * phase (b*(↑r⁻¹ : ZMod p))
private theorem unitTransform_correlation (f : (ZMod p)ˣ → ℂ) (c : (ZMod p)ˣ) :
    (∑ b : (ZMod p)ˣ, unitTransform f (b : ZMod p) *
      star (unitTransform f ((c : ZMod p)*(b : ZMod p)))) =
      (p : ℂ) * (∑ r : (ZMod p)ˣ, f r*star (f (c*r))) - (∑ r, f r)*star (∑ r, f r) := by
  have hterm (r s : (ZMod p)ˣ) :
      0+(↑r⁻¹ : ZMod p)-(c : ZMod p)*(↑s⁻¹ : ZMod p) = 0 ↔ s = c*r := by
    rw [shared_relation, zero_mul, add_zero, one_mul, ← Units.val_mul]
    exact ⟨Units.ext, congrArg Units.val⟩
  have he (r : (ZMod p)ˣ) : (∑ s : (ZMod p)ˣ, if s = c*r then f r*star (f s) else 0) =
      f r*star (f (c*r)) := by
    rw [Fintype.sum_eq_single (c*r) (fun s hs => if_neg hs), if_pos rfl]
  have hfull := fourier_pair f f (fun r => (↑r⁻¹ : ZMod p))
    (fun s => (c : ZMod p)*(↑s⁻¹ : ZMod p)) 0
  simp_rw [hterm, he, zero_mul, AddChar.map_zero_eq_one, mul_one] at hfull
  have hz : unitTransform f (0 : ZMod p) = ∑ r, f r := by
    simp only [unitTransform, zero_mul, phase, AddChar.map_zero_eq_one, mul_one]
  have h := sum_units_add_zero (fun b : ZMod p => unitTransform f b *
    star (unitTransform f ((c : ZMod p)*b)))
  apply (eq_sub_iff_add_eq).2
  rw [mul_zero, hz] at h
  refine h.trans ?_
  have hphase (s : (ZMod p)ˣ) (b : ZMod p) : (c : ZMod p)*b*(↑s⁻¹ : ZMod p) =
      ((c : ZMod p)*(↑s⁻¹ : ZMod p))*b := by ring
  have hleft (r : (ZMod p)ˣ) (b : ZMod p) : (↑r⁻¹ : ZMod p)*b = b*(↑r⁻¹ : ZMod p) :=
    mul_comm _ _
  simpa only [unitTransform, hphase, hleft] using hfull
private theorem rankTwo_untwisted (c : (ZMod p)ˣ) :
    (∑ b : (ZMod p)ˣ, rankTwo (b : ZMod p) * star (rankTwo ((c : ZMod p)*(b : ZMod p)))) =
      (p : ℂ)*((if c = 1 then (p : ℂ) else 0)-1)-1 := by
  have h := unitTransform_correlation (fun r : (ZMod p)ˣ => phase (r : ZMod p)) c
  have hsum : (∑ r : (ZMod p)ˣ, phase (r : ZMod p)) = -1 := by
    simpa only [one_mul, one_ne_zero, if_false, zero_sub] using sum_unit_phase (1 : ZMod p)
  have hphase (r : (ZMod p)ˣ) : phase (r : ZMod p) * star (phase (↑(c*r) : ZMod p)) =
      phase ((1-(c : ZMod p))*(r : ZMod p)) := by
    rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, Units.val_mul]
    congr 1
    ring
  have hc : (1-(c : ZMod p) = 0) ↔ c = 1 := by
    rw [sub_eq_zero]
    exact ⟨fun hh => Units.ext hh.symm, fun hh => by rw [hh, Units.val_one]⟩
  simp_rw [hphase, sum_unit_phase, hc] at h
  simpa only [unitTransform, rankTwo, AddChar.map_add_eq_mul, hsum,
    star_neg, star_one, neg_mul_neg, one_mul] using h
theorem rankThree_untwisted (c : (ZMod p)ˣ) :
    (∑ b : (ZMod p)ˣ, rankThree (b : ZMod p) * star (rankThree ((c : ZMod p)*(b : ZMod p)))) =
      (if c = 1 then (p : ℂ) else 0)-1-(p : ℂ)⁻¹-((p : ℂ)⁻¹)^2 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hstar : star ((p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
    exact (Complex.conj_inv _).trans (congrArg Inv.inv (Complex.conj_natCast p))
  calc
    _ = ((p : ℂ)⁻¹)^2 * ∑ b : (ZMod p)ˣ, unitTransform (fun r => rankTwo (r : ZMod p)) (b : ZMod p) *
        star (unitTransform (fun r => rankTwo (r : ZMod p)) ((c : ZMod p)*(b : ZMod p))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [rankThree, unitTransform, star_mul, hstar, pow_two]
      ring
    _ = _ := by
      rw [unitTransform_correlation]
      simp only [Units.val_mul]
      rw [rankTwo_untwisted, rankTwo_sum, star_one, one_mul]
      split_ifs <;> field_simp
theorem rankThree_norm_sq_sum_le :
    (∑ b : (ZMod p)ˣ, ‖rankThree (b : ZMod p)‖^2) ≤ (p : ℝ) := by
  have h := rankThree_untwisted (1 : (ZMod p)ˣ)
  simp only [Units.val_one, one_mul, if_true] at h
  have hconj (z : ℂ) : z*star z = (‖z‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj z
  have hh : (∑ b : (ZMod p)ˣ, ‖rankThree (b : ZMod p)‖^2) =
      (p : ℝ)-1-(p : ℝ)⁻¹-((p : ℝ)⁻¹)^2 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [hconj, Complex.ofReal_pow] using h
  rw [hh]
  linarith [inv_nonneg.mpr (Nat.cast_nonneg p : 0 ≤ (p : ℝ)), sq_nonneg ((p : ℝ)⁻¹)]
def sharedPrimeCorrelation (t : ZMod p) (c : (ZMod p)ˣ) : ℂ :=
  ∑ b : (ZMod p)ˣ, rankThree (b : ZMod p) * star (rankThree ((c : ZMod p)*(b : ZMod p))) *
    phase (t*(b : ZMod p))
private theorem additive_parseval_units (f : (ZMod p)ˣ → ℂ) :
    (∑ t : ZMod p, ‖∑ b : (ZMod p)ˣ, f b * phase (t*(b : ZMod p))‖^2) =
      (p : ℝ) * ∑ b : (ZMod p)ˣ, ‖f b‖^2 := by
  have h := fourier_pair f f (fun r : (ZMod p)ˣ => (r : ZMod p))
    (fun r : (ZMod p)ˣ => (r : ZMod p)) 0
  have he (r s : (ZMod p)ˣ) : (r : ZMod p) = (s : ZMod p) ↔ r = s :=
    ⟨Units.ext, congrArg Units.val⟩
  have hsingle (r : (ZMod p)ˣ) :
      (∑ s : (ZMod p)ˣ, if r = s then f r * star (f s) else 0) = f r * star (f r) := by
    rw [Fintype.sum_eq_single r (fun s hs => if_neg (Ne.symm hs)), if_pos rfl]
  have hconj (z : ℂ) : z*star z = (‖z‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj z
  simp_rw [zero_add, sub_eq_zero, he, hsingle, zero_mul, AddChar.map_zero_eq_one, mul_one,
    hconj] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  have hcomm (b : (ZMod p)ˣ) (t : ZMod p) : (b : ZMod p)*t = t*(b : ZMod p) :=
    mul_comm _ _
  simpa only [hcomm] using h
theorem sharedPrimeCorrelation_secondMoment :
    (∑ c : (ZMod p)ˣ, ∑ t : ZMod p, ‖sharedPrimeCorrelation t c‖^2) =
      (p : ℝ)*(∑ b : (ZMod p)ˣ, ‖rankThree (b : ZMod p)‖^2)^2 := by
  let w (b : (ZMod p)ˣ) := ‖rankThree (b : ZMod p)‖^2
  have hlocal (c : (ZMod p)ˣ) : (∑ t : ZMod p, ‖sharedPrimeCorrelation t c‖^2) =
      (p : ℝ)*∑ b : (ZMod p)ˣ, w b*w (c*b) := by
    simp only [sharedPrimeCorrelation, additive_parseval_units, norm_mul, norm_star, mul_pow,
      Units.val_mul, w]
  simp_rw [hlocal]
  rw [← mul_sum, sum_comm]
  have hperm (b : (ZMod p)ˣ) : (∑ c : (ZMod p)ˣ, w (c*b)) = ∑ c : (ZMod p)ˣ, w c :=
    Equiv.sum_comp (Equiv.mulRight b) w
  simp_rw [← mul_sum, hperm]
  rw [← sum_mul, ← pow_two]
theorem sharedPrimeCorrelation_secondMoment_le :
    (∑ c : (ZMod p)ˣ, ∑ t : ZMod p, ‖sharedPrimeCorrelation t c‖^2) ≤ (p : ℝ)^3 := by
  rw [sharedPrimeCorrelation_secondMoment, show (p : ℝ)^3 = (p : ℝ)*(p : ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) rankThree_norm_sq_sum_le 2) (by positivity)
end H1Transfer.TypeIII
end
end
/- H1BTypeIIICompletionRankCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
open H1Transfer.TypeIII
private def rankThreeArgument {k : ℕ} (a : ZMod k) (u v : (ZMod k)ˣ) : ZMod k :=
  (u : ZMod k) + (v : ZMod k) + a * (↑(u*v)⁻¹ : ZMod k)
def compositeRankThree {k : ℕ} [NeZero k] (a : ZMod k) : ℂ :=
  (k : ℂ)⁻¹ * ∑ u : (ZMod k)ˣ, ∑ v : (ZMod k)ˣ, ZMod.stdAddChar (rankThreeArgument a u v)
theorem compositeRankThree_prime {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    compositeRankThree a = rankThree a := by
  rw [rankThree_eq_double] <;> rfl
private theorem rankThreeArgument_scale {k : ℕ} (a : ZMod k) (d u v : (ZMod k)ˣ) :
    rankThreeArgument a u v * (d : ZMod k) =
      rankThreeArgument (a * (d : ZMod k)^3) (d*u) (d*v) := by
  have hduv : (d*u)*(d*v) = d^2*(u*v) := by
    rw [pow_two]
    ac_rfl
  have hd : d*(u*v)⁻¹ = d^3*((d*u)*(d*v))⁻¹ := by
    calc
      _ = (d^3*(d^2)⁻¹)*(u*v)⁻¹ := by congr 1 <;> group
      _ = _ := by simp only [hduv, mul_inv_rev] <;> ac_rfl
  have hd' := congrArg (fun b : (ZMod k)ˣ => (b : ZMod k)) hd
  simp only [rankThreeArgument, Units.val_mul, Units.val_pow_eq_pow_val] at hd' ⊢
  linear_combination a * hd'
variable {m n : ℕ}
private theorem rankThreeArgument_fst (h : m.Coprime n) (a : ZMod (m*n))
    (u v : (ZMod (m*n))ˣ) :
    (ZMod.chineseRemainder h (rankThreeArgument a u v)).1 =
      rankThreeArgument (ZMod.chineseRemainder h a).1
        (completedUnitsCRT h u).1 (completedUnitsCRT h v).1 := by
  have hinv :
      (ZMod.chineseRemainder h (↑(u*v)⁻¹ : ZMod (m*n))).1 =
        (↑((completedUnitsCRT h u).1 * (completedUnitsCRT h v).1)⁻¹ : ZMod m) := by
    rw [← completedUnitsCRT_fst, map_inv, map_mul]
    try rfl
  simp only [rankThreeArgument, map_add, map_mul, Prod.fst_add, Prod.fst_mul,
    completedUnitsCRT_fst, hinv]
private theorem rankThreeArgument_snd (h : m.Coprime n) (a : ZMod (m*n))
    (u v : (ZMod (m*n))ˣ) :
    (ZMod.chineseRemainder h (rankThreeArgument a u v)).2 =
      rankThreeArgument (ZMod.chineseRemainder h a).2
        (completedUnitsCRT h u).2 (completedUnitsCRT h v).2 := by
  have hinv :
      (ZMod.chineseRemainder h (↑(u*v)⁻¹ : ZMod (m*n))).2 =
        (↑((completedUnitsCRT h u).2 * (completedUnitsCRT h v).2)⁻¹ : ZMod n) := by
    rw [← completedUnitsCRT_snd, map_inv, map_mul]
    try rfl
  simp only [rankThreeArgument, map_add, map_mul, Prod.snd_add, Prod.snd_mul,
    completedUnitsCRT_snd, hinv]
private theorem doubleSum_separated {L R : Type*} [Fintype L] [Fintype R]
    (F : L → L → ℂ) (G : R → R → ℂ) :
    (∑ u : L × R, ∑ v : L × R, F u.1 v.1 * G u.2 v.2) =
      (∑ u : L, ∑ v : L, F u v) * (∑ u : R, ∑ v : R, G u v) := by
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u : L, ∑ u' : R, (∑ v : L, F u v) * (∑ v' : R, G u' v') := by
      simp_rw [sum_mul, mul_sum]
    _ = _ := by rw [sum_mul]; simp_rw [mul_sum]
theorem compositeRankThree_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a : ZMod (m*n)) :
    compositeRankThree a =
      compositeRankThree ((ZMod.chineseRemainder h a).1 * ((n : ZMod m)⁻¹)^3) *
      compositeRankThree ((ZMod.chineseRemainder h a).2 * ((m : ZMod n)⁻¹)^3) := by
  let d := (ZMod.unitOfCoprime n h.symm)⁻¹
  let e := (ZMod.unitOfCoprime m h)⁻¹
  let U := (completedUnitsCRT h).toEquiv.trans
    (Equiv.prodCongr (Equiv.mulLeft d) (Equiv.mulLeft e))
  let F (u v : (ZMod m)ˣ) := ZMod.stdAddChar
    (rankThreeArgument ((ZMod.chineseRemainder h a).1 * ((n : ZMod m)⁻¹)^3) u v)
  let G (u v : (ZMod n)ˣ) := ZMod.stdAddChar
    (rankThreeArgument ((ZMod.chineseRemainder h a).2 * ((m : ZMod n)⁻¹)^3) u v)
  let J (u v : (ZMod m)ˣ × (ZMod n)ˣ) := F u.1 v.1 * G u.2 v.2
  have hterm (u v : (ZMod (m*n))ˣ) :
      ZMod.stdAddChar (rankThreeArgument a u v) = J (U u) (U v) := by
    rw [stdAddChar_crt h, rankThreeArgument_fst, rankThreeArgument_snd]
    change ZMod.stdAddChar (rankThreeArgument _ _ _ * (d : ZMod m)) *
      ZMod.stdAddChar (rankThreeArgument _ _ _ * (e : ZMod n)) = _
    rw [rankThreeArgument_scale, rankThreeArgument_scale] <;> rfl
  have hsum :
      (∑ u : (ZMod (m*n))ˣ, ∑ v : (ZMod (m*n))ˣ, J (U u) (U v)) =
        (∑ u : (ZMod m)ˣ, ∑ v : (ZMod m)ˣ, F u v) *
        (∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ, G u v) := by
    calc
      _ = ∑ u : (ZMod (m*n))ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ, J (U u) v :=
        sum_congr rfl (fun u _ => Equiv.sum_comp U (J (U u)))
      _ = ∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ∑ v : (ZMod m)ˣ × (ZMod n)ˣ, J u v :=
        Equiv.sum_comp U (fun u => ∑ v, J u v)
      _ = _ := doubleSum_separated F G
  unfold compositeRankThree
  simp_rw [hterm]
  rw [hsum]
  change ((m*n : ℕ) : ℂ)⁻¹ * ((∑ u, ∑ v, F u v) * (∑ u, ∑ v, G u v)) =
    ((m : ℂ)⁻¹ * ∑ u, ∑ v, F u v) * ((n : ℂ)⁻¹ * ∑ u, ∑ v, G u v)
  simp only [Nat.cast_mul, mul_inv_rev]
  ring
def compositeCorrelation {k : ℕ} [NeZero k] (τ : ZMod k) (c : (ZMod k)ˣ) : ℂ :=
  ∑ z : (ZMod k)ˣ, compositeRankThree (z : ZMod k) *
    star (compositeRankThree (↑(c*z) : ZMod k)) *
    ZMod.stdAddChar (τ * (z : ZMod k))
def mixedScaledCorrelation {r : ℕ} [NeZero r]
    (A B u v : (ZMod r)ˣ) (ℓ : ZMod r) : ℂ :=
  compositeCorrelation (ℓ * (↑(A*u^2/v) : ZMod r)) (B*(u/v)^3)
theorem compositeCorrelation_prime {p : ℕ} [Fact p.Prime] (τ : ZMod p) (c : (ZMod p)ˣ) :
    compositeCorrelation τ c = sharedPrimeCorrelation τ c := by
  simp only [compositeCorrelation, sharedPrimeCorrelation, compositeRankThree_prime, Units.val_mul]
  try rfl
private theorem compositeCorrelation_rescale {k : ℕ} [NeZero k] (ν : ZMod k)
    (c d : (ZMod k)ˣ) :
    (∑ b : (ZMod k)ˣ, ZMod.stdAddChar (ν * (b : ZMod k)) *
      (compositeRankThree ((b : ZMod k)*(d : ZMod k)) *
        star (compositeRankThree ((↑(c*b) : ZMod k)*(d : ZMod k))))) =
      compositeCorrelation (ν * (↑d⁻¹ : ZMod k)) c := by
  let F (b : (ZMod k)ˣ) := ZMod.stdAddChar (ν * (b : ZMod k)) *
    (compositeRankThree ((b : ZMod k)*(d : ZMod k)) *
      star (compositeRankThree ((↑(c*b) : ZMod k)*(d : ZMod k))))
  calc
    _ = ∑ z : (ZMod k)ˣ, F (d⁻¹*z) := (Equiv.sum_comp (Equiv.mulLeft d⁻¹) F).symm
    _ = _ := by
      unfold compositeCorrelation
      apply sum_congr rfl
      intro z _
      have h₁ : (d⁻¹*z)*d = z := by rw [mul_right_comm, inv_mul_cancel, one_mul]
      have h₂ : (c*(d⁻¹*z))*d = c*z := by rw [mul_assoc, h₁]
      have h₁' : (↑(d⁻¹*z) : ZMod k)* (d : ZMod k) = (z : ZMod k) :=
        congrArg (fun u : (ZMod k)ˣ => (u : ZMod k)) h₁
      have h₂' : (↑(c*(d⁻¹*z)) : ZMod k)* (d : ZMod k) = (↑(c*z) : ZMod k) :=
        congrArg (fun u : (ZMod k)ˣ => (u : ZMod k)) h₂
      dsimp only [F]
      rw [h₁', h₂']
      simp only [Units.val_mul, mul_assoc] <;> ring
private theorem inverseCube_rescale {k : ℕ} (d : (ZMod k)ˣ) :
    (↑d⁻¹ : ZMod k)*(↑((d⁻¹)^3)⁻¹ : ZMod k) = (d : ZMod k)^2 := by
  rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
  congr 1
  group
theorem compositeCorrelation_crt [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (τ : ZMod (m*n)) (c : (ZMod (m*n))ˣ) :
    compositeCorrelation τ c =
      compositeCorrelation ((ZMod.chineseRemainder h τ).1 * (n : ZMod m)^2)
        (completedUnitsCRT h c).1 *
      compositeCorrelation ((ZMod.chineseRemainder h τ).2 * (m : ZMod n)^2)
        (completedUnitsCRT h c).2 := by
  let D := ZMod.unitOfCoprime n h.symm
  let E := ZMod.unitOfCoprime m h
  let F (b : (ZMod m)ˣ) := compositeRankThree ((b : ZMod m)*(↑((D⁻¹)^3) : ZMod m)) *
    star (compositeRankThree ((↑((completedUnitsCRT h c).1*b) : ZMod m) *
      (↑((D⁻¹)^3) : ZMod m)))
  let G (b : (ZMod n)ˣ) := compositeRankThree ((b : ZMod n)*(↑((E⁻¹)^3) : ZMod n)) *
    star (compositeRankThree ((↑((completedUnitsCRT h c).2*b) : ZMod n) *
      (↑((E⁻¹)^3) : ZMod n)))
  have hD : (↑((D⁻¹)^3) : ZMod m) = ((n : ZMod m)⁻¹)^3 := by
    simp only [D, Units.val_pow_eq_pow_val, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  have hE : (↑((E⁻¹)^3) : ZMod n) = ((m : ZMod n)⁻¹)^3 := by
    simp only [E, Units.val_pow_eq_pow_val, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  calc
    _ = ∑ b : (ZMod (m*n))ˣ, ZMod.stdAddChar (τ*(b : ZMod (m*n))) *
        F (completedUnitsCRT h b).1 * G (completedUnitsCRT h b).2 := by
      unfold compositeCorrelation
      apply sum_congr rfl
      intro b _
      rw [compositeRankThree_crt h, compositeRankThree_crt h]
      simp only [F, G, hD, hE, map_mul, completedUnitsCRT_fst, completedUnitsCRT_snd,
        Prod.fst_mul, Prod.snd_mul, Units.val_mul, star_mul]
      ring
    _ = _ := by
      rw [completedUnit_sum_crt]
      dsimp only [F, G]
      rw [compositeCorrelation_rescale, compositeCorrelation_rescale]
      change compositeCorrelation (((ZMod.chineseRemainder h τ).1 * (↑D⁻¹ : ZMod m)) *
          (↑((D⁻¹)^3)⁻¹ : ZMod m)) _ *
        compositeCorrelation (((ZMod.chineseRemainder h τ).2 * (↑E⁻¹ : ZMod n)) *
          (↑((E⁻¹)^3)⁻¹ : ZMod n)) _ = _
      rw [mul_assoc, inverseCube_rescale, mul_assoc, inverseCube_rescale] <;> rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionPoisson -/
section
noncomputable section
open Finset
open scoped FourierTransform
namespace H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCompletionWeight (t : ℝ) (ℓ : ℤ) : ℂ :=
  t • (𝓕 dyadicCutoffSchwartz) (t * ℓ)
def periodicCompletionKernel {T : ℕ} [NeZero T] (G : ZMod T → ℂ) (ℓ : ℤ) : ℂ :=
  ∑ b : ZMod T, ZMod.stdAddChar ((ℓ : ZMod T) * b) * G b
theorem dyadicCompletion_character {T : ℕ} [NeZero T] (b : ZMod T) (ℓ : ℤ) :
    fourier ℓ (((b.val : ℝ) / T : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((ℓ : ZMod T) * b) := by
  have hb : ((b.val : ℤ) : ZMod T) = b := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hprod : ((ℓ * (b.val : ℤ) : ℤ) : ZMod T) = (ℓ : ZMod T) * b := by
    rw [Int.cast_mul, hb]
  rw [fourier_coe_apply, ← hprod, ZMod.stdAddChar_coe]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast,
    Complex.ofReal_one, div_one]
  congr 1
  ring
private theorem frequencyCutoff_zero_mem (L : ℕ) : (0 : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ) := by
  exact mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg L), Int.natCast_nonneg L⟩
theorem dyadicCompletion_progression_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) [NeZero T] (H : ℝ), 0 < H →
      ∀ (b : ZMod T) (L : ℕ),
      ‖(∑ n ∈ (dyadicCutoffNatSupport H).filter (fun (n : ℕ) => (n : ZMod T) = b),
          (scaledDyadicCutoff H n : ℂ)) -
        ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), dyadicCompletionWeight (H/T) ℓ *
          ZMod.stdAddChar ((ℓ : ZMod T) * b)‖ ≤ C / (1 + (H/T)*L)^k := by
  classical
  obtain ⟨C, hC, htail⟩ := dyadicPoissonTail_uniform k
  refine ⟨C, hC, ?_⟩
  intro T _ H hH b L
  have hT : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  let t := H / (T : ℝ)
  let x := (b.val : ℝ) / T
  have ht : 0 < t := div_pos hH hTr
  let A : ℤ → ℂ := fun ℓ => dyadicCompletionWeight t ℓ * fourier ℓ (x : UnitAddCircle)
  let Z : ℤ → ℂ := fun ℓ => if ℓ = 0 then dyadicCompletionWeight t 0 else 0
  have hA (ℓ : ℤ) : A ℓ = Z ℓ + dyadicCutoffPoissonRemainder t x ℓ := by
    by_cases h : ℓ = 0
    · subst ℓ
      simp [A, Z, dyadicCutoffPoissonRemainder, fourier_zero]
    · simp only [A, Z, if_neg h, dyadicCutoffPoissonRemainder, zero_add, dyadicCompletionWeight]
  have hz_summable : Summable Z := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) ?_
    intro ℓ hℓ
    have h : ℓ ≠ 0 := by simpa only [mem_singleton] using hℓ
    exact if_neg h
  have hz_tsum : (∑' ℓ, Z ℓ) = dyadicCompletionWeight t 0 := by
    rw [tsum_eq_sum (s := ({0} : Finset ℤ))]
    · simp [Z]
    · intro ℓ hℓ
      have h : ℓ ≠ 0 := by simpa only [mem_singleton] using hℓ
      exact if_neg h
  have hz_sum : (∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), Z ℓ) = dyadicCompletionWeight t 0 := by
    simp [Z, frequencyCutoff_zero_mem L]
  obtain ⟨C₀, _, hrem⟩ := dyadicCutoffPoissonRemainder_uniform
  have hs := (hrem t ht x).1.of_norm
  have hA_tsum : (∑' ℓ, A ℓ) =
      dyadicCompletionWeight t 0 + ∑' ℓ, dyadicCutoffPoissonRemainder t x ℓ := by
    simp_rw [hA]
    rw [hz_summable.tsum_add hs, hz_tsum]
  have hA_sum : (∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ),
        dyadicCompletionWeight t ℓ * ZMod.stdAddChar ((ℓ : ZMod T)*b)) =
      dyadicCompletionWeight t 0 +
        ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), dyadicCutoffPoissonRemainder t x ℓ := by
    simp_rw [← dyadicCompletion_character]
    change (∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), A ℓ) = _
    simp_rw [hA]
    rw [sum_add_distrib, hz_sum]
  have hmod (n : ℕ) : Int.ModEq (T : ℤ) (n : ℤ) (b.val : ℤ) ↔ (n : ZMod T) = b := by
    simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h_spatial : (∑ n ∈ (dyadicCutoffNatSupport H).filter (fun (n : ℕ) => (n : ZMod T) = b),
        (scaledDyadicCutoff H n : ℂ)) = ∑' ℓ, A ℓ := by
    rw [sum_filter]
    simp_rw [← hmod]
    rw [scaledDyadicCutoff_progression_eq_tsum hH hT]
    simpa only [A, dyadicCompletionWeight, Int.cast_natCast, t, x] using
      (scaledDyadicCutoff_poisson_rescaled hH hTr (b.val : ℝ))
  change ‖_ - (∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), dyadicCompletionWeight t ℓ *
      ZMod.stdAddChar ((ℓ : ZMod T)*b))‖ ≤ C / (1+t*L)^k
  rw [h_spatial, hA_tsum, hA_sum, dyadicPoissonRemainder_eq_truncation ht x L,
    ← add_assoc, add_sub_cancel_left]
  exact (htail t ht x L).2
theorem periodicDyadicCompletion_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) [NeZero T] (H : ℝ), 0 < H →
      ∀ (L : ℕ) (G : ZMod T → ℂ),
      ‖(∑ n ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H n : ℂ) * G n) -
        ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ),
          dyadicCompletionWeight (H/T) ℓ * periodicCompletionKernel G ℓ‖ ≤
        (C / (1 + (H/T)*L)^k) * ∑ b : ZMod T, ‖G b‖ := by
  classical
  obtain ⟨C, hC, hC_bound⟩ := dyadicCompletion_progression_error k
  refine ⟨C, hC, ?_⟩
  intro T _ H hH L G
  let S := dyadicCutoffNatSupport H
  let F := Icc (-(L : ℤ)) (L : ℤ)
  let A (b : ZMod T) :=
    ∑ n ∈ S.filter (fun (n : ℕ) => (n : ZMod T) = b), (scaledDyadicCutoff H n : ℂ)
  let B (b : ZMod T) :=
    ∑ ℓ ∈ F, dyadicCompletionWeight (H/T) ℓ * ZMod.stdAddChar ((ℓ : ZMod T)*b)
  have hmap : ∀ n ∈ S, (n : ZMod T) ∈ (univ : Finset (ZMod T)) := fun _ _ => mem_univ _
  have h_spatial :
      (∑ n ∈ S, (scaledDyadicCutoff H n : ℂ) * G n) = ∑ b : ZMod T, A b * G b := by
    rw [← sum_fiberwise_of_maps_to hmap (fun n => (scaledDyadicCutoff H n : ℂ)*G n)]
    apply sum_congr rfl
    intro b _
    simp only [A, sum_mul]
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  have h_dual :
      (∑ ℓ ∈ F, dyadicCompletionWeight (H/T) ℓ * periodicCompletionKernel G ℓ) =
        ∑ b : ZMod T, B b * G b := by
    simp only [periodicCompletionKernel, B, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  change ‖(∑ n ∈ S, (scaledDyadicCutoff H n : ℂ) * G n) -
    (∑ ℓ ∈ F, dyadicCompletionWeight (H/T) ℓ * periodicCompletionKernel G ℓ)‖ ≤ _
  rw [h_spatial, h_dual, ← sum_sub_distrib]
  simp only [← sub_mul]
  calc
    _ ≤ ∑ b : ZMod T, ‖(A b - B b) * G b‖ := norm_sum_le _ _
    _ ≤ ∑ b : ZMod T, (C / (1+(H/T)*L)^k) * ‖G b‖ := by
      simp only [norm_mul]
      exact sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right
        (hC_bound T H hH b L) (norm_nonneg _))
    _ = _ := (mul_sum _ _ _).symm
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionMixedCRT -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
open H1Transfer.TypeIII
variable {m n r p q : ℕ}
def completionCRTFst (h : m.Coprime n) : ZMod (m*n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom
def completionCRTSnd (h : m.Coprime n) : ZMod (m*n) →+* ZMod n :=
  (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom
theorem completionCRTFst_apply (h : m.Coprime n) (x : ZMod (m*n)) :
    completionCRTFst h x = (ZMod.chineseRemainder h x).1 := rfl
theorem completionCRTSnd_apply (h : m.Coprime n) (x : ZMod (m*n)) :
    completionCRTSnd h x = (ZMod.chineseRemainder h x).2 := rfl
def completionRankFst (h : m.Coprime n) (a : (ZMod (m*n))ˣ) : (ZMod m)ˣ :=
  (completedUnitsCRT h a).1 * ((ZMod.unitOfCoprime n h.symm)⁻¹)^3
def completionRankSnd (h : m.Coprime n) (a : (ZMod (m*n))ˣ) : (ZMod n)ˣ :=
  (completedUnitsCRT h a).2 * ((ZMod.unitOfCoprime m h)⁻¹)^3
theorem compositeRankThree_crt_mul [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a : (ZMod (m*n))ˣ) (b : ZMod (m*n)) :
    compositeRankThree ((a : ZMod (m*n))*b) =
      compositeRankThree ((completionRankFst h a : ZMod m) * completionCRTFst h b) *
      compositeRankThree ((completionRankSnd h a : ZMod n) * completionCRTSnd h b) := by
  rw [compositeRankThree_crt h]
  simp only [map_mul, Prod.fst_mul, Prod.snd_mul, completionRankFst, completionRankSnd,
    completionCRTFst_apply, completionCRTSnd_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    completedUnitsCRT_fst, completedUnitsCRT_snd, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  congr 2 <;> ring
def mixedCompletionCastLeft (r p q : ℕ) : ZMod (r*(p*q)) →+* ZMod (r*p) :=
  ZMod.castHom ⟨q, by ring⟩ (ZMod (r*p))
def mixedCompletionCastRight (r p q : ℕ) : ZMod (r*(p*q)) →+* ZMod (r*q) :=
  ZMod.castHom ⟨p, by ring⟩ (ZMod (r*q))
theorem compositeCorrelation_of_unitFactors {s : ℕ} [NeZero s]
    (ν : ZMod s) (A B : (ZMod s)ˣ) :
    (∑ b : (ZMod s)ˣ, ZMod.stdAddChar (ν*(b : ZMod s)) *
      (compositeRankThree ((A : ZMod s)*(b : ZMod s)) *
        star (compositeRankThree ((B : ZMod s)*(b : ZMod s))))) =
      compositeCorrelation (ν*(↑A⁻¹ : ZMod s)) (B*A⁻¹) := by
  let F (b : (ZMod s)ˣ) := ZMod.stdAddChar (ν*(b : ZMod s)) *
    (compositeRankThree ((A : ZMod s)*(b : ZMod s)) *
      star (compositeRankThree ((B : ZMod s)*(b : ZMod s))))
  calc
    _ = ∑ z : (ZMod s)ˣ, F (A⁻¹*z) := (Equiv.sum_comp (Equiv.mulLeft A⁻¹) F).symm
    _ = _ := by
      unfold compositeCorrelation
      apply sum_congr rfl
      intro z _
      have h₁ : A*(A⁻¹*z) = z := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
      have h₁' : (A : ZMod s)*(↑(A⁻¹*z) : ZMod s) = (z : ZMod s) :=
        congrArg (fun b : (ZMod s)ˣ => (b : ZMod s)) h₁
      dsimp only [F]
      rw [h₁']
      simp only [Units.val_mul, mul_assoc] <;> ring
def mixedPrimeCompletedFactor [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (ℓ : ZMod (r*(p*q))) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) : ℂ :=
  ∑ b : (ZMod (r*(p*q)))ˣ, ZMod.stdAddChar (ℓ*(b : ZMod (r*(p*q)))) *
    compositeRankThree ((A : ZMod (r*p))*mixedCompletionCastLeft r p q b) *
    star (compositeRankThree ((B : ZMod (r*q))*mixedCompletionCastRight r p q b))
theorem mixedCompositeCompletedFactor_eq [NeZero r] [NeZero p] [NeZero q]
    [NeZero (p*q)] [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (hrp : r.Coprime p) (hrq : r.Coprime q) (hpq : p.Coprime q)
    (ℓ : ZMod (r*(p*q))) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) :
    let hR := hrp.mul_right hrq
    let νR := completionCRTFst hR ℓ * ((p*q : ℕ) : ZMod r)⁻¹
    let νPQ := completionCRTSnd hR ℓ * (r : ZMod (p*q))⁻¹
    mixedPrimeCompletedFactor ℓ A B =
      compositeCorrelation (νR*(↑(completionRankFst hrp A)⁻¹ : ZMod r))
        (completionRankFst hrq B * (completionRankFst hrp A)⁻¹) *
      ((∑ b : (ZMod p)ˣ,
          ZMod.stdAddChar (completionCRTFst hpq νPQ * (q : ZMod p)⁻¹ * (b : ZMod p)) *
            compositeRankThree ((completionRankSnd hrp A : ZMod p)*(b : ZMod p))) *
        (∑ b : (ZMod q)ˣ,
          ZMod.stdAddChar (completionCRTSnd hpq νPQ * (p : ZMod q)⁻¹ * (b : ZMod q)) *
            star (compositeRankThree ((completionRankSnd hrq B : ZMod q)*(b : ZMod q))))) := by
  let hR := hrp.mul_right hrq
  let νPQ := completionCRTSnd hR ℓ * (r : ZMod (p*q))⁻¹
  let F (b : (ZMod r)ˣ) := compositeRankThree ((completionRankFst hrp A : ZMod r) * (b : ZMod r)) *
    star (compositeRankThree ((completionRankFst hrq B : ZMod r) * (b : ZMod r)))
  let G₁ (b : (ZMod p)ˣ) := compositeRankThree ((completionRankSnd hrp A : ZMod p) * (b : ZMod p))
  let G₂ (b : (ZMod q)ˣ) := star (compositeRankThree ((completionRankSnd hrq B : ZMod q) * (b : ZMod q)))
  let G (b : (ZMod (p*q))ˣ) := G₁ (completedUnitsCRT hpq b).1 * G₂ (completedUnitsCRT hpq b).2
  have h₁ : (completionCRTFst hrp).comp (mixedCompletionCastLeft r p q) =
      completionCRTFst hR := RingHom.ext_zmod _ _
  have h₂ : (completionCRTSnd hrp).comp (mixedCompletionCastLeft r p q) =
      (completionCRTFst hpq).comp (completionCRTSnd hR) := RingHom.ext_zmod _ _
  have h₃ : (completionCRTFst hrq).comp (mixedCompletionCastRight r p q) =
      completionCRTFst hR := RingHom.ext_zmod _ _
  have h₄ : (completionCRTSnd hrq).comp (mixedCompletionCastRight r p q) =
      (completionCRTSnd hpq).comp (completionCRTSnd hR) := RingHom.ext_zmod _ _
  have hread₁ (b : ZMod (r*(p*q))) :
      completionCRTFst hrp (mixedCompletionCastLeft r p q b) = completionCRTFst hR b :=
    DFunLike.congr_fun h₁ b
  have hread₂ (b : ZMod (r*(p*q))) :
      completionCRTSnd hrp (mixedCompletionCastLeft r p q b) =
        completionCRTFst hpq (completionCRTSnd hR b) := DFunLike.congr_fun h₂ b
  have hread₃ (b : ZMod (r*(p*q))) :
      completionCRTFst hrq (mixedCompletionCastRight r p q b) = completionCRTFst hR b :=
    DFunLike.congr_fun h₃ b
  have hread₄ (b : ZMod (r*(p*q))) :
      completionCRTSnd hrq (mixedCompletionCastRight r p q b) =
        completionCRTSnd hpq (completionCRTSnd hR b) := DFunLike.congr_fun h₄ b
  have hsplit :
      mixedPrimeCompletedFactor ℓ A B =
        ∑ b : (ZMod (r*(p*q)))ˣ, ZMod.stdAddChar (ℓ*(b : ZMod (r*(p*q)))) *
          F (completedUnitsCRT hR b).1 * G (completedUnitsCRT hR b).2 := by
    unfold mixedPrimeCompletedFactor
    apply sum_congr rfl
    intro b _
    rw [compositeRankThree_crt_mul hrp, compositeRankThree_crt_mul hrq,
      hread₁, hread₂, hread₃, hread₄]
    simp only [F, G, G₁, G₂, completionCRTFst_apply, completionCRTSnd_apply,
      completedUnitsCRT_fst, completedUnitsCRT_snd, star_mul]
    ring
  change mixedPrimeCompletedFactor ℓ A B = _
  rw [hsplit, completedUnit_sum_crt hR]
  have hsplitPQ :
      (∑ b : (ZMod (p*q))ˣ, ZMod.stdAddChar (νPQ*(b : ZMod (p*q))) * G b) =
      (∑ b : (ZMod p)ˣ, ZMod.stdAddChar (completionCRTFst hpq νPQ *
        (q : ZMod p)⁻¹ * (b : ZMod p))*G₁ b) *
      (∑ b : (ZMod q)ˣ, ZMod.stdAddChar (completionCRTSnd hpq νPQ *
        (p : ZMod q)⁻¹ * (b : ZMod q))*G₂ b) := by
    simpa only [G, mul_assoc, completionCRTFst_apply, completionCRTSnd_apply] using
      completedUnit_sum_crt hpq νPQ G₁ G₂
  change (∑ b : (ZMod r)ˣ, ZMod.stdAddChar
      (completionCRTFst hR ℓ * ((p*q : ℕ) : ZMod r)⁻¹ * (b : ZMod r)) * F b) *
    (∑ b : (ZMod (p*q))ˣ, ZMod.stdAddChar (νPQ*(b : ZMod (p*q))) * G b) = _
  rw [hsplitPQ]
  dsimp only [F]
  rw [compositeCorrelation_of_unitFactors] <;> rfl
theorem mixedPrimeCompletedFactor_eq [NeZero r] [Fact p.Prime] [Fact q.Prime]
    [NeZero (p*q)] [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (hrp : r.Coprime p) (hrq : r.Coprime q) (hpq : p.Coprime q)
    (ℓ : ZMod (r*(p*q))) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) :
    let hR := hrp.mul_right hrq
    let νR := completionCRTFst hR ℓ * ((p*q : ℕ) : ZMod r)⁻¹
    let νPQ := completionCRTSnd hR ℓ * (r : ZMod (p*q))⁻¹
    mixedPrimeCompletedFactor ℓ A B =
      compositeCorrelation (νR*(↑(completionRankFst hrp A)⁻¹ : ZMod r))
        (completionRankFst hrq B * (completionRankFst hrp A)⁻¹) *
      ((∑ b : (ZMod p)ˣ,
          ZMod.stdAddChar (completionCRTFst hpq νPQ * (q : ZMod p)⁻¹ * (b : ZMod p)) *
            rankThree ((completionRankSnd hrp A : ZMod p)*(b : ZMod p))) *
        (∑ b : (ZMod q)ˣ,
          ZMod.stdAddChar (completionCRTSnd hpq νPQ * (p : ZMod q)⁻¹ * (b : ZMod q)) *
            star (rankThree ((completionRankSnd hrq B : ZMod q)*(b : ZMod q))))) := by
  simpa only [compositeRankThree_prime] using mixedCompositeCompletedFactor_eq hrp hrq hpq ℓ A B
def unitPeriodicWeight {T : ℕ} (G : (ZMod T)ˣ → ℂ) (b : ZMod T) : ℂ := by
  classical
  exact if h : IsUnit b then G h.unit else 0
theorem periodicCompletionKernel_units {T : ℕ} [NeZero T]
    (G : (ZMod T)ˣ → ℂ) (ℓ : ℤ) :
    periodicCompletionKernel (unitPeriodicWeight G) ℓ =
      ∑ b : (ZMod T)ˣ, ZMod.stdAddChar ((ℓ : ZMod T)*(b : ZMod T))*G b := by
  classical
  let S := (univ : Finset (ZMod T)).filter IsUnit
  let W (x : ZMod T) := ZMod.stdAddChar ((ℓ : ZMod T)*x)*unitPeriodicWeight G x
  calc
    _ = ∑ b ∈ S, W b := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b _ hb
      have hn : ¬IsUnit b := fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp only [W, unitPeriodicWeight, dif_neg hn, mul_zero]
    _ = _ := by
      symm
      apply sum_bij (fun b (_ : b ∈ (univ : Finset (ZMod T)ˣ)) => (b : ZMod T))
      · intro b _
        exact mem_filter.mpr ⟨mem_univ _, b.isUnit⟩
      · intro b₁ _ b₂ _ h
        exact Units.ext h
      · intro b hb
        have h := (mem_filter.mp hb).2
        exact ⟨h.unit, mem_univ _, h.unit_spec⟩
      · intro b _
        simp only [W, unitPeriodicWeight, dif_pos b.isUnit, IsUnit.unit_of_val_units]
theorem periodicCompletionKernel_mixed [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) (ℓ : ℤ) :
    periodicCompletionKernel
      (unitPeriodicWeight (fun b : (ZMod (r*(p*q)))ˣ =>
        compositeRankThree
          ((A : ZMod (r*p))*mixedCompletionCastLeft r p q (b : ZMod (r*(p*q)))) *
          star (compositeRankThree
            ((B : ZMod (r*q))*mixedCompletionCastRight r p q (b : ZMod (r*(p*q))))))) ℓ =
      mixedPrimeCompletedFactor (ℓ : ZMod (r*(p*q))) A B := by
  rw [periodicCompletionKernel_units]
  simp only [mixedPrimeCompletedFactor, mul_assoc]
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionMixedBound -/
section
noncomputable section
open Finset ZMod
open H1Transfer.TypeIII
open BombieriVinogradov.LargeSieve
namespace H1Tail.TypeIII
theorem conjugateRankThree_single_transform_le
    {p : ℕ} [Fact p.Prime] (t : ZMod p) (a : (ZMod p)ˣ) :
    ‖∑ u : (ZMod p)ˣ, ZMod.stdAddChar (t*(u : ZMod p)) *
        star (rankThree ((a : ZMod p)*(u : ZMod p)))‖ ≤
      2*Real.sqrt p+(p : ℝ)⁻¹ := by
  have h : ‖∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((-t)*(u : ZMod p)) *
      rankThree ((a : ZMod p)*(u : ZMod p))‖ ≤ 2*Real.sqrt p+(p : ℝ)⁻¹ :=
    rankThree_single_transform_le (-t) a
  have hc : star (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((-t)*(u : ZMod p)) *
      rankThree ((a : ZMod p)*(u : ZMod p))) =
      ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (t*(u : ZMod p)) *
        star (rankThree ((a : ZMod p)*(u : ZMod p))) := by
    simp only [star_sum, star_mul, star_stdAddChar_apply, neg_mul, neg_neg]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [← hc, norm_star]
  exact h
theorem mixedPrimeCompletedFactor_norm_le
    {r p q : ℕ} [NeZero r] [Fact p.Prime] [Fact q.Prime]
    [NeZero (p*q)] [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (hrp : r.Coprime p) (hrq : r.Coprime q) (hpq : p.Coprime q)
    (ℓ : ZMod (r*(p*q))) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) :
    let ν := completionCRTFst (hrp.mul_right hrq) ℓ * ((p*q : ℕ) : ZMod r)⁻¹
    ‖mixedPrimeCompletedFactor ℓ A B‖ ≤
      ‖compositeCorrelation (ν*(↑(completionRankFst hrp A)⁻¹ : ZMod r))
        (completionRankFst hrq B * (completionRankFst hrp A)⁻¹)‖ *
        ((2*Real.sqrt p+(p : ℝ)⁻¹)*(2*Real.sqrt q+(q : ℝ)⁻¹)) := by
  try dsimp only
  rw [mixedPrimeCompletedFactor_eq hrp hrq hpq]
  try dsimp only
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul (rankThree_single_transform_le _ _) (conjugateRankThree_single_transform_le _ _)
    (norm_nonneg _) (by positivity)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIMixedParameterScale -/
section
noncomputable section
namespace H1Tail.TypeIII
variable {m n : ℕ}
theorem completionCRTFst_intCast (h : m.Coprime n) (z : ℤ) :
    completionCRTFst h (z : ZMod (m*n)) = (z : ZMod m) :=
  map_intCast (completionCRTFst h) z
def CompletionIntegerUnit.reduce (h : m.Coprime n) {z : ℤ}
    (u : CompletionIntegerUnit (m*n) z) : CompletionIntegerUnit m z :=
  ⟨(completedUnitsCRT h u.1).1, by
    rw [completedUnitsCRT_fst, ← completionCRTFst_apply, u.2, completionCRTFst_intCast]⟩
private theorem completedUnitsCRT_fst_intUnit (h : m.Coprime n)
    {z : ℤ} (u : CompletionIntegerUnit (m*n) z) (u₀ : CompletionIntegerUnit m z) :
    (completedUnitsCRT h u.1).1 = u₀.1 :=
  Units.ext ((CompletionIntegerUnit.reduce h u).2.trans u₀.2.symm)
private theorem completedUnitsCRT_fst_div (h : m.Coprime n)
    (u v : (ZMod (m*n))ˣ) :
    (completedUnitsCRT h (u/v)).1 = (completedUnitsCRT h u).1 / (completedUnitsCRT h v).1 := by
  rw [map_div] <;> rfl
private theorem completionRankFst_from_projection (h : m.Coprime n)
    (u : (ZMod (m*n))ˣ) (v : (ZMod m)ˣ) (hv : (completedUnitsCRT h u).1 = v) :
    completionRankFst h u = v / (ZMod.unitOfCoprime n h.symm)^3 := by
  simp only [completionRankFst, hv, div_eq_mul_inv, inv_pow]
theorem mixedScaledCorrelation_apply {r : ℕ} [NeZero r]
    (A B u v : (ZMod r)ˣ) (ℓ : ZMod r) :
    mixedScaledCorrelation A B u v ℓ =
      compositeCorrelation (ℓ * ((A : ZMod r) * (u : ZMod r)^2 * (v : ZMod r)⁻¹))
        (B*(u/v)^3) := by
  simp only [mixedScaledCorrelation, div_eq_mul_inv, Units.val_mul,
    Units.val_pow_eq_pow_val, ← ZMod.inv_coe_unit]
theorem mixedScaledCorrelation_neg_freq {r : ℕ} [NeZero r]
    (A B u v : (ZMod r)ˣ) (ℓ : ZMod r) :
    mixedScaledCorrelation A B u v (-ℓ) = mixedScaledCorrelation (-A) B u v ℓ := by
  simp only [mixedScaledCorrelation_apply, Units.val_neg, neg_mul, mul_neg]
theorem mixedScaledCorrelation_neg_natCast {r : ℕ} [NeZero r]
    (A B u v : (ZMod r)ˣ) (j : ℕ) :
    mixedScaledCorrelation A B u v ((-(j : ℤ)) : ZMod r) =
      mixedScaledCorrelation (-A) B u v (j : ZMod r) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using
    mixedScaledCorrelation_neg_freq A B u v (j : ZMod r)
theorem mixedPrimeCofactorCorrelation_eq_scaled_of_projections {r p q : ℕ} [NeZero r]
    (hrp : r.Coprime p) (hrq : r.Coprime q)
    (F₀ M₁₀ M₂₀ : (ZMod r)ˣ) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ)
    (hA : (completedUnitsCRT hrp A).1 = F₀/M₁₀)
    (hB : (completedUnitsCRT hrq B).1 = F₀/M₂₀) (ℓ : ℤ) :
    let ν := completionCRTFst (hrp.mul_right hrq) (ℓ : ZMod (r*(p*q))) *
      ((p*q : ℕ) : ZMod r)⁻¹
    compositeCorrelation (ν*(↑(completionRankFst hrp A)⁻¹ : ZMod r))
      (completionRankFst hrq B * (completionRankFst hrp A)⁻¹) =
    mixedScaledCorrelation (M₁₀/F₀) (M₁₀/M₂₀)
      (ZMod.unitOfCoprime p hrp.symm) (ZMod.unitOfCoprime q hrq.symm) (ℓ : ZMod r) := by
  dsimp only
  rw [completionRankFst_from_projection hrp A _ hA,
    completionRankFst_from_projection hrq B _ hB, completionCRTFst_intCast]
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime p hrp.symm
  let v : (ZMod r)ˣ := ZMod.unitOfCoprime q hrq.symm
  let X := F₀ / M₁₀ / u^3
  let Y := F₀ / M₂₀ / v^3
  let a := M₁₀ / F₀
  let c := M₁₀ / M₂₀
  have hc : Y*X⁻¹ = c*(u/v)^3 := by
    dsimp only [X, Y, c]
    calc
      _ = (F₀*F₀⁻¹)*((M₁₀*M₂₀⁻¹)*(u^3*(v^3)⁻¹)) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ac_rfl
      _ = _ := by
        simp only [mul_inv_cancel, one_mul, div_eq_mul_inv, mul_pow, inv_pow]
  have hu : ((p*q : ℕ) : ZMod r) = (↑(u*v) : ZMod r) := by
    simp only [u, v, Nat.cast_mul, Units.val_mul, ZMod.coe_unitOfCoprime]
  have ht : (u*v)⁻¹*X⁻¹ = a*u^2/v := by
    dsimp only [X, a]
    have hu₂ : u^3*u⁻¹ = u^2 := by
      rw [show u^3 = u^2*u from pow_succ u 2, mul_assoc, mul_inv_cancel, mul_one]
    calc
      _ = (M₁₀*F₀⁻¹)*(u^3*u⁻¹)*v⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ac_rfl
      _ = _ := by simp only [hu₂, div_eq_mul_inv]
  have hτ : ((ℓ : ZMod r)*((p*q : ℕ) : ZMod r)⁻¹)*(↑X⁻¹ : ZMod r) =
      (ℓ : ZMod r)*(↑(a*u^2/v) : ZMod r) := by
    rw [hu, ZMod.inv_coe_unit, mul_assoc, ← Units.val_mul, ht]
  change compositeCorrelation (((ℓ : ZMod r)*((p*q : ℕ) : ZMod r)⁻¹) *
      (↑X⁻¹ : ZMod r)) (Y*X⁻¹) = mixedScaledCorrelation a c u v (ℓ : ZMod r)
  rw [hτ, hc] <;> rfl
theorem mixedPrimeCompletedFactor_norm_le_scaled_of_projections
    {r p q : ℕ} [NeZero r] [Fact p.Prime] [Fact q.Prime]
    [NeZero (p*q)] [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (hrp : r.Coprime p) (hrq : r.Coprime q) (hpq : p.Coprime q)
    (F₀ M₁₀ M₂₀ : (ZMod r)ˣ) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ)
    (hA : (completedUnitsCRT hrp A).1 = F₀/M₁₀)
    (hB : (completedUnitsCRT hrq B).1 = F₀/M₂₀) (ℓ : ℤ) :
    ‖mixedPrimeCompletedFactor (ℓ : ZMod (r*(p*q))) A B‖ ≤
      ‖mixedScaledCorrelation (M₁₀/F₀) (M₁₀/M₂₀)
        (ZMod.unitOfCoprime p hrp.symm) (ZMod.unitOfCoprime q hrq.symm) (ℓ : ZMod r)‖ *
        ((2*Real.sqrt p+(p : ℝ)⁻¹)*(2*Real.sqrt q+(q : ℝ)⁻¹)) := by
  have hb := mixedPrimeCompletedFactor_norm_le hrp hrq hpq (ℓ : ZMod (r*(p*q))) A B
  have hc := mixedPrimeCofactorCorrelation_eq_scaled_of_projections
    hrp hrq F₀ M₁₀ M₂₀ A B hA hB ℓ
  dsimp only at hb hc
  rwa [hc] at hb
theorem mixedPrimeCompletedFactor_norm_le_scaled_of_integer_quotient
    {r p q : ℕ} [NeZero r] [Fact p.Prime] [Fact q.Prime]
    [NeZero (p*q)] [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (hrp : r.Coprime p) (hrq : r.Coprime q) (hpq : p.Coprime q)
    {N D m₁ m₂ : ℤ}
    (N₀ : CompletionIntegerUnit r N) (D₀ : CompletionIntegerUnit r D)
    (M₁₀ : CompletionIntegerUnit r m₁) (M₂₀ : CompletionIntegerUnit r m₂)
    (N₁ : CompletionIntegerUnit (r*p) N) (D₁ : CompletionIntegerUnit (r*p) D)
    (N₂ : CompletionIntegerUnit (r*q) N) (D₂ : CompletionIntegerUnit (r*q) D)
    (M₁ : CompletionIntegerUnit (r*p) m₁) (M₂ : CompletionIntegerUnit (r*q) m₂)
    (ℓ : ℤ) :
    ‖mixedPrimeCompletedFactor (ℓ : ZMod (r*(p*q)))
        (N₁.1/D₁.1/M₁.1) (N₂.1/D₂.1/M₂.1)‖ ≤
      ‖mixedScaledCorrelation (M₁₀.1/(N₀.1/D₀.1)) (M₁₀.1/M₂₀.1)
        (ZMod.unitOfCoprime p hrp.symm) (ZMod.unitOfCoprime q hrq.symm) (ℓ : ZMod r)‖ *
        ((2*Real.sqrt p+(p : ℝ)⁻¹)*(2*Real.sqrt q+(q : ℝ)⁻¹)) := by
  refine mixedPrimeCompletedFactor_norm_le_scaled_of_projections hrp hrq hpq
    (N₀.1/D₀.1) M₁₀.1 M₂₀.1 (N₁.1/D₁.1/M₁.1) (N₂.1/D₂.1/M₂.1) ?_ ?_ ℓ
  · simp only [completedUnitsCRT_fst_div, completedUnitsCRT_fst_intUnit hrp N₁ N₀,
      completedUnitsCRT_fst_intUnit hrp D₁ D₀, completedUnitsCRT_fst_intUnit hrp M₁ M₁₀]
  · simp only [completedUnitsCRT_fst_div, completedUnitsCRT_fst_intUnit hrq N₂ N₀,
      completedUnitsCRT_fst_intUnit hrq D₂ D₀, completedUnitsCRT_fst_intUnit hrq M₂ M₂₀]
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionWeightScale -/
section
noncomputable section
open Finset
open scoped FourierTransform
namespace H1Tail.TypeIII
def completionSignedFrequency (negative : Bool) (u : ℕ) : ℤ :=
  if negative then -(u : ℤ) else (u : ℤ)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem dyadicCompletionWeight_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 ≤ t → ∀ (ℓ : ℤ),
      ‖dyadicCompletionWeight t ℓ‖ ≤ C*t/(1+t*|(ℓ : ℝ)|)^k := by
  obtain ⟨C, hC, hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) k
  refine ⟨C, hC, ?_⟩
  intro t ht ℓ
  have hb := hdecay (t*(ℓ : ℝ))
  rw [abs_mul, abs_of_nonneg ht] at hb
  rw [dyadicCompletionWeight, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    _ ≤ t * (C / (1+t*|(ℓ : ℝ)|)^k) := mul_le_mul_of_nonneg_left hb ht
    _ = _ := by ring
private theorem markedPrimeWeil_le {P : ℝ} (hP : 1 ≤ P) :
    2*Real.sqrt P + P⁻¹ ≤ 3*Real.sqrt P := by
  have hs : 1 ≤ Real.sqrt P := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hP
  have hi : P⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hP
  linarith
theorem dyadicCompletionWeight_markedPrimes_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r P Q H X : ℝ), 0 < r → 1 ≤ P → 1 ≤ Q → 0 < H → 0 < X →
        X/2 ≤ P → X/2 ≤ Q → ∀ (ℓ : ℤ),
        ‖dyadicCompletionWeight (H/(r*P*Q)) ℓ‖ *
          ((2*Real.sqrt P+P⁻¹)*(2*Real.sqrt Q+Q⁻¹)) ≤
          (C*H/(r*X))/(1+(H/(r*P*Q))*|(ℓ : ℝ)|)^k := by
  obtain ⟨C, hC, hc⟩ := dyadicCompletionWeight_decay k
  refine ⟨18*C, by positivity, ?_⟩
  intro r P Q H X hr hP hQ hH hX hPX hQX ℓ
  have hp0 : 0 ≤ P := zero_le_one.trans hP
  have hq0 : 0 ≤ Q := zero_le_one.trans hQ
  have hp1 : 0 < P := zero_lt_one.trans_le hP
  have hq1 : 0 < Q := zero_lt_one.trans_le hQ
  let t := H/(r*P*Q)
  let D := (1+t*|(ℓ : ℝ)|)^k
  let s := Real.sqrt (P*Q)
  have ht : 0 < t := div_pos hH (mul_pos (mul_pos hr hp1) hq1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hp1 hq1)
  have hsq : s^2 = P*Q := Real.sq_sqrt (mul_nonneg hp0 hq0)
  have hhalf : 0 < X/2 := div_pos hX (by norm_num)
  have hsX : X/2 ≤ s := by
    calc
      _ = Real.sqrt ((X/2)^2) := (Real.sqrt_sq hhalf.le).symm
      _ ≤ s := by
        apply Real.sqrt_le_sqrt
        simpa only [pow_two] using mul_le_mul hPX hQX hhalf.le hp0
  have hPbound : 0 ≤ 2*Real.sqrt P+P⁻¹ := by positivity
  have hQbound : 0 ≤ 2*Real.sqrt Q+Q⁻¹ := by positivity
  have hb :
      (2*Real.sqrt P+P⁻¹)*(2*Real.sqrt Q+Q⁻¹) ≤ 9*s := by
    calc
      _ ≤ (3*Real.sqrt P)*(3*Real.sqrt Q) :=
        mul_le_mul (markedPrimeWeil_le hP) (markedPrimeWeil_le hQ) hQbound (by positivity)
      _ = _ := by rw [show s = Real.sqrt P*Real.sqrt Q from Real.sqrt_mul hp0 Q]; ring
  change ‖dyadicCompletionWeight t ℓ‖ *
      ((2*Real.sqrt P+P⁻¹)*(2*Real.sqrt Q+Q⁻¹)) ≤ (18*C*H/(r*X))/D
  calc
    _ ≤ (C*t/D)*(9*s) :=
      mul_le_mul (hc t ht.le ℓ) hb (mul_nonneg hPbound hQbound)
        (div_nonneg (mul_nonneg hC.le ht.le) hD.le)
    _ = (9*C*H/r/D)/s := by
      have ht' : t = H/(r*s^2) := by rw [hsq]; simp only [t, mul_assoc]
      rw [ht']
      field_simp [hr.ne', hD.ne', hs.ne'] <;> ring
    _ ≤ (9*C*H/r/D)/(X/2) :=
      div_le_div_of_nonneg_left (by positivity) hhalf hsX
    _ = _ := by field_simp [hr.ne', hD.ne', hX.ne'] <;> ring
theorem dyadicCompletionWeight_markedPrimes_cutoff_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r P Q H X L J : ℝ), 0 < r → 1 ≤ P → 1 ≤ Q → 0 < H → 0 < X →
        0 < L → X/2 ≤ P → X/2 ≤ Q → H*L ≤ J*r*X^2 → ∀ (ℓ : ℤ),
        ‖dyadicCompletionWeight (H/(r*P*Q)) ℓ‖ *
          ((2*Real.sqrt P+P⁻¹)*(2*Real.sqrt Q+Q⁻¹)) ≤ C*J*X/L := by
  obtain ⟨C, hC, hc⟩ := dyadicCompletionWeight_markedPrimes_decay 0
  refine ⟨C, hC, ?_⟩
  intro r P Q H X L J hr hP hQ hH hX hL hp hq hcut ℓ
  have hcoef : H/(r*X) ≤ J*X/L := by
    apply (div_le_div_iff₀ (mul_pos hr hX) hL).mpr
    calc
      H*L ≤ J*r*X^2 := hcut
      _ = (J*X)*(r*X) := by ring
  have hW := hc r P Q H X hr hP hQ hH hX hp hq ℓ
  simp only [pow_zero, div_one] at hW
  calc
    _ ≤ C*H/(r*X) := hW
    _ = C * (H/(r*X)) := by ring
    _ ≤ C * (J*X/L) := mul_le_mul_of_nonneg_left hcoef hC.le
    _ = _ := by ring
theorem dyadicCompletion_cutoff_ceil (r : ℕ) {X H J : ℝ}
    (hr : 0 < r) (hX : 0 < X) (hH : 0 < H) (hHmax : H ≤ X^2) (hJ : 1 ≤ J) :
    let L := ⌈J*(r : ℝ)*X^2/H⌉₊
    r ≤ L ∧ J*(r : ℝ)*X^2 ≤ H*L ∧ H*L ≤ (J+1)*(r : ℝ)*X^2 := by
  dsimp only
  let L := ⌈J*(r : ℝ)*X^2/H⌉₊
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hr)
  have hr₀ : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hnum : 0 ≤ J*(r : ℝ)*X^2 := by positivity
  have hleft : J*(r : ℝ)*X^2/H ≤ (L : ℝ) := Nat.le_ceil _
  have hright : (L : ℝ) ≤ J*(r : ℝ)*X^2/H + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hnum hH.le)).le
  have hHS : H ≤ (r : ℝ)*X^2 := by nlinarith only [hHmax, mul_nonneg (sub_nonneg.mpr hr₁) (sq_nonneg X)]
  refine ⟨?_, ?_, ?_⟩
  · have hrL : (r : ℝ) ≤ (L : ℝ) := by
      apply le_trans _ hleft
      apply (le_div_iff₀ hH).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hHmax hr₀.le,
        mul_nonneg (sub_nonneg.mpr hJ) (mul_nonneg hr₀.le (sq_nonneg X))]
    exact_mod_cast hrL
  · simpa only [mul_comm H] using (div_le_iff₀ hH).mp hleft
  · have h' := mul_le_mul_of_nonneg_left hright hH.le
    have hdiv : H*(J*(r : ℝ)*X^2/H) = J*(r : ℝ)*X^2 := by field_simp [hH.ne']
    rw [mul_add, mul_one, hdiv] at h'
    nlinarith only [h', hHS]
def periodicDyadicRemainder {T : ℕ} [NeZero T]
    (H : ℝ) (L : ℕ) (G : ZMod T → ℂ) : ℂ :=
  (∑ n ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H n : ℂ) * G n) -
    ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ),
      dyadicCompletionWeight (H/T) ℓ * periodicCompletionKernel G ℓ
theorem periodicDyadicRemainder_weighted_sum_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι : Type) (S : Finset ι) (T : ι → ℕ) [∀ i, NeZero (T i)]
        (H : ι → ℝ) (L : ι → ℕ) (G : ∀ i, ZMod (T i) → ℂ)
        (W : ι → ℂ) (J : ℝ), 0 ≤ J →
      (∀ i ∈ S, 0 < H i) →
      (∀ i ∈ S, J ≤ (H i/(T i : ℝ))*(L i : ℝ)) →
      (∑ i ∈ S, ‖W i‖*‖periodicDyadicRemainder (H i) (L i) (G i)‖) ≤
        (C/(1+J)^k) * ∑ i ∈ S, ‖W i‖ * ∑ b : ZMod (T i), ‖G i b‖ := by
  obtain ⟨C, hC, hc⟩ := periodicDyadicCompletion_error k
  refine ⟨C, hC, ?_⟩
  intro ι S T _ H L G W J hJ hH hmesh
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hb := hc (T i) (H i) (hH i hi) (L i) (G i)
  have hbase : 0 < 1+J := by linarith
  have hpos : 0 < (1+J)^k := pow_pos hbase _
  have hmesh' : 1+J ≤ 1+(H i/(T i : ℝ))*(L i : ℝ) :=
    add_le_add (le_refl (1 : ℝ)) (hmesh i hi)
  have hcoef : C/(1+(H i/(T i : ℝ))*(L i : ℝ))^k ≤ C/(1+J)^k :=
    div_le_div_of_nonneg_left hC.le hpos (pow_le_pow_left₀ hbase.le hmesh' k)
  change ‖periodicDyadicRemainder (H i) (L i) (G i)‖ ≤ _ at hb
  have hterm := mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right hcoef (sum_nonneg (fun _ _ => norm_nonneg _))))
    (norm_nonneg (W i))
  simpa only [mul_left_comm] using hterm
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionMixedErrors -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem compositeRankThree_norm_le_modulus {n : ℕ} [NeZero n] (a : ZMod n) :
    ‖compositeRankThree a‖ ≤ (n : ℝ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcard : Fintype.card (ZMod n)ˣ ≤ n := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective
      (fun u : (ZMod n)ˣ => (u : ZMod n)) Units.val_injective
  have hcardR : (Fintype.card (ZMod n)ˣ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hphase (w : ZMod n) : ‖ZMod.stdAddChar w‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  unfold compositeRankThree
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _u : (ZMod n)ˣ, ∑ _v : (ZMod n)ˣ, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
      exact (norm_sum_le _ _).trans
        (sum_le_sum (fun _v _ => (hphase _).le))
    _ = (n : ℝ)⁻¹ * (Fintype.card (ZMod n)ˣ : ℝ)^2 := by simp [pow_two]
    _ ≤ (n : ℝ)⁻¹ * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardR 2) (inv_nonneg.mpr hn.le)
    _ = _ := by field_simp [hn.ne'] <;> ring
variable {r p q : ℕ}
def mixedPeriodicWeight [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) : ZMod (r*(p*q)) → ℂ :=
  unitPeriodicWeight (fun b =>
    compositeRankThree ((A : ZMod (r*p))*mixedCompletionCastLeft r p q b) *
      star (compositeRankThree ((B : ZMod (r*q))*mixedCompletionCastRight r p q b)))
theorem mixedPeriodicWeight_mass_le [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) :
    (∑ b : ZMod (r*(p*q)), ‖mixedPeriodicWeight A B b‖) ≤
      (r : ℝ)^3*(p : ℝ)^2*(q : ℝ)^2 := by
  classical
  have hb (b : ZMod (r*(p*q))) : ‖mixedPeriodicWeight A B b‖ ≤ ((r*p : ℕ) : ℝ)*((r*q : ℕ) : ℝ) := by
    unfold mixedPeriodicWeight unitPeriodicWeight
    split_ifs
    · simp only [norm_mul, norm_star]
      exact mul_le_mul (compositeRankThree_norm_le_modulus _) (compositeRankThree_norm_le_modulus _)
        (norm_nonneg _) (Nat.cast_nonneg _)
    · simpa only [norm_zero] using mul_nonneg (Nat.cast_nonneg (r*p)) (Nat.cast_nonneg (r*q))
  calc
    _ ≤ ∑ _b : ZMod (r*(p*q)), ((r*p : ℕ) : ℝ)*((r*q : ℕ) : ℝ) :=
      sum_le_sum (fun b _ => hb b)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, ZMod.card, Nat.cast_mul]; ring
theorem mixedDyadicRemainder_weighted_sum_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι : Type) (S : Finset ι) (r p q : ι → ℕ)
        [∀ i, NeZero (r i*p i)] [∀ i, NeZero (r i*q i)] [∀ i, NeZero (r i*(p i*q i))]
        (A : ∀ i, (ZMod (r i*p i))ˣ) (B : ∀ i, (ZMod (r i*q i))ˣ)
        (H : ι → ℝ) (L : ι → ℕ) (W : ι → ℂ) (J R X V : ℝ),
      0 ≤ J → 0 ≤ R → 0 ≤ X → 0 ≤ V →
      (∀ i ∈ S, 0 < H i ∧ (r i : ℝ) ≤ R ∧ (p i : ℝ) ≤ X ∧ (q i : ℝ) ≤ X ∧
        ‖W i‖ ≤ V ∧ J*(r i : ℝ)*X^2 ≤ H i*(L i : ℝ)) →
      (∑ i ∈ S, ‖W i‖ * ‖periodicDyadicRemainder (H i) (L i)
          (mixedPeriodicWeight (A i) (B i))‖) ≤
        (C/(1+J)^k) * ((S.card : ℝ)*V*R^3*X^4) := by
  obtain ⟨C, hC, hc⟩ := periodicDyadicRemainder_weighted_sum_bound k
  refine ⟨C, hC, ?_⟩
  intro ι S r p q _ _ _ A B H L W J R X V hJ hR hX hV hdata
  let T (i : ι) := r i*(p i*q i)
  letI : ∀ i, NeZero (T i) := fun i => inferInstanceAs (NeZero (r i*(p i*q i)))
  let G (i : ι) : ZMod (T i) → ℂ := mixedPeriodicWeight (A i) (B i)
  have hmesh (i : ι) (hi : i ∈ S) : J ≤ (H i/(T i : ℝ))*(L i : ℝ) := by
    obtain ⟨_, _, hp, hq, _, hc⟩ := hdata i hi
    have hT : 0 < (T i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (T i)))
    have hpq : (p i : ℝ)*(q i : ℝ) ≤ X^2 := by
      simpa only [pow_two] using mul_le_mul hp hq (Nat.cast_nonneg _) hX
    have hTi : (T i : ℝ) ≤ (r i : ℝ)*X^2 := by
      simpa only [T, Nat.cast_mul] using mul_le_mul_of_nonneg_left hpq
        (Nat.cast_nonneg (r i) : 0 ≤ (r i : ℝ))
    calc
      _ ≤ (H i*(L i : ℝ))/(T i : ℝ) := (le_div_iff₀ hT).mpr
        ((mul_le_mul_of_nonneg_left hTi hJ).trans (by simpa only [mul_assoc] using hc))
      _ = _ := by ring
  have hmass (i : ι) (hi : i ∈ S) : (∑ b : ZMod (T i), ‖G i b‖) ≤ R^3*X^4 := by
    obtain ⟨_, hr, hp, hq, _, _⟩ := hdata i hi
    calc
      _ ≤ (r i : ℝ)^3*(p i : ℝ)^2*(q i : ℝ)^2 := mixedPeriodicWeight_mass_le (A i) (B i)
      _ ≤ R^3*X^2*X^2 := by
        exact mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2) (sq_nonneg _) (by positivity))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hUniform :
      (∑ i ∈ S, ‖W i‖ * ∑ b : ZMod (T i), ‖G i b‖) ≤ (S.card : ℝ)*V*R^3*X^4 := by
    calc
      _ ≤ ∑ _i ∈ S, V*(R^3*X^4) := sum_le_sum (fun i hi =>
        mul_le_mul (hdata i hi).2.2.2.2.1 (hmass i hi)
          (sum_nonneg (fun _ _ => norm_nonneg _)) hV)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  exact (hc ι S T H L G W J hJ (fun i hi => (hdata i hi).1) hmesh).trans
    (mul_le_mul_of_nonneg_left hUniform (by positivity))
def mixedDyadicTruncation [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (H : ℝ) (L : ℕ) (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) : ℂ :=
  ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ),
    dyadicCompletionWeight (H/((r*(p*q) : ℕ) : ℝ)) ℓ *
      periodicCompletionKernel (mixedPeriodicWeight A B) ℓ
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompositeProduct -/
section
noncomputable section
open Finset H1Transfer.TypeIII
namespace H1Tail.TypeIII
private theorem char_modulus_one (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  rw [show x = 0 from Subsingleton.elim _ _]
  exact AddChar.map_zero_eq_one _
private def uniqueUnitsModulusOne : Unique (ZMod 1)ˣ :=
  ⟨⟨1⟩, fun u => by
    letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    exact Units.ext (Subsingleton.elim _ _)⟩
theorem compositeRankThree_modulus_one (a : ZMod 1) :
    compositeRankThree a = 1 := by
  letI := uniqueUnitsModulusOne
  simp [compositeRankThree, char_modulus_one]
theorem compositeCorrelation_modulus_one (τ : ZMod 1) (c : (ZMod 1)ˣ) :
    compositeCorrelation τ c = 1 := by
  letI := uniqueUnitsModulusOne
  simp [compositeCorrelation, compositeRankThree_modulus_one, char_modulus_one]
private theorem castCRTLeft {m n : ℕ} (h : m.Coprime n) (x : ZMod (m*n)) :
    ZMod.castHom (show m ∣ m*n from ⟨n, rfl⟩) (ZMod m) x =
      (ZMod.chineseRemainder h x).1 := by
  let fst := (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom
  change ZMod.castHom _ (ZMod m) x = fst x
  exact DFunLike.congr_fun (RingHom.ext_zmod _ _) x
private theorem coprimePrimeProduct {p : ℕ} {s : Finset ℕ}
    (hp : p.Prime) (hps : p ∉ s) (hs : ∀ q ∈ s, q.Prime) :
    p.Coprime (∏ q ∈ s, q) :=
  Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes hp (hs q hq)).2 fun he => hps (he.symm ▸ hq)
private theorem primeProduct_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    0 < ∏ p ∈ s, p :=
  Finset.prod_pos fun p hp => (hs p hp).pos
def correlationPrimePiece {r : ℕ} (p : ℕ) (τ : ZMod r) (c : (ZMod r)ˣ) : ℂ := by
  classical
  exact if hp : p.Prime ∧ p ∣ r then
    letI : Fact p.Prime := ⟨hp.1⟩
    let f := ZMod.castHom hp.2 (ZMod p)
    sharedPrimeCorrelation (f τ * ((r / p : ℕ) : ZMod p)^2) (Units.map f.toMonoidHom c)
  else 1
theorem correlationPrimePiece_eq {r p : ℕ} [Fact p.Prime]
    (hp : p ∣ r) (τ : ZMod r) (c : (ZMod r)ˣ) :
    correlationPrimePiece p τ c =
      let f := ZMod.castHom hp (ZMod p)
      sharedPrimeCorrelation (f τ * ((r / p : ℕ) : ZMod p)^2) (Units.map f.toMonoidHom c) := by
  classical
  unfold correlationPrimePiece
  rw [dif_pos ⟨Fact.out, hp⟩]
private theorem correlationPrimePiece_first {p n : ℕ} [Fact p.Prime]
    (h : p.Coprime n) (τ : ZMod (p*n)) (c : (ZMod (p*n))ˣ) :
    correlationPrimePiece p τ c =
      compositeCorrelation ((ZMod.chineseRemainder h τ).1 * (n : ZMod p)^2)
        (completedUnitsCRT h c).1 := by
  have hp : p.Prime := Fact.out
  let f := ZMod.castHom (show p ∣ p*n from ⟨n, rfl⟩) (ZMod p)
  have hc : Units.map f.toMonoidHom c = (completedUnitsCRT h c).1 := by
    apply Units.ext
    change f (c : ZMod (p*n)) = (↑(completedUnitsCRT h c).1 : ZMod p)
    rw [completedUnitsCRT_fst]
    exact castCRTLeft h _
  rw [correlationPrimePiece_eq (show p ∣ p*n from ⟨n, rfl⟩), compositeCorrelation_prime]
  change sharedPrimeCorrelation (f τ * ((p*n/p : ℕ) : ZMod p)^2)
      (Units.map f.toMonoidHom c) = _
  rw [Nat.mul_div_cancel_left n hp.pos, hc, castCRTLeft h τ]
private theorem correlationPrimePiece_rest {m n p : ℕ} [Fact p.Prime]
    (h : m.Coprime n) (hp : p ∣ n) (τ : ZMod (m*n)) (c : (ZMod (m*n))ˣ) :
    correlationPrimePiece p τ c =
      correlationPrimePiece p ((ZMod.chineseRemainder h τ).2 * (m : ZMod n)^2)
        (completedUnitsCRT h c).2 := by
  have hd : p ∣ m*n := hp.trans ⟨m, Nat.mul_comm m n⟩
  let f := ZMod.castHom hd (ZMod p)
  let g := ZMod.castHom hp (ZMod p)
  let snd := (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom
  have hcomp : f = g.comp snd := RingHom.ext_zmod _ _
  have hcast (x : ZMod (m*n)) : f x = g (ZMod.chineseRemainder h x).2 :=
    DFunLike.congr_fun hcomp x
  have hc : Units.map f.toMonoidHom c =
      Units.map g.toMonoidHom (completedUnitsCRT h c).2 := by
    apply Units.ext
    change f (c : ZMod (m*n)) = g (↑(completedUnitsCRT h c).2 : ZMod n)
    rw [completedUnitsCRT_snd]
    exact hcast _
  have hphase : f τ * ((m*n/p : ℕ) : ZMod p)^2 =
      g ((ZMod.chineseRemainder h τ).2 * (m : ZMod n)^2) * ((n/p : ℕ) : ZMod p)^2 := by
    rw [hcast τ, Nat.mul_div_assoc m hp]
    simp only [Nat.cast_mul, map_mul, map_pow, map_natCast]
    ring
  rw [correlationPrimePiece_eq hd, correlationPrimePiece_eq hp]
  change sharedPrimeCorrelation (f τ * ((m*n/p : ℕ) : ZMod p)^2) (Units.map f.toMonoidHom c) =
    sharedPrimeCorrelation
      (g ((ZMod.chineseRemainder h τ).2 * (m : ZMod n)^2) * ((n/p : ℕ) : ZMod p)^2)
      (Units.map g.toMonoidHom (completedUnitsCRT h c).2)
  rw [hphase, hc]
private theorem compositeCorrelation_eq_product_of_primes (s : Finset ℕ) :
    (∀ p ∈ s, p.Prime) →
    ∀ {r : ℕ} [NeZero r], r = ∏ p ∈ s, p →
      ∀ (τ : ZMod r) (c : (ZMod r)ˣ),
        compositeCorrelation τ c = ∏ p ∈ s, correlationPrimePiece p τ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _ r _ hr τ c
      simp only [prod_empty] at hr
      subst r
      rw [compositeCorrelation_modulus_one, prod_empty]
  | @insert p s hps ih =>
      intro hs r _ hr τ c
      rw [prod_insert hps] at hr
      subst r
      let n := ∏ q ∈ s, q
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      letI : Fact p.Prime := ⟨hs p (mem_insert_self _ _)⟩
      letI : NeZero n := ⟨(primeProduct_pos hs').ne'⟩
      have hpn : p.Coprime n := coprimePrimeProduct Fact.out hps hs'
      have hrest := ih hs' (r := n) rfl
        ((ZMod.chineseRemainder hpn τ).2 * (p : ZMod n)^2) (completedUnitsCRT hpn c).2
      rw [compositeCorrelation_crt hpn, prod_insert hps, correlationPrimePiece_first hpn, hrest]
      congr 1
      apply prod_congr rfl
      intro q hq
      letI : Fact q.Prime := ⟨hs' q hq⟩
      exact (correlationPrimePiece_rest (p := q) hpn (Finset.dvd_prod_of_mem id hq) τ c).symm
theorem compositeCorrelation_eq_primeProduct {r : ℕ} [NeZero r] (hs : Squarefree r)
    (τ : ZMod r) (c : (ZMod r)ˣ) :
    compositeCorrelation τ c = ∏ p ∈ r.primeFactors, correlationPrimePiece p τ c :=
  compositeCorrelation_eq_product_of_primes r.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (Nat.prod_primeFactors_of_squarefree hs).symm τ c
end H1Tail.TypeIII
end
end
/- H1BTypeIIISwapped -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem swappedCRT_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} [Fintype A] {P : ι → Type*} [∀ i, Fintype (P i)]
    (e : A ≃ (∀ i, P i)) (K : ∀ i, P i → ℂ) :
    (∑ a : A, ‖∏ i, K i (e a i)‖^2) = ∏ i, (∑ y : P i, ‖K i y‖^2) := by
  have hnorm (u : ∀ i, P i) : ‖∏ i, K i (u i)‖^2 = ∏ i, ‖K i (u i)‖^2 := by
    rw [norm_prod, Finset.prod_pow]
  calc
    _ = ∑ u : ∀ i, P i, ‖∏ i, K i (u i)‖^2 :=
      Equiv.sum_comp e (fun u => ‖∏ i, K i (u i)‖^2)
    _ = ∑ u : ∀ i, P i, ∏ i, ‖K i (u i)‖^2 :=
      sum_congr rfl (fun u _ => hnorm u)
    _ = _ := (Fintype.prod_sum (fun i y => ‖K i y‖^2)).symm
def swappedCRTKernel {ι : Type*} [Fintype ι]
    {r : ℕ} {p : ι → ℕ} (e : ZMod r ≃ (∀ i, ZMod (p i)))
    (K : ∀ i, (ZMod (p i) × ZMod (p i) × ZMod (p i)) → ℂ)
    (v : ZMod r × ZMod r × ZMod r) : ℂ :=
  ∏ i, K i (e v.1 i, e v.2.1 i, e v.2.2 i)
theorem swappedCRTKernel_sum_norm_sq_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] {p : ι → ℕ} [∀ i, NeZero (p i)]
    (e : ZMod r ≃ (∀ i, ZMod (p i))) (hr : r = ∏ i, p i)
    (K : ∀ i, (ZMod (p i) × ZMod (p i) × ZMod (p i)) → ℂ)
    (hK : ∀ i, (∑ v : ZMod (p i) × ZMod (p i) × ZMod (p i), ‖K i v‖^2)
      ≤ 3 * (p i : ℝ)^4) :
    (∑ v : ZMod r × ZMod r × ZMod r, ‖swappedCRTKernel e K v‖^2) ≤
      3^(Fintype.card ι) * (r : ℝ)^4 := by
  let E : (ZMod r × ZMod r × ZMod r) ≃
      (∀ i, ZMod (p i) × ZMod (p i) × ZMod (p i)) :=
    { toFun := fun v i => (e v.1 i, e v.2.1 i, e v.2.2 i)
      invFun := fun u => (e.symm (fun i => (u i).1),
        e.symm (fun i => (u i).2.1), e.symm (fun i => (u i).2.2))
      left_inv := by intro v; simp
      right_inv := by intro u; funext i; simp }
  calc
    _ = ∏ i, ∑ y : ZMod (p i) × ZMod (p i) × ZMod (p i), ‖K i y‖^2 :=
      swappedCRT_sum_norm_sq E K
    _ ≤ ∏ i, (3 * (p i : ℝ)^4) :=
      prod_le_prod (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (fun i _ => hK i)
    _ = _ := by
      have hr' : (r : ℝ) = ∏ i, (p i : ℝ) := by
        exact_mod_cast hr
      rw [hr', prod_mul_distrib, Finset.prod_pow]
      simp
private theorem card_cast_fiber_le {r : ℕ} [NeZero r] (X : ℕ) (z : ZMod r) :
    ((range (X + 1)).filter (fun n : ℕ => (n : ZMod r) = z)).card ≤ X / r + 1 := by
  let S := (range (X + 1)).filter (fun n : ℕ => (n : ZMod r) = z)
  change S.card ≤ X / r + 1
  rw [← card_range (X / r + 1)]
  apply card_le_card_of_injOn (fun n : ℕ => n / r)
  · intro n hn
    have hnX : n ≤ X := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX))
  · intro n hn m hm h
    change n / r = m / r at h
    have hmod : n % r = m % r := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val
        ((mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)
    calc
      n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
      _ = m := by rw [hmod, h, Nat.mod_add_div]
theorem swappedCompletedBox_weighted_norms_sq_le
    {r : ℕ} [NeZero r]
    (S : Finset (ℕ × ℕ × ℕ)) (X L : ℕ)
    (hbox : ∀ v ∈ S, v.1 ≤ X ∧ v.2.1 ≤ X ∧ v.2.2 ≤ L)
    (K : ZMod r × ZMod r × ZMod r → ℂ) (W : ℕ × ℕ × ℕ → ℂ)
    (B : ℝ) (hK : (∑ v : ZMod r × ZMod r × ZMod r, ‖K v‖^2) ≤ B) :
    (∑ v ∈ S, ‖W v‖ * ‖K (v.1, v.2.1, v.2.2)‖)^2 ≤
      (∑ v ∈ S, ‖W v‖^2) *
        ((((X / r + 1)^2 * (L / r + 1) : ℕ) : ℝ) * B) := by
  classical
  let f (v : ℕ × ℕ × ℕ) : ZMod r × ZMod r × ZMod r :=
    (v.1, v.2.1, v.2.2)
  let D := (X / r + 1)^2 * (L / r + 1)
  have hD (z : ZMod r × ZMod r × ZMod r) :
      (S.filter (fun v => f v = z)).card ≤ D := by
    let U := (range (X+1)).filter (fun n : ℕ => (n : ZMod r) = z.1)
    let V := (range (X+1)).filter (fun n : ℕ => (n : ZMod r) = z.2.1)
    let F := (range (L+1)).filter (fun n : ℕ => (n : ZMod r) = z.2.2)
    have hsub : S.filter (fun v => f v = z) ⊆ U ×ˢ (V ×ˢ F) := by
      intro v hv
      obtain ⟨hvS, hvz⟩ := mem_filter.mp hv
      obtain ⟨h1, h2, h3⟩ := hbox v hvS
      have hz1 : (v.1 : ZMod r) = z.1 := congrArg Prod.fst hvz
      have hz2 : (v.2.1 : ZMod r) = z.2.1 := congrArg (fun z => z.2.1) hvz
      have hz3 : (v.2.2 : ZMod r) = z.2.2 := congrArg (fun z => z.2.2) hvz
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h1), hz1⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2), hz2⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h3), hz3⟩⟩⟩
    calc
      _ ≤ (U ×ˢ (V ×ˢ F)).card := card_le_card hsub
      _ = U.card * (V.card * F.card) := by simp only [card_product]
      _ ≤ D := by
        simpa only [D, pow_two, mul_assoc] using Nat.mul_le_mul (card_cast_fiber_le X z.1)
          (Nat.mul_le_mul (card_cast_fiber_le X z.2.1) (card_cast_fiber_le L z.2.2))
  have hsum : (∑ v ∈ S, ‖K (f v)‖^2) ≤ (D : ℝ) * B := by
    have hk : ∀ i ∈ S, f i ∈ (univ : Finset (ZMod r × ZMod r × ZMod r)) :=
      fun _ _ => mem_univ _
    calc
      _ = ∑ z : ZMod r × ZMod r × ZMod r, ∑ v ∈ S.filter (fun v => f v = z), ‖K (f v)‖^2 :=
        (sum_fiberwise_of_maps_to hk (fun v => ‖K (f v)‖^2)).symm
      _ ≤ (D : ℝ) * ∑ z : ZMod r × ZMod r × ZMod r, ‖K z‖^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro z _
        have hcard : ((S.filter (fun v => f v = z)).card : ℝ) ≤ D := by
          exact_mod_cast hD z
        calc
          _ = ∑ _v ∈ S.filter (fun v => f v = z), ‖K z‖^2 := by
            apply sum_congr rfl
            intro v hv
            rw [(mem_filter.mp hv).2]
          _ ≤ _ := by
            simpa only [sum_const, nsmul_eq_mul] using
              mul_le_mul_of_nonneg_right hcard (sq_nonneg ‖K z‖)
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq S (fun v => ‖W v‖) (fun v => ‖K (f v)‖)).trans
    (mul_le_mul_of_nonneg_left hsum (sum_nonneg fun _ _ => sq_nonneg _))
theorem swappedCompletion_exponent_margins {t d k m : ℝ}
    (ht : 1/3 ≤ t) (hm : m ≤ k) (hd : d ≤ (2-t)/3-k-t) :
    2*t+3*d/2+m ≤ 1-k/2 ∧
      3*t+4*d+2*m ≤ 17/9-2*k ∧
      t+2*d+m ≤ 7/9-k ∧
      3*(t+d)-1+m ≤ 2*t-2*k := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIISwappedDiagonal -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
open H1Transfer.TypeIII
theorem diagonalCompleted_period_norm_le
    {n : ℕ} [NeZero n] {A : Type*} [Fintype A]
    (val : A → ZMod n) (z : ℕ → A) (S : Finset ℕ) (H : ℕ)
    (hS : ∀ h ∈ S, h ≤ H ∧ val (z h) = (h : ZMod n))
    (F G : A → ℂ) (W : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ h ∈ S, ‖W h‖ ≤ B)
    (hF : (∑ a : A, ‖F a‖^2) ≤ (n : ℝ))
    (hG : (∑ a : A, ‖G a‖^2) ≤ (n : ℝ)) :
    ‖∑ h ∈ S, W h * F (z h) * star (G (z h))‖ ≤ B * ((H : ℝ) + n) := by
  classical
  have hcard (a : A) : (S.filter (fun h => z h = a)).card ≤ H/n+1 := by
    rw [← card_range (H/n+1)]
    apply card_le_card_of_injOn (fun h : ℕ => h/n)
    · intro h hh
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hS h (mem_filter.mp hh).1).1))
    · intro h hh k hk hq
      change h/n = k/n at hq
      have hmod : h % n = k % n := by
        obtain ⟨hhS, hz⟩ := mem_filter.mp hh
        obtain ⟨hkS, hz'⟩ := mem_filter.mp hk
        have hv : (h : ZMod n) = (k : ZMod n) := by
          rw [← (hS h hhS).2, ← (hS k hkS).2, hz, hz']
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hv
      calc
        h = h % n + n * (h/n) := (Nat.mod_add_div h n).symm
        _ = k := by rw [hmod, hq, Nat.mod_add_div]
  have hperiod (J : A → ℂ) (hJ : (∑ a : A, ‖J a‖^2) ≤ (n : ℝ)) :
      (∑ h ∈ S, ‖J (z h)‖^2) ≤ (H : ℝ) + n := by
    have hmap : ∀ h ∈ S, z h ∈ (univ : Finset A) := fun _ _ => mem_univ _
    calc
      _ = ∑ a : A, ∑ h ∈ S.filter (fun h => z h = a), ‖J (z h)‖^2 :=
        (sum_fiberwise_of_maps_to hmap (fun h => ‖J (z h)‖^2)).symm
      _ ≤ ((H/n+1 : ℕ) : ℝ) * ∑ a : A, ‖J a‖^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro a _
        have hc' : ((S.filter (fun h => z h = a)).card : ℝ) ≤ ((H/n+1 : ℕ) : ℝ) := by
          exact_mod_cast hcard a
        calc
          _ = ∑ _h ∈ S.filter (fun h => z h = a), ‖J a‖^2 := by
            apply sum_congr rfl
            intro h hh
            rw [(mem_filter.mp hh).2]
          _ ≤ _ := by
            simpa only [sum_const, nsmul_eq_mul] using
              mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖J a‖)
      _ ≤ ((H/n+1 : ℕ) : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hh : (((H/n : ℕ) : ℝ) * (n : ℝ)) ≤ (H : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self H n
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
          add_le_add hh (le_refl (n : ℝ))
  calc
    _ ≤ ∑ h ∈ S, B * ((‖F (z h)‖^2 + ‖G (z h)‖^2) / 2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
      simp only [norm_mul, norm_star]
      have h₁ := mul_le_mul_of_nonneg_right (hW h hh) (norm_nonneg (F (z h)))
      have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (G (z h)))
      apply h₂.trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖F (z h)‖-‖G (z h)‖)]) hB
    _ = B * (((∑ h ∈ S, ‖F (z h)‖^2) + ∑ h ∈ S, ‖G (z h)‖^2) / 2) := by
      simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hperiod F hF, hperiod G hG]) hB
end H1Tail.TypeIII
end
end
/- H1BTypeIIIRepeatedPrime -/
section
noncomputable section
open Finset H1Transfer.TypeIII
open scoped BigOperators
namespace H1Tail.TypeIII
def compositeRankThreeUnitMass (n : ℕ) [NeZero n] : ℝ :=
  ∑ u : (ZMod n)ˣ, ‖compositeRankThree (u : ZMod n)‖^2
private theorem compositeRankThreeUnitMass_mul {m n : ℕ} [NeZero m] [NeZero n]
    [NeZero (m*n)] (h : m.Coprime n) :
    compositeRankThreeUnitMass (m*n) =
      compositeRankThreeUnitMass m * compositeRankThreeUnitMass n := by
  classical
  let d : (ZMod m)ˣ := ((ZMod.unitOfCoprime n h.symm)⁻¹)^3
  let e : (ZMod n)ˣ := ((ZMod.unitOfCoprime m h)⁻¹)^3
  let E := (completedUnitsCRT h).toEquiv.trans
    (Equiv.prodCongr (Equiv.mulLeft d) (Equiv.mulLeft e))
  have hCRT (a : (ZMod (m*n))ˣ) :
      compositeRankThree (a : ZMod (m*n)) =
        compositeRankThree ((E a).1 : ZMod m) * compositeRankThree ((E a).2 : ZMod n) := by
    rw [compositeRankThree_crt h]
    change _ = compositeRankThree (↑(d*(completedUnitsCRT h a).1) : ZMod m) *
      compositeRankThree (↑(e*(completedUnitsCRT h a).2) : ZMod n)
    simp only [d, e, Units.val_mul, Units.val_pow_eq_pow_val, ← ZMod.inv_coe_unit,
      ZMod.coe_unitOfCoprime, completedUnitsCRT_fst, completedUnitsCRT_snd]
    congr 2 <;> ring
  let F (a : (ZMod m)ˣ) := ‖compositeRankThree (a : ZMod m)‖^2
  let G (b : (ZMod n)ˣ) := ‖compositeRankThree (b : ZMod n)‖^2
  calc
    _ = ∑ z : (ZMod (m*n))ˣ, F (E z).1 * G (E z).2 := by
      unfold compositeRankThreeUnitMass
      simp_rw [hCRT, norm_mul, mul_pow, F, G]
    _ = ∑ z : (ZMod m)ˣ × (ZMod n)ˣ, F z.1 * G z.2 :=
      Equiv.sum_comp E (fun z => F z.1 * G z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      rfl
private theorem compositeRankThreeUnitMass_le_of_primeProduct (s : Finset ℕ) :
    (∀ p ∈ s, p.Prime) → ∀ {n : ℕ} [NeZero n], n = ∏ p ∈ s, p →
      compositeRankThreeUnitMass n ≤ (n : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ n _ hn
    simp only [prod_empty] at hn
    subst n
    simp [compositeRankThreeUnitMass, compositeRankThree_modulus_one]
  | @insert p s hp ih =>
    intro hs n _ hn
    rw [prod_insert hp] at hn
    subst n
    let r := ∏ q ∈ s, q
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    letI : Fact p.Prime := ⟨hs p (mem_insert_self _ _)⟩
    letI : NeZero r := ⟨(Finset.prod_pos fun q hq => (hs' q hq).pos).ne'⟩
    have hpr : p.Coprime r := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes Fact.out (hs' q hq)).2 (fun h => hp (h.symm ▸ hq))
    have hp' : compositeRankThreeUnitMass p ≤ (p : ℝ) := by
      simpa only [compositeRankThreeUnitMass, compositeRankThree_prime] using
        (rankThree_norm_sq_sum_le (p := p))
    change compositeRankThreeUnitMass (p*r) ≤ ((p*r : ℕ) : ℝ)
    rw [compositeRankThreeUnitMass_mul hpr, Nat.cast_mul]
    exact mul_le_mul hp' (ih hs' (n := r) rfl)
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
theorem compositeRankThreeUnitMass_le {n : ℕ} [NeZero n] (hn : Squarefree n) :
    compositeRankThreeUnitMass n ≤ (n : ℝ) :=
  compositeRankThreeUnitMass_le_of_primeProduct n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (Nat.prod_primeFactors_of_squarefree hn).symm
private theorem compositeRankThreeUnitMass_rotate {n : ℕ} [NeZero n] (A : (ZMod n)ˣ) :
    (∑ u : (ZMod n)ˣ, ‖compositeRankThree (↑(A*u) : ZMod n)‖^2) =
      compositeRankThreeUnitMass n :=
  Equiv.sum_comp (Equiv.mulLeft A) (fun u => ‖compositeRankThree (u : ZMod n)‖^2)
def repeatedPrimeOriginalTerm {n : ℕ} [NeZero n] (A B : (ZMod n)ˣ) (h : ℕ) : ℂ :=
  if h.Coprime n then
    compositeRankThree ((A : ZMod n)*(h : ZMod n)) *
      star (compositeRankThree ((B : ZMod n)*(h : ZMod n)))
  else 0
theorem repeatedPrimeOriginalTerm_weighted_norm_le {n : ℕ} [NeZero n] (hn : Squarefree n)
    (A B : (ZMod n)ˣ) (S : Finset ℕ) (H : ℕ) (hS : ∀ h ∈ S, h ≤ H)
    (W : ℕ → ℂ) (J : ℝ) (hJ : 0 ≤ J) (hW : ∀ h ∈ S, ‖W h‖ ≤ J) :
    ‖∑ h ∈ S, W h * repeatedPrimeOriginalTerm A B h‖ ≤ J * ((H : ℝ) + n) := by
  classical
  let T := S.filter (fun h => h.Coprime n)
  let z (h : ℕ) : (ZMod n)ˣ :=
    if hz : h.Coprime n then ZMod.unitOfCoprime h hz else 1
  let F (u : (ZMod n)ˣ) := compositeRankThree (↑(A*u) : ZMod n)
  let G (u : (ZMod n)ˣ) := compositeRankThree (↑(B*u) : ZMod n)
  have hcast (h : ℕ) (hh : h ∈ T) : (z h : ZMod n) = (h : ZMod n) := by
    simp only [z, dif_pos (mem_filter.mp hh).2, ZMod.coe_unitOfCoprime]
  have heq :
      (∑ h ∈ S, W h * repeatedPrimeOriginalTerm A B h) =
        ∑ h ∈ T, W h * F (z h) * star (G (z h)) := by
    calc
      _ = ∑ h ∈ T, W h * repeatedPrimeOriginalTerm A B h := by
        symm
        apply sum_subset (filter_subset _ _)
        intro h hh hT
        have hc : ¬h.Coprime n := fun k => hT (mem_filter.mpr ⟨hh, k⟩)
        simp only [repeatedPrimeOriginalTerm, if_neg hc, mul_zero]
      _ = _ := by
        apply sum_congr rfl
        intro h hh
        simp only [repeatedPrimeOriginalTerm, if_pos (mem_filter.mp hh).2, F, G,
          Units.val_mul, hcast h hh, mul_assoc]
  rw [heq]
  exact diagonalCompleted_period_norm_le (fun u : (ZMod n)ˣ => (u : ZMod n))
    z T H (fun h hh => ⟨hS h (mem_filter.mp hh).1, hcast h hh⟩) F G W J hJ
    (fun h hh => hW h (mem_filter.mp hh).1)
    ((compositeRankThreeUnitMass_rotate A).trans_le (compositeRankThreeUnitMass_le hn))
    ((compositeRankThreeUnitMass_rotate B).trans_le (compositeRankThreeUnitMass_le hn))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualK3 -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
def unitRankThreeOnNaturals {n : ℕ} [NeZero n] (A : (ZMod n)ˣ) (h : ℕ) : ℂ :=
  if h.Coprime n then compositeRankThree ((A : ZMod n) * (h : ZMod n)) else 0
theorem unitRankThree_pair_eq_mixedPeriodicWeight {r p q : ℕ}
    [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) (h : ℕ) :
    unitRankThreeOnNaturals A h * star (unitRankThreeOnNaturals B h) =
      mixedPeriodicWeight A B (h : ZMod (r*(p*q))) := by
  classical
  have hc : h.Coprime (r*(p*q)) ↔ h.Coprime (r*p) ∧ h.Coprime (r*q) := by
    simp only [Nat.coprime_mul_iff_right]
    tauto
  by_cases hg : h.Coprime (r*(p*q))
  · have hunit := (ZMod.isUnit_iff_coprime h (r*(p*q))).mpr hg
    obtain ⟨hA, hB⟩ := hc.mp hg
    simp only [unitRankThreeOnNaturals, if_pos hA, if_pos hB,
      mixedPeriodicWeight, unitPeriodicWeight, dif_pos hunit, hunit.unit_spec, map_natCast]
  · have hunit : ¬IsUnit (h : ZMod (r*(p*q))) :=
      fun h' => hg ((ZMod.isUnit_iff_coprime h (r*(p*q))).mp h')
    simp only [mixedPeriodicWeight, unitPeriodicWeight, dif_neg hunit, unitRankThreeOnNaturals]
    by_cases hA : h.Coprime (r*p)
    · have hB : ¬h.Coprime (r*q) := fun h' => hg (hc.mpr ⟨hA, h'⟩)
      simp only [if_neg hB, star_zero, mul_zero]
    · simp only [if_neg hA, zero_mul]
theorem unitRankThree_pair_eq_repeatedPrime {n : ℕ} [NeZero n]
    (A B : (ZMod n)ˣ) (h : ℕ) :
    unitRankThreeOnNaturals A h * star (unitRankThreeOnNaturals B h) =
      repeatedPrimeOriginalTerm A B h := by
  by_cases hc : h.Coprime n
  · simp only [unitRankThreeOnNaturals, repeatedPrimeOriginalTerm, if_pos hc]
  · simp only [unitRankThreeOnNaturals, repeatedPrimeOriginalTerm, if_neg hc, star_zero, zero_mul]
theorem dyadicRankThreePair_eq_truncation_add_remainder {r p q : ℕ}
    [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) (H : ℝ) (L : ℕ) :
    (∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (unitRankThreeOnNaturals A h * star (unitRankThreeOnNaturals B h))) =
      mixedDyadicTruncation H L A B +
        periodicDyadicRemainder H L (mixedPeriodicWeight A B) := by
  simp_rw [unitRankThree_pair_eq_mixedPeriodicWeight]
  unfold mixedDyadicTruncation periodicDyadicRemainder
  ring
theorem dyadicRankThreePair_repeated_norm_le {n : ℕ} [NeZero n] (hs : Squarefree n)
    (A B : (ZMod n)ˣ) (H : ℝ) :
    ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (unitRankThreeOnNaturals A h * star (unitRankThreeOnNaturals B h))‖ ≤
        (⌈3*H⌉₊ : ℝ) + n := by
  simp_rw [unitRankThree_pair_eq_repeatedPrime]
  have h := repeatedPrimeOriginalTerm_weighted_norm_le hs A B (dyadicCutoffNatSupport H)
    ⌈3*H⌉₊ (fun _ h' => (mem_Icc.mp h').2) (fun h => (scaledDyadicCutoff H h : ℂ))
    1 (by norm_num) (fun h _ => by
      rw [Complex.norm_of_nonneg (scaledDyadicCutoff_nonneg H h)]
      exact scaledDyadicCutoff_le_one H h)
  simpa only [one_mul] using h
theorem dyadicRankThreePair_norm_le_truncation_add_remainder {r p q : ℕ}
    [NeZero (r*p)] [NeZero (r*q)] [NeZero (r*(p*q))]
    (A : (ZMod (r*p))ˣ) (B : (ZMod (r*q))ˣ) (H : ℝ) (L : ℕ) :
    ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (unitRankThreeOnNaturals A h * star (unitRankThreeOnNaturals B h))‖ ≤
      ‖mixedDyadicTruncation H L A B‖ +
        ‖periodicDyadicRemainder H L (mixedPeriodicWeight A B)‖ := by
  rw [dyadicRankThreePair_eq_truncation_add_remainder A B H L]
  exact norm_add_le _ _
end H1Tail.TypeIII
end
end
/- H1BTypeIIILocalSwitched -/
section
noncomputable section
open Finset H1Transfer.TypeIII
namespace H1Tail.TypeIII.Local
variable {p : ℕ} [Fact p.Prime]
private theorem scaled_cube_fiber_card_le (B c : (ZMod p)ˣ) :
    ((univ : Finset (ZMod p)ˣ).filter fun s => B * s^3 = c).card ≤ 3 := by
  classical
  let z := (c : ZMod p) / (B : ZMod p)
  let P := (Polynomial.X : Polynomial (ZMod p))^3 - Polynomial.C z
  have hdegree : P.natDegree = 3 := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hP : P ≠ 0 := by
    intro h
    simp [h] at hdegree
  let S := (univ : Finset (ZMod p)ˣ).filter fun s => B * s^3 = c
  have hmap : ∀ s ∈ S, (s : ZMod p) ∈ P.roots.toFinset := by
    intro s hs
    have h := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) (mem_filter.mp hs).2
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h
    have hslope : (s : ZMod p)^3 = z :=
      (eq_div_iff B.ne_zero).2 ((mul_comm _ _).trans h)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    simp [Polynomial.IsRoot, P, hslope]
  calc
    S.card ≤ P.roots.toFinset.card :=
      card_le_card_of_injOn (fun s => (s : ZMod p)) hmap
        (fun _ _ _ _ h => Units.ext h)
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 3 := hdegree ▸ Polynomial.card_roots' P
private theorem sum_scaled_cube_le (B : (ZMod p)ˣ) (w : (ZMod p)ˣ → ℝ)
    (hw : ∀ c, 0 ≤ w c) :
    (∑ s : (ZMod p)ˣ, w (B*s^3)) ≤ 3 * ∑ c : (ZMod p)ˣ, w c := by
  classical
  have hmap : ∀ s ∈ (univ : Finset (ZMod p)ˣ), B*s^3 ∈ (univ : Finset (ZMod p)ˣ) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  apply sum_le_sum
  intro c _
  have hcard : (((univ : Finset (ZMod p)ˣ).filter fun s => B*s^3 = c).card : ℝ) ≤ 3 := by
    exact_mod_cast scaled_cube_fiber_card_le B c
  calc
    _ = ∑ s ∈ univ.filter (fun s => B*s^3 = c), w c := by
      apply sum_congr rfl
      intro s hs
      rw [(mem_filter.mp hs).2]
    _ ≤ _ := by
      simpa only [sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right hcard (hw c)
theorem switchedPrimeCorrelation_secondMoment_le (A B : (ZMod p)ˣ) :
    (∑ v : (ZMod p)ˣ, ∑ u : (ZMod p)ˣ, ∑ ℓ : ZMod p,
      ‖sharedPrimeCorrelation (ℓ * ((A : ZMod p)*(u : ZMod p)^2 / (v : ZMod p)))
        (B*(u/v)^3)‖^2) ≤ 3 * (p : ℝ)^4 := by
  let w (c : (ZMod p)ˣ) := ∑ t : ZMod p, ‖sharedPrimeCorrelation t c‖^2
  have hfreq (u v : (ZMod p)ˣ) :
      (∑ ℓ : ZMod p,
        ‖sharedPrimeCorrelation (ℓ * ((A : ZMod p)*(u : ZMod p)^2 / (v : ZMod p)))
          (B*(u/v)^3)‖^2) = w (B*(u/v)^3) := by
    let k := (A : ZMod p)*(u : ZMod p)^2 / (v : ZMod p)
    have hk : k ≠ 0 := div_ne_zero (mul_ne_zero A.ne_zero (pow_ne_zero _ u.ne_zero)) v.ne_zero
    let e : ZMod p ≃ ZMod p :=
      ⟨fun t => t*k, fun t => t/k, fun t => mul_div_cancel_right₀ t hk,
        fun t => div_mul_cancel₀ t hk⟩
    exact Equiv.sum_comp e (fun t => ‖sharedPrimeCorrelation t (B*(u/v)^3)‖^2)
  have hdil (v : (ZMod p)ˣ) :
      (∑ u : (ZMod p)ˣ, w (B*(u/v)^3)) = ∑ u : (ZMod p)ˣ, w (B*u^3) := by
    have h := Equiv.sum_comp (Equiv.mulRight v⁻¹) (fun u : (ZMod p)ˣ => w (B*u^3))
    change (∑ u : (ZMod p)ˣ, w (B*(u*v⁻¹)^3)) = _ at h
    simpa only [div_eq_mul_inv] using h
  have hcardNat : Fintype.card (ZMod p)ˣ ≤ p := by
    simpa using Fintype.card_le_of_injective
      (fun u : (ZMod p)ˣ => (u : ZMod p)) (fun _ _ h => Units.ext h)
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hcardNat
  have hmass : (∑ c : (ZMod p)ˣ, w c) ≤ (p : ℝ)^3 :=
    sharedPrimeCorrelation_secondMoment_le
  simp_rw [hfreq, hdil]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ (Fintype.card (ZMod p)ˣ : ℝ) * (3 * ∑ c : (ZMod p)ˣ, w c) :=
      mul_le_mul_of_nonneg_left (sum_scaled_cube_le B w (fun c => by
        dsimp only [w]
        positivity)) (Nat.cast_nonneg _)
    _ ≤ (p : ℝ) * (3 * (p : ℝ)^3) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hmass (by norm_num))
        (by dsimp only [w]; positivity) (Nat.cast_nonneg _)
    _ = _ := by ring
def switchedPrimeCorrelationFull (A B : (ZMod p)ˣ) (u v ℓ : ZMod p) : ℂ :=
  if h : u ≠ 0 ∧ v ≠ 0 then
    sharedPrimeCorrelation (ℓ * ((A : ZMod p)*u^2 / v))
      (B*(Units.mk0 u h.1 / Units.mk0 v h.2)^3)
  else 0
theorem switchedPrimeCorrelationFull_apply_units
    (A B u v : (ZMod p)ˣ) (ℓ : ZMod p) :
    switchedPrimeCorrelationFull A B (u : ZMod p) (v : ZMod p) ℓ =
      sharedPrimeCorrelation (ℓ * ((A : ZMod p)*(u : ZMod p)^2 / (v : ZMod p)))
        (B*(u/v)^3) := by
  unfold switchedPrimeCorrelationFull
  rw [dif_pos ⟨u.ne_zero, v.ne_zero⟩]
  have hu : Units.mk0 (u : ZMod p) u.ne_zero = u := Units.ext rfl
  have hv : Units.mk0 (v : ZMod p) v.ne_zero = v := Units.ext rfl
  rw [hu, hv]
private theorem sum_only_units (f : ZMod p → ℝ) (hzero : f 0 = 0) :
    (∑ z : ZMod p, f z) = ∑ u : (ZMod p)ˣ, f (u : ZMod p) := by
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, fun _ _ h => Units.ext h⟩
  have himage : univ.map e = (univ : Finset (ZMod p)).erase 0 := by
    ext z
    simp only [Finset.mem_map, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨u, h⟩ => h ▸ u.ne_zero, fun hz => ⟨Units.mk0 z hz, rfl⟩⟩
  have h := sum_erase_add univ f (mem_univ (0 : ZMod p))
  rw [← himage, sum_map, hzero, add_zero] at h
  exact h.symm
theorem switchedPrimeCorrelationFull_secondMoment_le (A B : (ZMod p)ˣ) :
    (∑ z : ZMod p × ZMod p × ZMod p,
      ‖switchedPrimeCorrelationFull A B z.1 z.2.1 z.2.2‖^2) ≤ 3 * (p : ℝ)^4 := by
  simp only [Fintype.sum_prod_type]
  let f (u v : ZMod p) : ℝ :=
    ∑ ℓ : ZMod p, ‖switchedPrimeCorrelationFull A B u v ℓ‖^2
  change (∑ u : ZMod p, ∑ v : ZMod p, f u v) ≤ _
  have hleft : (∑ v : ZMod p, f 0 v) = 0 := by
    simp [f, switchedPrimeCorrelationFull]
  have hright (u : ZMod p) : (∑ v : ZMod p, f u v) = ∑ v : (ZMod p)ˣ, f u (v : ZMod p) :=
    sum_only_units (f u) (by simp [f, switchedPrimeCorrelationFull])
  rw [sum_only_units _ hleft]
  simp_rw [hright]
  rw [sum_comm]
  simp_rw [f, switchedPrimeCorrelationFull_apply_units]
  exact switchedPrimeCorrelation_secondMoment_le A B
end H1Tail.TypeIII.Local
end
end
/- H1BTypeIIISwappedUniform -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
private theorem modEq_prod_of_pairwise_coprime
    {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    {u v : ℕ} (s : Finset ι) (h : ∀ i ∈ s, u ≡ v [MOD p i]) :
    u ≡ v [MOD ∏ i ∈ s, p i] := by
  revert h
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i s hi ih =>
      intro h
      rw [prod_insert hi]
      have hc : (p i).Coprime (∏ j ∈ s, p j) :=
        Nat.Coprime.prod_right fun j hj => hp (fun hij => hi (hij.symm ▸ hj))
      exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨h i (mem_insert_self _ _), ih (fun j hj => h j (mem_insert_of_mem hj))⟩
def cofactorCRTEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hr : r = ∏ i, p i)
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) :
    ZMod r ≃ (∀ i, ZMod (p i)) :=
  Equiv.ofBijective (fun x i => (x.val : ZMod (p i))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y h
      have hm (i : ι) : x.val ≡ y.val [MOD p i] :=
        (ZMod.natCast_eq_natCast_iff x.val y.val (p i)).mp (congrFun h i)
      have hv : x.val ≡ y.val [MOD r] :=
        (congrArg (fun n : ℕ => x.val ≡ y.val [MOD n]) hr).mpr
          (modEq_prod_of_pairwise_coprime p hp univ (fun i _ => hm i))
      exact ZMod.val_injective r (hv.eq_of_lt_of_lt x.val_lt y.val_lt)
    · simpa only [ZMod.card, Fintype.card_pi] using hr)
theorem cofactorCRTEquiv_natCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hr : r = ∏ i, p i) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (n : ℕ) (i : ι) :
    cofactorCRTEquiv p hr hp (n : ZMod r) i = (n : ZMod (p i)) := by
  change (((n : ZMod r).val : ℕ) : ZMod (p i)) = _
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  have hdiv : p i ∣ r := by
    rw [hr]
    exact Finset.dvd_prod_of_mem p (mem_univ i)
  exact (Nat.mod_modEq n r).of_dvd hdiv
def swappedSharedFactor {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (A B : ∀ i, (ZMod (p i))ˣ) (v : ℕ × ℕ × ℕ) : ℂ :=
  ∏ i, Local.switchedPrimeCorrelationFull (A i) (B i) v.1 v.2.1 v.2.2
theorem swappedSharedFactor_weighted_norms_sq_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    (p : ι → ℕ) [∀ i, NeZero (p i)] [∀ i, Fact (p i).Prime]
    (hr : r = ∏ i, p i) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (A B : ∀ i, (ZMod (p i))ˣ)
    (S : Finset (ℕ × ℕ × ℕ)) (X L : ℕ)
    (hbox : ∀ v ∈ S, v.1 ≤ X ∧ v.2.1 ≤ X ∧ v.2.2 ≤ L)
    (W : ℕ × ℕ × ℕ → ℂ) :
    (∑ v ∈ S, ‖W v‖ * ‖swappedSharedFactor p A B v‖)^2 ≤
      (∑ v ∈ S, ‖W v‖^2) *
        ((((X / r + 1)^2 * (L / r + 1) : ℕ) : ℝ) *
          (3^(Fintype.card ι) * (r : ℝ)^4)) := by
  let e := cofactorCRTEquiv p hr hp
  let K (i : ι) (v : ZMod (p i) × ZMod (p i) × ZMod (p i)) :=
    Local.switchedPrimeCorrelationFull (A i) (B i) v.1 v.2.1 v.2.2
  have hK := swappedCRTKernel_sum_norm_sq_le e hr K
    (fun i => Local.switchedPrimeCorrelationFull_secondMoment_le (A i) (B i))
  have hb := swappedCompletedBox_weighted_norms_sq_le S X L hbox (swappedCRTKernel e K) W _ hK
  simpa only [swappedCRTKernel, e, K, cofactorCRTEquiv_natCast, swappedSharedFactor] using hb
theorem swappedSharedFactor_completed_bound_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    (p : ι → ℕ) [∀ i, NeZero (p i)] [∀ i, Fact (p i).Prime]
    (hr : r = ∏ i, p i) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (A B : ∀ i, (ZMod (p i))ˣ)
    (S : Finset (ℕ × ℕ × ℕ)) (X L : ℕ)
    (hbox : ∀ v ∈ S, v.1 ≤ X ∧ v.2.1 ≤ X ∧ v.2.2 ≤ L)
    (hX : r ≤ X) (hL : r ≤ L)
    (W : ℕ × ℕ × ℕ → ℂ) (C : ℝ)
    (hW : ∀ v ∈ S, ‖W v‖ ≤ C * (X : ℝ) / (L : ℝ)) :
    (∑ v ∈ S, ‖W v‖ * ‖swappedSharedFactor p A B v‖)^2 ≤
      64 * C^2 * (X : ℝ)^6 * (r : ℝ) * 3^(Fintype.card ι) := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne r))
  have hr1 : 1 ≤ r := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast ((Nat.pos_of_ne_zero (NeZero.ne r)).trans_le hL)
  have hcard : S.card ≤ (X+1)^2*(L+1) := by
    have hsub : S ⊆ range (X+1) ×ˢ (range (X+1) ×ˢ range (L+1)) := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hbox v hv
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h1),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2),
          mem_range.mpr (Nat.lt_succ_of_le h3)⟩⟩
    simpa only [card_product, card_range, pow_two, mul_assoc] using card_le_card hsub
  have hplus {n : ℕ} (hn : r ≤ n) : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hr1.trans hn)
    linarith
  have hdiv {n : ℕ} (hn : r ≤ n) :
      ((n/r+1 : ℕ) : ℝ) ≤ 2 * (n : ℝ)/(r : ℝ) := by
    have h₁ : (((n/r : ℕ) : ℝ) * (r : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n r
    have h₂ : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hrpos).mpr
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith
  let W₀ : ℝ := C * (X : ℝ) / (L : ℝ)
  have hmass : (∑ v ∈ S, ‖W v‖^2) ≤
      (2*(X : ℝ))^2 * (2*(L : ℝ)) * W₀^2 := by
    calc
      _ ≤ ∑ _v ∈ S, W₀^2 :=
        sum_le_sum (fun v hv => pow_le_pow_left₀ (norm_nonneg _) (hW v hv) 2)
      _ = (S.card : ℝ) * W₀^2 := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ((X : ℝ)+1)^2 * ((L : ℝ)+1) * W₀^2 := by
        have ha : (S.card : ℝ) ≤ ((X : ℝ)+1)^2 * ((L : ℝ)+1) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (by positivity) (hplus hX) 2) (hplus hL)
            (by positivity) (sq_nonneg _)) (sq_nonneg _)
  have hcount :
      (((X/r+1)^2 * (L/r+1) : ℕ) : ℝ) ≤
        (2*(X : ℝ)/(r : ℝ))^2 * (2*(L : ℝ)/(r : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv hX) 2)
      (hdiv hL) (Nat.cast_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (∑ v ∈ S, ‖W v‖^2) *
        ((((X/r+1)^2 * (L/r+1) : ℕ) : ℝ) * (3^(Fintype.card ι) * (r : ℝ)^4)) :=
      swappedSharedFactor_weighted_norms_sq_le p hr hp A B S X L hbox W
    _ ≤ ((2*(X : ℝ))^2 * (2*(L : ℝ)) * W₀^2) *
        (((2*(X : ℝ)/(r : ℝ))^2 * (2*(L : ℝ)/(r : ℝ))) *
          (3^(Fintype.card ι) * (r : ℝ)^4)) := by
      exact mul_le_mul hmass (mul_le_mul_of_nonneg_right hcount (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      dsimp [W₀]
      field_simp [ne_of_gt hrpos, ne_of_gt hLpos]; ring
theorem swappedCompletion_smoothed_exponent_margins {t d k m ε : ℝ}
    (ht : 1/3 ≤ t) (hm : m ≤ k + ε) (hd : d ≤ (2-t)/3-k-t) :
    2*t+3*d/2+m ≤ 1-k/2+ε ∧
      3*t+4*d+2*m ≤ 17/9-2*k+2*ε ∧
      t+2*d+m ≤ 7/9-k+ε ∧
      3*(t+d)-1+m ≤ 2*t-2*k+ε := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    swappedCompletion_exponent_margins ht (m := m-ε) (by linarith) hd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIISwappedActual -/
section
noncomputable section
open Finset H1Transfer.TypeIII
open scoped BigOperators
namespace H1Tail.TypeIII
private theorem primeCofactorCoprime {r : ℕ} (hs : Squarefree r)
    (i : ↥r.primeFactors) : (r / i.val).Coprime i.val := by
  have hd := Nat.dvd_of_mem_primeFactors i.property
  have hm : Squarefree (i.val * (r / i.val)) := by
    rw [Nat.mul_div_cancel' hd]
    exact hs
  exact (Nat.coprime_of_squarefree_mul hm).symm
def cofactorPrimeReduction {r : ℕ} (i : ↥r.primeFactors) :
    (ZMod r)ˣ →* (ZMod i.val)ˣ :=
  Units.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors i.property) (ZMod i.val)).toMonoidHom
def cofactorPrimeFirstScale {r : ℕ} (hs : Squarefree r)
    (A : (ZMod r)ˣ) (i : ↥r.primeFactors) : (ZMod i.val)ˣ :=
  cofactorPrimeReduction i A * (ZMod.unitOfCoprime (r / i.val) (primeCofactorCoprime hs i))^2
private theorem primePiece_scaled {r : ℕ} [NeZero r] (hs : Squarefree r)
    (i : ↥r.primeFactors) [Fact i.val.Prime]
    (A B u v : (ZMod r)ˣ) (ℓ : ZMod r) :
    correlationPrimePiece i.val (ℓ * (↑(A*u^2/v) : ZMod r)) (B*(u/v)^3) =
      Local.switchedPrimeCorrelationFull (cofactorPrimeFirstScale hs A i)
        (cofactorPrimeReduction i B) (cofactorPrimeReduction i u : ZMod i.val)
        (cofactorPrimeReduction i v : ZMod i.val)
        (ZMod.castHom (Nat.dvd_of_mem_primeFactors i.property) (ZMod i.val) ℓ) := by
  classical
  let g : ZMod r →+* ZMod i.val :=
    ZMod.castHom (Nat.dvd_of_mem_primeFactors i.property) (ZMod i.val)
  let f := cofactorPrimeReduction i
  have hA :
      (cofactorPrimeFirstScale hs A i : ZMod i.val) =
        (f A : ZMod i.val) * ((r / i.val : ℕ) : ZMod i.val)^2 := by
    simp only [cofactorPrimeFirstScale, Units.val_mul, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, f]
  have hscale :
      g (↑(A*u^2/v) : ZMod r) =
        (f A : ZMod i.val) * (f u : ZMod i.val)^2 / (f v : ZMod i.val) := by
    change (f (A*u^2/v) : ZMod i.val) = _
    rw [map_div, map_mul, map_pow]
    simp only [div_eq_mul_inv, Units.val_mul, Units.val_pow_eq_pow_val, ← ZMod.inv_coe_unit]
  have hc : f (B*(u/v)^3) = f B * (f u / f v)^3 := by
    rw [map_mul, map_pow, map_div]
  rw [correlationPrimePiece_eq (Nat.dvd_of_mem_primeFactors i.property),
    Local.switchedPrimeCorrelationFull_apply_units]
  change sharedPrimeCorrelation (g (ℓ * ↑(A*u^2/v)) * ((r / i.val : ℕ) : ZMod i.val)^2)
      (f (B*(u/v)^3)) =
    sharedPrimeCorrelation (g ℓ * ((cofactorPrimeFirstScale hs A i : ZMod i.val) *
      (f u : ZMod i.val)^2 / (f v : ZMod i.val))) (f B * (f u / f v)^3)
  rw [map_mul, hscale, hA, hc]
  congr 1
  simp only [div_eq_mul_inv]
  ring
theorem mixedScaledCorrelation_eq_switchedProduct {r : ℕ} [NeZero r] (hs : Squarefree r)
    (A B u v : (ZMod r)ˣ) (ℓ : ZMod r) :
    letI : ∀ i : ↥r.primeFactors, Fact i.val.Prime :=
      fun i => ⟨Nat.prime_of_mem_primeFactors i.property⟩
    mixedScaledCorrelation A B u v ℓ =
      ∏ i : ↥r.primeFactors, Local.switchedPrimeCorrelationFull
        (cofactorPrimeFirstScale hs A i) (cofactorPrimeReduction i B)
        (cofactorPrimeReduction i u : ZMod i.val) (cofactorPrimeReduction i v : ZMod i.val)
        (ZMod.castHom (Nat.dvd_of_mem_primeFactors i.property) (ZMod i.val) ℓ) := by
  classical
  unfold mixedScaledCorrelation
  rw [compositeCorrelation_eq_primeProduct hs, ← Finset.prod_coe_sort r.primeFactors]
  apply Finset.prod_congr rfl
  intro i _
  letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact primePiece_scaled hs i A B u v ℓ
private theorem cofactorPrimeReduction_natCast {r : ℕ} (i : ↥r.primeFactors)
    {n : ℕ} (hn : n.Coprime r) :
    (cofactorPrimeReduction i (ZMod.unitOfCoprime n hn) : ZMod i.val) = (n : ZMod i.val) := by
  change ZMod.castHom (Nat.dvd_of_mem_primeFactors i.property) (ZMod i.val)
    (↑(ZMod.unitOfCoprime n hn) : ZMod r) = _
  rw [ZMod.coe_unitOfCoprime, map_natCast]
def mixedScaledNaturalCorrelation {r : ℕ} [NeZero r] (A B : (ZMod r)ˣ)
    (z : ℕ × ℕ × ℕ) : ℂ :=
  if hu : z.1.Coprime r then
    if hv : z.2.1.Coprime r then
      mixedScaledCorrelation A B (ZMod.unitOfCoprime z.1 hu)
        (ZMod.unitOfCoprime z.2.1 hv) (z.2.2 : ZMod r)
    else 0
  else 0
theorem mixedScaledNaturalCorrelation_apply {r : ℕ} [NeZero r] (A B : (ZMod r)ˣ)
    (z : ℕ × ℕ × ℕ) (hu : z.1.Coprime r) (hv : z.2.1.Coprime r) :
    mixedScaledNaturalCorrelation A B z =
      mixedScaledCorrelation A B (ZMod.unitOfCoprime z.1 hu) (ZMod.unitOfCoprime z.2.1 hv)
        (z.2.2 : ZMod r) := by
  simp only [mixedScaledNaturalCorrelation, dif_pos hu, dif_pos hv]
theorem mixedScaledNaturalCorrelation_eq_swappedSharedFactor {r : ℕ} [NeZero r]
    (hs : Squarefree r) (A B : (ZMod r)ˣ) (z : ℕ × ℕ × ℕ)
    (hu : z.1.Coprime r) (hv : z.2.1.Coprime r) :
    letI : ∀ i : ↥r.primeFactors, Fact i.val.Prime :=
      fun i => ⟨Nat.prime_of_mem_primeFactors i.property⟩
    mixedScaledNaturalCorrelation A B z =
      swappedSharedFactor (fun i : ↥r.primeFactors => i.val)
        (cofactorPrimeFirstScale hs A) (fun i => cofactorPrimeReduction i B) z := by
  classical
  rw [mixedScaledNaturalCorrelation_apply A B z hu hv,
    mixedScaledCorrelation_eq_switchedProduct hs, swappedSharedFactor]
  apply Finset.prod_congr rfl
  intro i _
  rw [cofactorPrimeReduction_natCast i hu, cofactorPrimeReduction_natCast i hv, map_natCast]
theorem mixedScaledNaturalCorrelation_completed_bound_sq {r : ℕ} [NeZero r]
    (hs : Squarefree r) (A B : (ZMod r)ˣ)
    (S : Finset (ℕ × ℕ × ℕ)) (X L : ℕ)
    (hbox : ∀ z ∈ S, z.1 ≤ X ∧ z.2.1 ≤ X ∧ z.2.2 ≤ L)
    (hc : ∀ z ∈ S, z.1.Coprime r ∧ z.2.1.Coprime r)
    (hX : r ≤ X) (hL : r ≤ L)
    (W : ℕ × ℕ × ℕ → ℂ) (C : ℝ)
    (hW : ∀ z ∈ S, ‖W z‖ ≤ C * (X : ℝ) / (L : ℝ)) :
    (∑ z ∈ S, ‖W z‖ * ‖mixedScaledNaturalCorrelation A B z‖)^2 ≤
      64 * C^2 * (X : ℝ)^6 * (r : ℝ) * 3^r.primeFactors.card := by
  classical
  let p := fun i : ↥r.primeFactors => i.val
  letI hprime : ∀ i : ↥r.primeFactors, Fact (p i).Prime :=
    fun i => ⟨Nat.prime_of_mem_primeFactors i.property⟩
  letI : ∀ i : ↥r.primeFactors, NeZero (p i) :=
    fun i => ⟨(hprime i).out.ne_zero⟩
  have hr : r = ∏ i, p i := by
    exact ((Finset.prod_coe_sort r.primeFactors id).trans
      (Nat.prod_primeFactors_of_squarefree hs)).symm
  have hp : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j h
    exact (Nat.coprime_primes (hprime i).out (hprime j).out).2
      (fun hval => h (Subtype.ext hval))
  have hequal :
      (∑ z ∈ S, ‖W z‖ * ‖mixedScaledNaturalCorrelation A B z‖) =
        ∑ z ∈ S, ‖W z‖ *
          ‖swappedSharedFactor p (cofactorPrimeFirstScale hs A)
            (fun i => cofactorPrimeReduction i B) z‖ := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [mixedScaledNaturalCorrelation_eq_swappedSharedFactor hs A B z (hc z hz).1 (hc z hz).2]
  rw [hequal]
  simpa only [Fintype.card_coe] using swappedSharedFactor_completed_bound_sq p hr hp
    (cofactorPrimeFirstScale hs A) (fun i => cofactorPrimeReduction i B)
    S X L hbox hX hL W C hW
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionOffDiagonal -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
def mixedMarkedWeilFactor (p q : ℕ) : ℝ :=
  (2*Real.sqrt p+(p : ℝ)⁻¹) * (2*Real.sqrt q+(q : ℝ)⁻¹)
private theorem mixedMarkedWeilFactor_nonneg (p q : ℕ) :
    0 ≤ mixedMarkedWeilFactor p q := by
  unfold mixedMarkedWeilFactor
  positivity
theorem mixedOffDiagonalCompletion_sum_sq_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) [NeZero r] (hs : Squarefree r)
      (S : Finset (ℕ × ℕ × ℕ)) (X L : ℕ)
      [∀ z : ↥S, NeZero (r*z.val.1)]
      [∀ z : ↥S, NeZero (r*z.val.2.1)]
      [∀ z : ↥S, NeZero (r*(z.val.1*z.val.2.1))]
      (hbox : ∀ z ∈ S, z.1 ≤ X ∧ z.2.1 ≤ X ∧ z.2.2 ≤ L)
      (hlo : ∀ z ∈ S, (X : ℝ)/2 ≤ (z.1 : ℝ) ∧ (X : ℝ)/2 ≤ (z.2.1 : ℝ))
      (hprime : ∀ z ∈ S, z.1.Prime ∧ z.2.1.Prime ∧ z.1.Coprime z.2.1)
      (hc : ∀ z ∈ S, z.1.Coprime r ∧ z.2.1.Coprime r)
      (hX : r ≤ X) (hL : r ≤ L) (H J : ℝ), 0 < H →
      H*(L : ℝ) ≤ J*(r : ℝ)*(X : ℝ)^2 →
      ∀ (negative : Bool) (N D m₁ m₂ : ℤ)
        (N₀ : CompletionIntegerUnit r N) (D₀ : CompletionIntegerUnit r D)
        (M₁₀ : CompletionIntegerUnit r m₁) (M₂₀ : CompletionIntegerUnit r m₂)
        (N₁ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.1) N)
        (D₁ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.1) D)
        (N₂ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.2.1) N)
        (D₂ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.2.1) D)
        (M₁ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.1) m₁)
        (M₂ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.2.1) m₂),
      (∑ z ∈ S.attach,
        ‖dyadicCompletionWeight (H/((r*(z.val.1*z.val.2.1) : ℕ) : ℝ))
            (completionSignedFrequency negative z.val.2.2) *
          periodicCompletionKernel
            (mixedPeriodicWeight ((N₁ z).1/(D₁ z).1/(M₁ z).1) ((N₂ z).1/(D₂ z).1/(M₂ z).1))
            (completionSignedFrequency negative z.val.2.2)‖)^2 ≤
        64*(C*J)^2*(X : ℝ)^6*(r : ℝ)*3^r.primeFactors.card := by
  obtain ⟨C, hC, hweight⟩ := dyadicCompletionWeight_markedPrimes_cutoff_le
  refine ⟨C, hC, ?_⟩
  intro r _ hs S X L _ _ _ hbox hlo hprime hc hX hL H J hH hcut negative N D m₁ m₂
      N₀ D₀ M₁₀ M₂₀ N₁ D₁ N₂ D₂ M₁ M₂
  let U := M₁₀.1/(N₀.1/D₀.1)
  let V := M₁₀.1/M₂₀.1
  let U' := if negative then -U else U
  let K (z : ℕ × ℕ × ℕ) := mixedScaledNaturalCorrelation U' V z
  let w (z : ℕ × ℕ × ℕ) :=
    dyadicCompletionWeight (H/((r*(z.1*z.2.1) : ℕ) : ℝ))
      (completionSignedFrequency negative z.2.2)
  let W (z : ℕ × ℕ × ℕ) : ℂ := w z * (mixedMarkedWeilFactor z.1 z.2.1 : ℂ)
  have hWnorm (z : ℕ × ℕ × ℕ) : ‖W z‖ = ‖w z‖ * mixedMarkedWeilFactor z.1 z.2.1 := by
    change ‖w z*(mixedMarkedWeilFactor z.1 z.2.1 : ℂ)‖ = _
    rw [norm_mul, Complex.norm_of_nonneg (mixedMarkedWeilFactor_nonneg z.1 z.2.1)]
  have hrN := Nat.pos_of_ne_zero (NeZero.ne r)
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrN
  have hX0 : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (hrN.trans_le hX)
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (hrN.trans_le hL)
  have hW (z : ℕ × ℕ × ℕ) (hz : z ∈ S) : ‖W z‖ ≤ (C*J)*(X : ℝ)/(L : ℝ) := by
    have hP : (1 : ℝ) ≤ (z.1 : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr (hprime z hz).1.pos
    have hQ : (1 : ℝ) ≤ (z.2.1 : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr (hprime z hz).2.1.pos
    have hb := hweight (r : ℝ) (z.1 : ℝ) (z.2.1 : ℝ) H X L J hr0 hP hQ hH hX0 hL0
      (hlo z hz).1 (hlo z hz).2 hcut (completionSignedFrequency negative z.2.2)
    rw [hWnorm]
    simpa only [w, mixedMarkedWeilFactor, Nat.cast_mul, mul_assoc] using hb
  have hterm (z : ↥S) :
      ‖w z.val * periodicCompletionKernel
          (mixedPeriodicWeight ((N₁ z).1/(D₁ z).1/(M₁ z).1)
            ((N₂ z).1/(D₂ z).1/(M₂ z).1))
          (completionSignedFrequency negative z.val.2.2)‖ ≤
        ‖W z.val‖ * ‖K z.val‖ := by
    obtain ⟨hp,hq,hpq⟩ := hprime z.val z.property
    obtain ⟨hpr,hqr⟩ := hc z.val z.property
    letI : Fact z.val.1.Prime := ⟨hp⟩
    letI : Fact z.val.2.1.Prime := ⟨hq⟩
    letI : NeZero (z.val.1*z.val.2.1) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let ℓ := completionSignedFrequency negative z.val.2.2
    let P := ZMod.unitOfCoprime z.val.1 hpr
    let Q := ZMod.unitOfCoprime z.val.2.1 hqr
    have hK : mixedScaledCorrelation U V P Q (ℓ : ZMod r) = K z.val := by
      dsimp only [K]
      rw [mixedScaledNaturalCorrelation_apply U' V z.val hpr hqr]
      cases negative
      · simp only [ℓ, completionSignedFrequency, Bool.false_eq_true, if_false,
          Int.cast_natCast, U', P, Q]
      · simpa only [ℓ, completionSignedFrequency, U', if_pos rfl, if_true, P, Q,
          Int.cast_neg, Int.cast_natCast] using
          mixedScaledCorrelation_neg_natCast U V P Q z.val.2.2
    have hb := mixedPrimeCompletedFactor_norm_le_scaled_of_integer_quotient
      hpr.symm hqr.symm hpq N₀ D₀ M₁₀ M₂₀
        (N₁ z) (D₁ z) (N₂ z) (D₂ z) (M₁ z) (M₂ z) ℓ
    change ‖mixedPrimeCompletedFactor (ℓ : ZMod (r*(z.val.1*z.val.2.1)))
      ((N₁ z).1/(D₁ z).1/(M₁ z).1) ((N₂ z).1/(D₂ z).1/(M₂ z).1)‖ ≤
      ‖mixedScaledCorrelation U V P Q (ℓ : ZMod r)‖ *
        mixedMarkedWeilFactor z.val.1 z.val.2.1 at hb
    rw [hK] at hb
    rw [norm_mul, hWnorm]
    rw [show periodicCompletionKernel
        (mixedPeriodicWeight ((N₁ z).1/(D₁ z).1/(M₁ z).1) ((N₂ z).1/(D₂ z).1/(M₂ z).1))
        (completionSignedFrequency negative z.val.2.2) =
      mixedPrimeCompletedFactor (ℓ : ZMod (r*(z.val.1*z.val.2.1)))
        ((N₁ z).1/(D₁ z).1/(M₁ z).1) ((N₂ z).1/(D₂ z).1/(M₂ z).1) from
      periodicCompletionKernel_mixed _ _ _]
    calc
      _ ≤ ‖w z.val‖ * (‖K z.val‖ * mixedMarkedWeilFactor z.val.1 z.val.2.1) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by ring
  have hSum :
      (∑ z ∈ S.attach,
        ‖w z.val * periodicCompletionKernel
            (mixedPeriodicWeight ((N₁ z).1/(D₁ z).1/(M₁ z).1)
              ((N₂ z).1/(D₂ z).1/(M₂ z).1))
            (completionSignedFrequency negative z.val.2.2)‖) ≤
        ∑ z ∈ S, ‖W z‖ * ‖K z‖ := by
    calc
      _ ≤ ∑ z ∈ S.attach, ‖W z.val‖ * ‖K z.val‖ := sum_le_sum (fun z _ => hterm z)
      _ = _ := sum_attach S (fun z => ‖W z‖ * ‖K z‖)
  exact (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hSum 2).trans
    (mixedScaledNaturalCorrelation_completed_bound_sq hs U' V S X L hbox hc hX hL W (C*J) hW)
theorem completedFrequency_symmetric_sum_sq_le {B : Type*}
    (S : Finset B) (L : ℕ) (F : B → ℤ → ℂ) :
    (∑ b ∈ S, ‖∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), F b ℓ‖)^2 ≤
      2*((∑ b ∈ S, ∑ j ∈ range (L+1), ‖F b (j : ℤ)‖)^2 +
        (∑ b ∈ S, ∑ j ∈ Icc (1 : ℕ) L, ‖F b (-(j : ℤ))‖)^2) := by
  let pos : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), fun m n he => by
    change (m : ℤ) = (n : ℤ) at he
    exact_mod_cast he⟩
  let neg : ℕ ↪ ℤ :=
    ⟨fun n => -(n : ℤ), fun _ _ he => by exact_mod_cast (neg_injective he)⟩
  let P := (range (L+1)).map pos
  let N := (Icc (1 : ℕ) L).map neg
  have hsplit : Icc (-(L : ℤ)) (L : ℤ) = P ∪ N := by
    ext z
    constructor
    · intro hz
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hz
      by_cases hsign : 0 ≤ z
      · have hz' := Int.toNat_of_nonneg hsign
        have hzL : z.toNat < L+1 := by omega
        exact mem_union.mpr (Or.inl (mem_map.mpr ⟨z.toNat, mem_range.mpr hzL, hz'⟩))
      · have hnonneg : 0 ≤ -z := by omega
        have hz' := Int.toNat_of_nonneg hnonneg
        have hzL : 1 ≤ (-z).toNat ∧ (-z).toNat ≤ L := by omega
        have he : neg (-z).toNat = z := by
          change -(((-z).toNat : ℕ) : ℤ) = z
          rw [hz', neg_neg]
        exact mem_union.mpr (Or.inr (mem_map.mpr ⟨(-z).toNat, mem_Icc.mpr hzL, he⟩))
    · intro hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨n, hn, rfl⟩ := mem_map.mp hz
        have hn' := mem_range.mp hn
        change (n : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ)
        exact mem_Icc.mpr (by omega)
      · obtain ⟨n, hn, rfl⟩ := mem_map.mp hz
        have hn' := mem_Icc.mp hn
        change -(n : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ)
        exact mem_Icc.mpr (by omega)
  have hdisjoint : Disjoint P N := by
    apply disjoint_left.mpr
    intro z hp hn
    obtain ⟨p, _, hp'⟩ := mem_map.mp hp
    obtain ⟨n, hn', hn''⟩ := mem_map.mp hn
    have hlo := (mem_Icc.mp hn').1
    have he : (p : ℤ) = -(n : ℤ) := hp'.trans hn''.symm
    omega
  let U := ∑ b ∈ S, ∑ j ∈ range (L+1), ‖F b (j : ℤ)‖
  let V := ∑ b ∈ S, ∑ j ∈ Icc (1 : ℕ) L, ‖F b (-(j : ℤ))‖
  have hbnd : (∑ b ∈ S, ‖∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), F b ℓ‖) ≤ U+V := by
    calc
      _ ≤ ∑ b ∈ S, ∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), ‖F b ℓ‖ :=
        sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ = _ := by
        simp only [hsplit, sum_union hdisjoint, P, N, sum_map, sum_add_distrib] <;> rfl
  exact (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hbnd 2).trans
    (by
      change (U+V)^2 ≤ 2*(U^2+V^2)
      nlinarith only [sq_nonneg (U-V)])
theorem squarefree_threePow_primeFactors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), Squarefree r →
      (3 : ℝ)^r.primeFactors.card ≤ C*(r : ℝ)^ε := by
  classical
  let Y := ⌈(3 : ℝ)^(1/ε)⌉₊
  let f (a : ℕ) : ℝ := if a ≤ Y then 3 else 1
  have hY : (3 : ℝ)^(1/ε) ≤ (Y : ℝ) := Nat.le_ceil _
  refine ⟨(3 : ℝ)^(Y+1), by positivity, ?_⟩
  intro r hr
  have hfactor (p : ℕ) (hp : p ∈ r.primeFactors) : (3 : ℝ) ≤ f p*(p : ℝ)^ε := by
    by_cases hy : p ≤ Y
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.succ_le_iff.mpr (Nat.prime_of_mem_primeFactors hp).pos
      have hpow : (1 : ℝ) ≤ (p : ℝ)^ε := Real.one_le_rpow hp1 hε.le
      simp only [f, if_pos hy]
      linarith
    · have hpY : (Y : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hy))
      have hbase : 0 ≤ (3 : ℝ)^(1/ε) := Real.rpow_nonneg (by norm_num) _
      have hpow := Real.rpow_le_rpow hbase (hY.trans hpY) hε.le
      have he : (1/ε)*ε = 1 := by field_simp [hε.ne']
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), he, Real.rpow_one] at hpow
      simpa only [f, if_neg hy, one_mul] using hpow
  have hcard :
      (r.primeFactors.filter fun p => p ≤ Y).card ≤ Y+1 := by
    rw [← card_range (Y+1)]
    exact card_le_card (fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2))
  have hsmall : (∏ p ∈ r.primeFactors, f p) ≤ (3 : ℝ)^(Y+1) := by
    dsimp only [f]
    rw [prod_ite]
    simp only [prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hcard
  have hprod : (∏ p ∈ r.primeFactors, (p : ℝ)^ε) = (r : ℝ)^ε := by
    have h : (∏ p ∈ r.primeFactors, (p : ℝ)) = (r : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _, h]
  calc
    _ = ∏ _ ∈ r.primeFactors, (3 : ℝ) := by rw [prod_const]
    _ ≤ ∏ p ∈ r.primeFactors, f p*(p : ℝ)^ε :=
      prod_le_prod (fun _ _ => by norm_num) hfactor
    _ = (∏ p ∈ r.primeFactors, f p) * (∏ p ∈ r.primeFactors, (p : ℝ)^ε) :=
      prod_mul_distrib
    _ ≤ _ := by
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (Nat.cast_nonneg _) _)
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionSigned -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem mixedOffDiagonalTruncation_sum_sq_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) [NeZero r] (hs : Squarefree r)
      (B : Finset (ℕ × ℕ)) (X L : ℕ)
      [∀ b : ↥B, NeZero (r*b.val.1)]
      [∀ b : ↥B, NeZero (r*b.val.2)]
      [∀ b : ↥B, NeZero (r*(b.val.1*b.val.2))]
      (hbox : ∀ b ∈ B, b.1 ≤ X ∧ b.2 ≤ X)
      (hlo : ∀ b ∈ B, (X : ℝ)/2 ≤ (b.1 : ℝ) ∧ (X : ℝ)/2 ≤ (b.2 : ℝ))
      (hprime : ∀ b ∈ B, b.1.Prime ∧ b.2.Prime ∧ b.1.Coprime b.2)
      (hc : ∀ b ∈ B, b.1.Coprime r ∧ b.2.Coprime r)
      (hX : r ≤ X) (hL : r ≤ L) (H J : ℝ), 0 < H →
      H*(L : ℝ) ≤ J*(r : ℝ)*(X : ℝ)^2 →
      ∀ (N D m₁ m₂ : ℤ)
        (N₀ : CompletionIntegerUnit r N) (D₀ : CompletionIntegerUnit r D)
        (M₁₀ : CompletionIntegerUnit r m₁) (M₂₀ : CompletionIntegerUnit r m₂)
        (N₁ : ∀ b : ↥B, CompletionIntegerUnit (r*b.val.1) N)
        (D₁ : ∀ b : ↥B, CompletionIntegerUnit (r*b.val.1) D)
        (N₂ : ∀ b : ↥B, CompletionIntegerUnit (r*b.val.2) N)
        (D₂ : ∀ b : ↥B, CompletionIntegerUnit (r*b.val.2) D)
        (M₁ : ∀ b : ↥B, CompletionIntegerUnit (r*b.val.1) m₁)
        (M₂ : ∀ b : ↥B, CompletionIntegerUnit (r*b.val.2) m₂),
      (∑ b ∈ B.attach,
        ‖mixedDyadicTruncation H L ((N₁ b).1/(D₁ b).1/(M₁ b).1)
          ((N₂ b).1/(D₂ b).1/(M₂ b).1)‖)^2 ≤
        256*(C*J)^2*(X : ℝ)^6*(r : ℝ)*3^r.primeFactors.card := by
  classical
  obtain ⟨C, hC, hCbound⟩ := mixedOffDiagonalCompletion_sum_sq_le
  refine ⟨C, hC, ?_⟩
  intro r _ hr B X L _ _ _ hbox hlo hprime hc hX hL H J hH hcut N D m₁ m₂
      N₀ D₀ M₁₀ M₂₀ N₁ D₁ N₂ D₂ M₁ M₂
  let F (b : ↥B) (ℓ : ℤ) :=
    dyadicCompletionWeight (H/((r*(b.val.1*b.val.2) : ℕ) : ℝ)) ℓ *
      periodicCompletionKernel
        (mixedPeriodicWeight ((N₁ b).1/(D₁ b).1/(M₁ b).1)
          ((N₂ b).1/(D₂ b).1/(M₂ b).1)) ℓ
  let A := 64*(C*J)^2*(X : ℝ)^6*(r : ℝ)*3^r.primeFactors.card
  have hsign (negative : Bool) (I : Finset ℕ) (hI : ∀ n ∈ I, n ≤ L) :
      (∑ b ∈ B.attach, ∑ n ∈ I, ‖F b (completionSignedFrequency negative n)‖)^2 ≤ A := by
    let e : (↥B × ℕ) ↪ (ℕ × ℕ × ℕ) :=
      ⟨fun y => (y.1.val.1, y.1.val.2, y.2), by
        intro y₁ y₂ he
        rcases Prod.mk.inj he with ⟨h₁, h⟩
        rcases Prod.mk.inj h with ⟨h₂, h₃⟩
        exact Prod.ext (Subtype.ext (Prod.ext h₁ h₂)) h₃⟩
    let S := (B.attach.product I).map e
    have hpair (z : ℕ × ℕ × ℕ) (hz : z ∈ S) : (z.1,z.2.1) ∈ B := by
      obtain ⟨y, _, rfl⟩ := mem_map.mp hz
      exact y.1.property
    have hfrequency (z : ℕ × ℕ × ℕ) (hz : z ∈ S) : z.2.2 ≤ L := by
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      exact hI y.2 (mem_product.mp hy).2
    let pair (z : ↥S) : ↥B := ⟨(z.val.1,z.val.2.1), hpair z.val z.property⟩
    letI : ∀ z : ↥S, NeZero (r*z.val.1) := fun z =>
      inferInstanceAs (NeZero (r*(pair z).val.1))
    letI : ∀ z : ↥S, NeZero (r*z.val.2.1) := fun z =>
      inferInstanceAs (NeZero (r*(pair z).val.2))
    letI : ∀ z : ↥S, NeZero (r*(z.val.1*z.val.2.1)) := fun z =>
      inferInstanceAs (NeZero (r*((pair z).val.1*(pair z).val.2)))
    have hEq :
        (∑ b ∈ B.attach, ∑ n ∈ I, ‖F b (completionSignedFrequency negative n)‖) =
          ∑ z ∈ S.attach, ‖F (pair z) (completionSignedFrequency negative z.val.2.2)‖ := by
      calc
        _ = ∑ y ∈ B.attach.product I, ‖F y.1 (completionSignedFrequency negative y.2)‖ :=
          (sum_product' B.attach I (fun b n => ‖F b (completionSignedFrequency negative n)‖)).symm
        _ = _ := by
          apply sum_bij (fun y hy => (⟨e y, mem_map.mpr ⟨y,hy,rfl⟩⟩ : ↥S))
          · intro y hy
            exact mem_attach _ _
          · intro y₁ _ y₂ _ he
            exact e.injective (congrArg Subtype.val he)
          · intro z _
            obtain ⟨y,hy,he⟩ := mem_map.mp z.property
            exact ⟨y,hy,Subtype.ext he⟩
          · intro y hy
            rfl
    rw [hEq]
    exact hCbound r hr S X L
      (fun z hz => ⟨(hbox _ (hpair z hz)).1, (hbox _ (hpair z hz)).2,
        hfrequency z hz⟩)
      (fun z hz => hlo _ (hpair z hz))
      (fun z hz => hprime _ (hpair z hz))
      (fun z hz => hc _ (hpair z hz))
      hX hL H J hH hcut negative N D m₁ m₂ N₀ D₀ M₁₀ M₂₀
      (fun z => N₁ (pair z)) (fun z => D₁ (pair z))
      (fun z => N₂ (pair z)) (fun z => D₂ (pair z))
      (fun z => M₁ (pair z)) (fun z => M₂ (pair z))
  have hpos := hsign false (range (L+1)) (fun n hn => Nat.lt_succ_iff.mp (mem_range.mp hn))
  have hneg := hsign true (Icc (1 : ℕ) L) (fun n hn => (mem_Icc.mp hn).2)
  simp only [completionSignedFrequency, if_pos rfl, Bool.false_eq_true, if_false] at hpos hneg
  change (∑ b ∈ B.attach, ‖∑ ℓ ∈ Icc (-(L : ℤ)) (L : ℤ), F b ℓ‖)^2 ≤ _
  calc
    _ ≤ 2*((∑ b ∈ B.attach, ∑ n ∈ range (L+1), ‖F b (n : ℤ)‖)^2 +
        (∑ b ∈ B.attach, ∑ n ∈ Icc (1 : ℕ) L, ‖F b (-(n : ℤ))‖)^2) :=
      completedFrequency_symmetric_sum_sq_le B.attach L F
    _ ≤ 2*(A+A) := mul_le_mul_of_nonneg_left (add_le_add hpos hneg) (by norm_num)
    _ = _ := by dsimp only [A]; ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualK4 -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
theorem actualMixedOffDiagonal_sum_norm_le (k : ℕ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (r : ℕ) [NeZero r] (hs : Squarefree r)
      (S : Finset (ℕ × ℕ)) (X : ℕ)
      [∀ z : ↥S, NeZero (r*z.val.1)]
      [∀ z : ↥S, NeZero (r*z.val.2)]
      [∀ z : ↥S, NeZero (r*(z.val.1*z.val.2))]
      (hbox : ∀ z ∈ S, z.1 ≤ X ∧ z.2 ≤ X)
      (hlo : ∀ z ∈ S, (X : ℝ)/2 ≤ (z.1 : ℝ) ∧ (X : ℝ)/2 ≤ (z.2 : ℝ))
      (hprime : ∀ z ∈ S, z.1.Prime ∧ z.2.Prime ∧ z.1.Coprime z.2)
      (hc : ∀ z ∈ S, z.1.Coprime r ∧ z.2.Coprime r)
      (hX : r ≤ X) (H J : ℝ) (hH : 0 < H) (hHmax : H ≤ (X : ℝ)^2) (hJ : 1 ≤ J)
      (N D m₁ m₂ : ℤ)
      (N₀ : CompletionIntegerUnit r N) (D₀ : CompletionIntegerUnit r D)
      (M₁₀ : CompletionIntegerUnit r m₁) (M₂₀ : CompletionIntegerUnit r m₂)
      (N₁ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.1) N)
      (D₁ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.1) D)
      (N₂ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.2) N)
      (D₂ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.2) D)
      (M₁ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.1) m₁)
      (M₂ : ∀ z : ↥S, CompletionIntegerUnit (r*z.val.2) m₂),
    let A (z : ↥S) := (N₁ z).1/(D₁ z).1/(M₁ z).1
    let B (z : ↥S) := (N₂ z).1/(D₂ z).1/(M₂ z).1
    (∑ z ∈ S.attach, ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (unitRankThreeOnNaturals (A z) h * star (unitRankThreeOnNaturals (B z) h))‖) ≤
      C*(J+1)*(X : ℝ)^3*Real.sqrt ((r : ℝ)*3^r.primeFactors.card) +
        (E/(1+J)^k)*((S.card : ℝ)*(r : ℝ)^3*(X : ℝ)^4) := by
  classical
  obtain ⟨C, hC, hFourier⟩ := mixedOffDiagonalTruncation_sum_sq_le
  obtain ⟨E, hE, hTail⟩ := mixedDyadicRemainder_weighted_sum_bound k
  refine ⟨16*C, E, by positivity, hE, ?_⟩
  intro r _ hs S X _ _ _ hbox hlo hprime hc hX H J hH hHmax hJ
    N D m₁ m₂ N₀ D₀ M₁₀ M₂₀ N₁ D₁ N₂ D₂ M₁ M₂
  let A (z : ↥S) := (N₁ z).1/(D₁ z).1/(M₁ z).1
  let B (z : ↥S) := (N₂ z).1/(D₂ z).1/(M₂ z).1
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hX₀ : 0 < (X : ℝ) := Nat.cast_pos.mpr (hr.trans_le hX)
  let L : ℕ := ⌈J*(r : ℝ)*(X : ℝ)^2/H⌉₊
  have hCut : r ≤ L ∧ J*(r : ℝ)*(X : ℝ)^2 ≤ H*L ∧
      H*L ≤ (J+1)*(r : ℝ)*(X : ℝ)^2 :=
    dyadicCompletion_cutoff_ceil r hr hX₀ hH hHmax hJ
  have hSquares : (∑ z ∈ S.attach, ‖mixedDyadicTruncation H L (A z) (B z)‖)^2 ≤
      256*(C*(J+1))^2*(X : ℝ)^6*(r : ℝ)*3^r.primeFactors.card :=
    hFourier r hs S X L hbox hlo hprime hc hX hCut.1 H (J+1) hH hCut.2.2
      N D m₁ m₂ N₀ D₀ M₁₀ M₂₀ N₁ D₁ N₂ D₂ M₁ M₂
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  let V := 16*C*(J+1)*(X : ℝ)^3*Real.sqrt ((r : ℝ)*3^r.primeFactors.card)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hlinear : (∑ z ∈ S.attach, ‖mixedDyadicTruncation H L (A z) (B z)‖) ≤ V := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hV
    refine hSquares.trans_eq ?_
    simp only [V, mul_pow, Real.sq_sqrt (show 0 ≤ (r : ℝ)*3^r.primeFactors.card by positivity)]
    ring
  have hErr :
      (∑ z ∈ S.attach, ‖periodicDyadicRemainder H L (mixedPeriodicWeight (A z) (B z))‖) ≤
        (E/(1+J)^k)*((S.card : ℝ)*(r : ℝ)^3*(X : ℝ)^4) := by
    have Htail := hTail (↥S) S.attach (fun _ => r) (fun z => z.val.1) (fun z => z.val.2)
      A B (fun _ => H) (fun _ => L) (fun _ => 1) J (r : ℝ) (X : ℝ) 1
      hJ₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num)
      (fun z _ => ⟨hH, le_rfl, Nat.cast_le.mpr (hbox _ z.property).1,
        Nat.cast_le.mpr (hbox _ z.property).2, by simp, hCut.2.1⟩)
    simpa only [norm_one, card_attach, mul_one, one_mul] using Htail
  change _ ≤ V + _
  calc
    _ ≤ ∑ z ∈ S.attach, (‖mixedDyadicTruncation H L (A z) (B z)‖ +
        ‖periodicDyadicRemainder H L (mixedPeriodicWeight (A z) (B z))‖) :=
      sum_le_sum (fun z _ => dyadicRankThreePair_norm_le_truncation_add_remainder (A z) (B z) H L)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hlinear hErr
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualOffDiagonalSum -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
theorem actualMixedOffDiagonal_sum_over_boxes_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (I : Type) (S : Finset I) (r : I → ℕ) (m₁ m₂ : I → ℤ) (N D : ℤ)
      (P : ↥S → Finset (ℕ × ℕ)) (R X M : ℕ)
      [∀ i : ↥S, NeZero (r i.val)]
      [∀ (i : ↥S) (b : ↥(P i)), NeZero (r i.val*b.val.1)]
      [∀ (i : ↥S) (b : ↥(P i)), NeZero (r i.val*b.val.2)]
      [∀ (i : ↥S) (b : ↥(P i)), NeZero (r i.val*(b.val.1*b.val.2))]
      (hX₀ : 1 ≤ X) (hR₀ : 1 ≤ R) (hcard : S.card ≤ R*M^2)
      (hr : ∀ i : ↥S, (r i.val ≤ R ∧ r i.val ≤ X ∧ Squarefree (r i.val)))
      (hbox : ∀ (i : ↥S) b, b ∈ P i → b.1 ≤ X ∧ b.2 ≤ X)
      (hlo : ∀ (i : ↥S) b, b ∈ P i → (X : ℝ)/2 ≤ (b.1 : ℝ) ∧ (X : ℝ)/2 ≤ (b.2 : ℝ))
      (hprime : ∀ (i : ↥S) b, b ∈ P i → b.1.Prime ∧ b.2.Prime ∧ b.1.Coprime b.2)
      (hc : ∀ (i : ↥S) b, b ∈ P i → b.1.Coprime (r i.val) ∧ b.2.Coprime (r i.val))
      (H J V : ℝ) (hH : 0 < H) (hHmax : H ≤ (X : ℝ)^2) (hJ : 1 ≤ J) (hV : 0 ≤ V)
      (w : I → ℕ × ℕ → ℂ)
      (hw : ∀ (i : ↥S) b, b ∈ P i → ‖w i.val b‖ ≤ V)
      (N₀ : ∀ i : ↥S, CompletionIntegerUnit (r i.val) N)
      (D₀ : ∀ i : ↥S, CompletionIntegerUnit (r i.val) D)
      (M₁₀ : ∀ i : ↥S, CompletionIntegerUnit (r i.val) (m₁ i.val))
      (M₂₀ : ∀ i : ↥S, CompletionIntegerUnit (r i.val) (m₂ i.val))
      (N₁ : ∀ (i : ↥S) (b : ↥(P i)), CompletionIntegerUnit (r i.val*b.val.1) N)
      (D₁ : ∀ (i : ↥S) (b : ↥(P i)), CompletionIntegerUnit (r i.val*b.val.1) D)
      (N₂ : ∀ (i : ↥S) (b : ↥(P i)), CompletionIntegerUnit (r i.val*b.val.2) N)
      (D₂ : ∀ (i : ↥S) (b : ↥(P i)), CompletionIntegerUnit (r i.val*b.val.2) D)
      (M₁ : ∀ (i : ↥S) (b : ↥(P i)), CompletionIntegerUnit (r i.val*b.val.1) (m₁ i.val))
      (M₂ : ∀ (i : ↥S) (b : ↥(P i)), CompletionIntegerUnit (r i.val*b.val.2) (m₂ i.val)),
    let A (i : ↥S) (b : ↥(P i)) := (N₁ i b).1/(D₁ i b).1/(M₁ i b).1
    let B (i : ↥S) (b : ↥(P i)) := (N₂ i b).1/(D₂ i b).1/(M₂ i b).1
    (∑ i ∈ S.attach, ∑ b ∈ (P i).attach, ‖w i.val b.val‖ *
      ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
        (unitRankThreeOnNaturals (A i b) h * star (unitRankThreeOnNaturals (B i b) h))‖) ≤
      C*(J+1)*V*(X : ℝ)^3*(R : ℝ)^(3/2+ε)*(M : ℝ)^2 +
        (E/(1+J)^k)*V*(R : ℝ)^4*(X : ℝ)^6*(M : ℝ)^2 := by
  classical
  obtain ⟨C, E, hC, hE, hSpatial⟩ := actualMixedOffDiagonal_sum_norm_le k
  obtain ⟨K, hK, hPower⟩ := squarefree_threePow_primeFactors_card_le_rpow
    (show 0 < 2*ε by positivity)
  refine ⟨C*Real.sqrt K, 4*E, by positivity, by positivity, ?_⟩
  intro I S r m₁ m₂ N D P R X M _ _ _ _ hX₀ hR₀ hcard hr hbox hlo hprime hc H J V
    hH hHmax hJ hV w hw N₀ D₀ M₁₀ M₂₀ N₁ D₁ N₂ D₂ M₁ M₂
  let A (i : ↥S) (b : ↥(P i)) := (N₁ i b).1/(D₁ i b).1/(M₁ i b).1
  let B (i : ↥S) (b : ↥(P i)) := (N₂ i b).1/(D₂ i b).1/(M₂ i b).1
  let F (i : ↥S) (b : ↥(P i)) :=
    ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (unitRankThreeOnNaturals (A i b) h * star (unitRankThreeOnNaturals (B i b) h))‖
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hR₀)
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hPairCard (i : ↥S) : ((P i).card : ℝ) ≤ 4*(X : ℝ)^2 := by
    have hsubset : P i ⊆ range (X+1) ×ˢ range (X+1) := by
      intro p hp
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbox i p hp).1),
        mem_range.mpr (Nat.lt_succ_of_le (hbox i p hp).2)⟩
    have hcard : (P i).card ≤ (X+1)^2 := by
      simpa only [card_product, card_range, pow_two] using card_le_card hsubset
    have hreal : ((P i).card : ℝ) ≤ ((X : ℝ)+1)^2 := by exact_mod_cast hcard
    have hX₁ : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX₀
    calc
      _ ≤ ((X : ℝ)+1)^2 := hreal
      _ ≤ (2*(X : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hroot (i : ↥S) : Real.sqrt ((r i.val : ℝ)*3^(r i.val).primeFactors.card) ≤
      Real.sqrt K*(R : ℝ)^(1/2+ε) := by
    have hri : 0 < (r i.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hriR : (r i.val : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (hr i).1
    have hpow {x : ℝ} (hx : 0 < x) : x*x^(2*ε) = x^(1+2*ε) := by
      rw [Real.rpow_add hx, Real.rpow_one]
    have hsqr : ((R : ℝ)^(1/2+ε))^2 = (R : ℝ)^(1+2*ε) := by
      rw [pow_two, ← Real.rpow_add hR]
      congr 1
      ring
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hK.le, hsqr]
    calc
      _ ≤ (r i.val : ℝ)*(K*(r i.val : ℝ)^(2*ε)) :=
        mul_le_mul_of_nonneg_left (hPower _ (hr i).2.2) hri.le
      _ = K*((r i.val : ℝ)*(r i.val : ℝ)^(2*ε)) := by ring
      _ ≤ _ := by
        rw [hpow hri]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hri.le hriR (by positivity)) hK.le
  let U := C*(J+1)*(X : ℝ)^3*Real.sqrt K*(R : ℝ)^(1/2+ε)
  let Z := (E/(1+J)^k)*(4*(R : ℝ)^3*(X : ℝ)^6)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hInner (i : ↥S) : (∑ b ∈ (P i).attach, F i b) ≤ U+Z := by
    have hBound := hSpatial (r i.val) (hr i).2.2 (P i) X (hbox i) (hlo i) (hprime i) (hc i)
      (hr i).2.1 H J hH hHmax hJ N D (m₁ i.val) (m₂ i.val) (N₀ i) (D₀ i) (M₁₀ i) (M₂₀ i)
      (N₁ i) (D₁ i) (N₂ i) (D₂ i) (M₁ i) (M₂ i)
    have hTailMass : ((P i).card : ℝ)*(r i.val : ℝ)^3*(X : ℝ)^4 ≤
        4*(R : ℝ)^3*(X : ℝ)^6 := by
      have hrR : (r i.val : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (hr i).1
      calc
        _ ≤ (4*(X : ℝ)^2)*(R : ℝ)^3*(X : ℝ)^4 := mul_le_mul_of_nonneg_right
          (mul_le_mul (hPairCard i) (pow_le_pow_left₀ (Nat.cast_nonneg _) hrR 3)
            (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    refine hBound.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hTailMass (by positivity)))
    dsimp only [U]
    rw [mul_assoc (C*(J+1)*(X : ℝ)^3)]
    exact mul_le_mul_of_nonneg_left (hroot i) (by positivity)
  have hWeight (i : ↥S) : (∑ b ∈ (P i).attach, ‖w i.val b.val‖ * F i b) ≤ V*(U+Z) := by
    calc
      _ ≤ ∑ b ∈ (P i).attach, V*F i b :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hw i b.val b.property) (norm_nonneg _)
      _ = V*(∑ b ∈ (P i).attach, F i b) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hInner i) hV
  have hcount : (S.card : ℝ) ≤ (R : ℝ)*(M : ℝ)^2 := by exact_mod_cast hcard
  have hpowR : (R : ℝ)*(R : ℝ)^(1/2+ε) = (R : ℝ)^(3/2+ε) := by
    rw [show (3/2+ε : ℝ) = 1+(1/2+ε) by ring, Real.rpow_add hR 1 (1/2+ε), Real.rpow_one]
  change (∑ i ∈ S.attach, ∑ b ∈ (P i).attach, ‖w i.val b.val‖*F i b) ≤ _
  calc
    _ ≤ ∑ _i ∈ S.attach, V*(U+Z) := sum_le_sum fun i _ => hWeight i
    _ = (S.card : ℝ)*(V*(U+Z)) := by simp only [sum_const, card_attach, nsmul_eq_mul]
    _ ≤ (R : ℝ)*(M : ℝ)^2*(V*(U+Z)) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg hV (add_nonneg hU hZ))
    _ = _ := by
      dsimp only [U, Z]
      rw [← hpowR]
      simp only [div_eq_mul_inv]
      ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualPairAssembly -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
def actualMarkedAdmissible (N D : ℤ) (r q m : ℕ) : Prop :=
  q.Coprime r ∧ m.Coprime (r*q) ∧
    IsUnit (N : ZMod (r*q)) ∧ IsUnit (D : ZMod (r*q))
def actualMarkedWeight (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ) (r q m : ℕ) : ℂ := by
  classical
  exact if actualMarkedAdmissible N D r q m then w r q m else 0
private def actualShortIntegerUnit {n m : ℕ} (hm : m.Coprime n) :
    CompletionIntegerUnit n (m : ℤ) :=
  ⟨ZMod.unitOfCoprime m hm, by rw [Int.cast_natCast, ZMod.coe_unitOfCoprime]⟩
def actualMarkedMultiplier (N D : ℤ) (r q m : ℕ) : (ZMod (r*q))ˣ := by
  classical
  exact if ha : actualMarkedAdmissible N D r q m then
    (CompletionIntegerUnit.ofIsUnit ha.2.2.1).1 /
      (CompletionIntegerUnit.ofIsUnit ha.2.2.2).1 / (actualShortIntegerUnit ha.2.1).1
    else 1
theorem actualMarkedMultiplier_of_admissible {N D : ℤ} {r q m : ℕ}
    (h : actualMarkedAdmissible N D r q m)
    (N₁ : CompletionIntegerUnit (r*q) N) (D₁ : CompletionIntegerUnit (r*q) D)
    (M₁ : CompletionIntegerUnit (r*q) (m : ℤ)) :
    actualMarkedMultiplier N D r q m = N₁.1/D₁.1/M₁.1 := by
  have hN : (CompletionIntegerUnit.ofIsUnit h.2.2.1).1 = N₁.1 :=
    Units.ext ((CompletionIntegerUnit.ofIsUnit h.2.2.1).2.trans N₁.2.symm)
  have hD : (CompletionIntegerUnit.ofIsUnit h.2.2.2).1 = D₁.1 :=
    Units.ext ((CompletionIntegerUnit.ofIsUnit h.2.2.2).2.trans D₁.2.symm)
  have hM : (actualShortIntegerUnit h.2.1).1 = M₁.1 :=
    Units.ext ((actualShortIntegerUnit h.2.1).2.trans M₁.2.symm)
  simp only [actualMarkedMultiplier, dif_pos h, hN, hD, hM]
def actualMarkedRankThree (N D : ℤ) (r q m h : ℕ) : ℂ :=
  if hrq : r*q ≠ 0 then
    @unitRankThreeOnNaturals (r*q) ⟨hrq⟩ (actualMarkedMultiplier N D r q m) h
  else 0
theorem actualMarkedRankThree_eq (N D : ℤ) (r q m h : ℕ) [NeZero (r*q)] :
    actualMarkedRankThree N D r q m h =
      unitRankThreeOnNaturals (actualMarkedMultiplier N D r q m) h := by
  rw [actualMarkedRankThree, dif_pos (NeZero.ne (r*q))]
private def actualMarkedPairWeight (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (i : ℕ × ℕ × ℕ) (b : ℕ × ℕ) : ℂ :=
  actualMarkedWeight N D w i.1 b.1 i.2.1 * actualMarkedWeight N D w i.1 b.2 i.2.2
private def actualMarkedPairSummand (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (H : ℝ) (i : ℕ × ℕ × ℕ) (b : ℕ × ℕ) : ℝ :=
  ‖actualMarkedPairWeight N D w i b‖ *
    ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
      (actualMarkedRankThree N D i.1 b.1 i.2.1 h *
        star (actualMarkedRankThree N D i.1 b.2 i.2.2 h))‖
def actualMarkedPairMass (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (H : ℝ) (R Q M : Finset ℕ) : ℝ :=
  ∑ r ∈ R, ∑ a ∈ Q ×ˢ M, ∑ b ∈ Q ×ˢ M,
    actualMarkedPairSummand N D w H (r, a.2, b.2) (a.1, b.1)
private theorem actualMarkedWeight_norm_le {N D : ℤ} {w : ℕ → ℕ → ℕ → ℂ}
    {r q m : ℕ} {W : ℝ} (hW : 0 ≤ W) (hw : ‖w r q m‖ ≤ W) :
    ‖actualMarkedWeight N D w r q m‖ ≤ W := by
  by_cases ha : actualMarkedAdmissible N D r q m
  · simpa only [actualMarkedWeight, if_pos ha] using hw
  · simpa only [actualMarkedWeight, if_neg ha, norm_zero] using hW
private theorem actualMarkedPairWeight_norm_le {N D : ℤ} {w : ℕ → ℕ → ℕ → ℂ}
    {i : ℕ × ℕ × ℕ} {b : ℕ × ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hw₁ : ‖w i.1 b.1 i.2.1‖ ≤ W) (hw₂ : ‖w i.1 b.2 i.2.2‖ ≤ W) :
    ‖actualMarkedPairWeight N D w i b‖ ≤ W^2 := by
  rw [actualMarkedPairWeight, norm_mul, pow_two]
  exact mul_le_mul (actualMarkedWeight_norm_le hW hw₁) (actualMarkedWeight_norm_le hW hw₂)
    (norm_nonneg _) hW
private theorem actualMarkedPairMass_reindex (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
    (H : ℝ) (R Q M : Finset ℕ) :
    actualMarkedPairMass N D w H R Q M =
    ∑ i ∈ R ×ˢ (M ×ˢ M), ∑ b ∈ Q ×ˢ Q, actualMarkedPairSummand N D w H i b := by
  unfold actualMarkedPairMass
  simp only [sum_product]
  apply sum_congr rfl
  intro r _
  let F (q m q' m' : ℕ) := actualMarkedPairSummand N D w H (r, m, m') (q, q')
  change (∑ q ∈ Q, ∑ m ∈ M, ∑ q' ∈ Q, ∑ m' ∈ M, F q m q' m') =
    ∑ m ∈ M, ∑ m' ∈ M, ∑ q ∈ Q, ∑ q' ∈ Q, F q m q' m'
  calc
    _ = ∑ m ∈ M, ∑ q ∈ Q, ∑ q' ∈ Q, ∑ m' ∈ M, F q m q' m' := sum_comm
    _ = ∑ m ∈ M, ∑ q ∈ Q, ∑ m' ∈ M, ∑ q' ∈ Q, F q m q' m' :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm
private theorem actualMarkedPairSummand_zero_left {N D : ℤ} {w : ℕ → ℕ → ℕ → ℂ}
    {H : ℝ} {i : ℕ × ℕ × ℕ} {b : ℕ × ℕ}
    (ha : ¬actualMarkedAdmissible N D i.1 b.1 i.2.1) :
    actualMarkedPairSummand N D w H i b = 0 := by
  simp [actualMarkedPairSummand, actualMarkedPairWeight, actualMarkedWeight, ha]
private theorem actualMarkedPairSummand_zero_right {N D : ℤ} {w : ℕ → ℕ → ℕ → ℂ}
    {H : ℝ} {i : ℕ × ℕ × ℕ} {b : ℕ × ℕ}
    (ha : ¬actualMarkedAdmissible N D i.1 b.2 i.2.2) :
    actualMarkedPairSummand N D w H i b = 0 := by
  simp [actualMarkedPairSummand, actualMarkedPairWeight, actualMarkedWeight, ha]
theorem actualMarkedPairMass_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (R Q M : Finset ℕ) (R₀ X M₀ : ℕ) (hR₀ : 1 ≤ R₀) (hX : 1 ≤ X)
      (hRcard : R.card ≤ R₀) (hMcard : M.card ≤ M₀)
      (hr : ∀ r ∈ R, 0 < r ∧ r ≤ R₀ ∧ r ≤ X ∧ Squarefree r)
      (hq : ∀ q ∈ Q, q.Prime ∧ q ≤ X ∧ (X : ℝ)/2 ≤ (q : ℝ))
      (H J W : ℝ) (hH : 0 < H) (hHmax : H ≤ (X : ℝ)^2)
      (hJ : 1 ≤ J) (hW : 0 ≤ W)
      (N D : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
      (hw : ∀ r ∈ R, ∀ q ∈ Q, ∀ m ∈ M, ‖w r q m‖ ≤ W),
    actualMarkedPairMass N D w H R Q M ≤
      C*(J+1)*W^2*(X : ℝ)^3*(R₀ : ℝ)^(3/2+ε)*(M₀ : ℝ)^2 +
        (E/(1+J)^k)*W^2*(R₀ : ℝ)^4*(X : ℝ)^6*(M₀ : ℝ)^2 +
        (R₀ : ℝ)*(X : ℝ)*(M₀ : ℝ)^2*W^2*((⌈3*H⌉₊ : ℝ) + (R₀ : ℝ)*X) := by
  classical
  obtain ⟨C, E, hC, hE, hOff⟩ := actualMixedOffDiagonal_sum_over_boxes_le k hε
  refine ⟨C, E, hC, hE, ?_⟩
  intro R Q M R₀ X M₀ hR₀ hX hRcard hMcard hr hq H J W hH hHmax hJ hW N D w hw
  let F := actualMarkedPairSummand N D w H
  let S₀ := R ×ˢ (M ×ˢ M)
  let P₀ (i : ℕ × ℕ × ℕ) :=
    (Q ×ˢ Q).filter fun b => b.1 ≠ b.2 ∧
      actualMarkedAdmissible N D i.1 b.1 i.2.1 ∧
      actualMarkedAdmissible N D i.1 b.2 i.2.2
  let S := S₀.filter fun i => (P₀ i).Nonempty
  let P (i : ↥S) := P₀ i.val
  have hS₀ {i : ℕ × ℕ × ℕ} (hi : i ∈ S₀) : i.1 ∈ R ∧ i.2.1 ∈ M ∧ i.2.2 ∈ M := by
    obtain ⟨hr', hm⟩ := mem_product.mp hi
    exact ⟨hr', mem_product.mp hm⟩
  have hS (i : ↥S) : i.val.1 ∈ R ∧ i.val.2.1 ∈ M ∧ i.val.2.2 ∈ M :=
    hS₀ (mem_filter.mp i.property).1
  have hS₀card : S₀.card ≤ R₀*M₀^2 := by
    simpa only [S₀, card_product, pow_two] using
      Nat.mul_le_mul hRcard (Nat.mul_le_mul hMcard hMcard)
  have hScard : S.card ≤ R₀*M₀^2 :=
    (card_le_card (filter_subset _ _)).trans hS₀card
  have hQcard : Q.card ≤ X := by
    have hsub : Q ⊆ Ioc 0 X := fun q hq' =>
      mem_Ioc.mpr ⟨(hq q hq').1.pos, (hq q hq').2.1⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
  have hP (i : ↥S) {b : ℕ × ℕ} (hb : b ∈ P i) :
      b.1 ∈ Q ∧ b.2 ∈ Q ∧ b.1 ≠ b.2 ∧
      actualMarkedAdmissible N D i.val.1 b.1 i.val.2.1 ∧
      actualMarkedAdmissible N D i.val.1 b.2 i.val.2.2 := by
    have hp := mem_filter.mp hb
    have hq' := mem_product.mp hp.1
    exact ⟨hq'.1, hq'.2, hp.2⟩
  have hLeft (i : ↥S) (b : ↥(P i)) :
      actualMarkedAdmissible N D i.val.1 b.val.1 i.val.2.1 :=
    (hP i b.property).2.2.2.1
  have hRight (i : ↥S) (b : ↥(P i)) :
      actualMarkedAdmissible N D i.val.1 b.val.2 i.val.2.2 :=
    (hP i b.property).2.2.2.2
  have hq₁ (i : ↥S) (b : ↥(P i)) : b.val.1.Prime := (hq _ (hP i b.property).1).1
  have hq₂ (i : ↥S) (b : ↥(P i)) : b.val.2.Prime := (hq _ (hP i b.property).2.1).1
  letI : ∀ i : ↥S, NeZero i.val.1 := fun i => ⟨(hr _ (hS i).1).1.ne'⟩
  letI : ∀ (i : ↥S) (b : ↥(P i)), NeZero (i.val.1*b.val.1) :=
    fun i b => ⟨Nat.mul_ne_zero (NeZero.ne _) (hq₁ i b).ne_zero⟩
  letI : ∀ (i : ↥S) (b : ↥(P i)), NeZero (i.val.1*b.val.2) :=
    fun i b => ⟨Nat.mul_ne_zero (NeZero.ne _) (hq₂ i b).ne_zero⟩
  letI : ∀ (i : ↥S) (b : ↥(P i)), NeZero (i.val.1*(b.val.1*b.val.2)) :=
    fun i b => ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.mul_ne_zero (hq₁ i b).ne_zero (hq₂ i b).ne_zero)⟩
  let N₁ (i : ↥S) (b : ↥(P i)) : CompletionIntegerUnit (i.val.1*b.val.1) N :=
    CompletionIntegerUnit.ofIsUnit (hLeft i b).2.2.1
  let D₁ (i : ↥S) (b : ↥(P i)) : CompletionIntegerUnit (i.val.1*b.val.1) D :=
    CompletionIntegerUnit.ofIsUnit (hLeft i b).2.2.2
  let N₂ (i : ↥S) (b : ↥(P i)) : CompletionIntegerUnit (i.val.1*b.val.2) N :=
    CompletionIntegerUnit.ofIsUnit (hRight i b).2.2.1
  let D₂ (i : ↥S) (b : ↥(P i)) : CompletionIntegerUnit (i.val.1*b.val.2) D :=
    CompletionIntegerUnit.ofIsUnit (hRight i b).2.2.2
  let M₁ (i : ↥S) (b : ↥(P i)) : CompletionIntegerUnit (i.val.1*b.val.1) (i.val.2.1 : ℤ) :=
    actualShortIntegerUnit (hLeft i b).2.1
  let M₂ (i : ↥S) (b : ↥(P i)) : CompletionIntegerUnit (i.val.1*b.val.2) (i.val.2.2 : ℤ) :=
    actualShortIntegerUnit (hRight i b).2.1
  let pick (i : ↥S) : ↥(P i) := by
    have hp : (P i).Nonempty := (mem_filter.mp i.property).2
    exact ⟨hp.choose, hp.choose_spec⟩
  let N₀ (i : ↥S) : CompletionIntegerUnit i.val.1 N :=
    (N₁ i (pick i)).reduce (hLeft i (pick i)).1.symm
  let D₀ (i : ↥S) : CompletionIntegerUnit i.val.1 D :=
    (D₁ i (pick i)).reduce (hLeft i (pick i)).1.symm
  let M₁₀ (i : ↥S) : CompletionIntegerUnit i.val.1 (i.val.2.1 : ℤ) :=
    (M₁ i (pick i)).reduce (hLeft i (pick i)).1.symm
  let M₂₀ (i : ↥S) : CompletionIntegerUnit i.val.1 (i.val.2.2 : ℤ) :=
    (M₂ i (pick i)).reduce (hRight i (pick i)).1.symm
  let A (i : ↥S) (b : ↥(P i)) := (N₁ i b).1/(D₁ i b).1/(M₁ i b).1
  let B (i : ↥S) (b : ↥(P i)) := (N₂ i b).1/(D₂ i b).1/(M₂ i b).1
  have hF (i : ↥S) (b : ↥(P i)) :
      F i.val b.val = ‖actualMarkedPairWeight N D w i.val b.val‖ *
        ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
          (unitRankThreeOnNaturals (A i b) h * star (unitRankThreeOnNaturals (B i b) h))‖ := by
    dsimp only [F, actualMarkedPairSummand, A, B]
    simp only [actualMarkedRankThree_eq,
      actualMarkedMultiplier_of_admissible (hLeft i b) (N₁ i b) (D₁ i b) (M₁ i b),
      actualMarkedMultiplier_of_admissible (hRight i b) (N₂ i b) (D₂ i b) (M₂ i b)]
  have hOff' := hOff (ℕ × ℕ × ℕ) S Prod.fst (fun i => (i.2.1 : ℤ)) (fun i => (i.2.2 : ℤ))
    N D P R₀ X M₀ hX hR₀ hScard (fun i => (hr _ (hS i).1).2)
    (fun i b hb => ⟨(hq _ (hP i hb).1).2.1, (hq _ (hP i hb).2.1).2.1⟩)
    (fun i b hb => ⟨(hq _ (hP i hb).1).2.2, (hq _ (hP i hb).2.1).2.2⟩)
    (fun i b hb => ⟨hq₁ i ⟨b, hb⟩, hq₂ i ⟨b, hb⟩,
      (Nat.coprime_primes (hq₁ i ⟨b, hb⟩) (hq₂ i ⟨b, hb⟩)).2 (hP i hb).2.2.1⟩)
    (fun i b hb => ⟨(hLeft i ⟨b, hb⟩).1, (hRight i ⟨b, hb⟩).1⟩)
    H J (W^2) hH hHmax hJ (sq_nonneg _) (actualMarkedPairWeight N D w)
    (fun i b hb => actualMarkedPairWeight_norm_le hW (hw _ (hS i).1 _ (hP i hb).1 _ (hS i).2.1)
      (hw _ (hS i).1 _ (hP i hb).2.1 _ (hS i).2.2))
    N₀ D₀ M₁₀ M₂₀ N₁ D₁ N₂ D₂ M₁ M₂
  have hOffBound : (∑ i ∈ S, ∑ b ∈ P₀ i, F i b) ≤
      C*(J+1)*W^2*(X : ℝ)^3*(R₀ : ℝ)^(3/2+ε)*(M₀ : ℝ)^2 +
        (E/(1+J)^k)*W^2*(R₀ : ℝ)^4*(X : ℝ)^6*(M₀ : ℝ)^2 := by
    calc
      _ = ∑ i ∈ S.attach, ∑ b ∈ P₀ i.val, F i.val b :=
        (Finset.sum_attach S (fun i => ∑ b ∈ P₀ i, F i b)).symm
      _ = ∑ i ∈ S.attach, ∑ b ∈ (P i).attach, F i.val b.val :=
        sum_congr rfl fun i _ => (Finset.sum_attach (P i) (F i.val)).symm
      _ = ∑ i ∈ S.attach, ∑ b ∈ (P i).attach, ‖actualMarkedPairWeight N D w i.val b.val‖ *
          ‖∑ h ∈ dyadicCutoffNatSupport H, (scaledDyadicCutoff H h : ℂ) *
            (unitRankThreeOnNaturals (A i b) h * star (unitRankThreeOnNaturals (B i b) h))‖ :=
        sum_congr rfl fun i _ => sum_congr rfl fun b _ => hF i b
      _ ≤ _ := hOff'
  have hOffSupport :
      (∑ i ∈ S₀, ∑ b ∈ Q ×ˢ Q, if b.1 ≠ b.2 then F i b else 0) =
        ∑ i ∈ S, ∑ b ∈ P₀ i, F i b := by
    calc
      _ = ∑ i ∈ S₀, ∑ b ∈ P₀ i, F i b := by
        apply sum_congr rfl
        intro i _
        simp only [P₀, sum_filter]
        apply sum_congr rfl
        intro b _
        by_cases hd : b.1 = b.2
        · simp [hd]
        by_cases h₁ : actualMarkedAdmissible N D i.1 b.1 i.2.1
        · by_cases h₂ : actualMarkedAdmissible N D i.1 b.2 i.2.2
          · simp [hd, h₁, h₂]
          · simp [hd, h₁, h₂, show F i b = 0 from actualMarkedPairSummand_zero_right h₂]
        · simp [hd, h₁, show F i b = 0 from actualMarkedPairSummand_zero_left h₁]
      _ = _ := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        have hi' : P₀ i = ∅ := by
          simpa only [S, mem_filter, ‹i ∈ S₀›, true_and, not_nonempty_iff_eq_empty] using hi
        simp only [hi', sum_empty]
  have hDiagSplit (i : ℕ × ℕ × ℕ) :
      (∑ b ∈ Q ×ˢ Q, F i b) =
        (∑ b ∈ Q ×ˢ Q, if b.1 ≠ b.2 then F i b else 0) + ∑ q ∈ Q, F i (q,q) := by
    simp only [sum_product, ← sum_add_distrib]
    apply sum_congr rfl
    intro q hq'
    have hfilter : Q.filter (fun p => q ≠ p) = Q.erase q := by
      ext p
      simp only [mem_filter, mem_erase, ne_comm, and_comm]
    rw [← sum_filter, hfilter]
    exact (sum_erase_add Q (fun p => F i (q,p)) hq').symm
  let Z := W^2*((⌈3*H⌉₊ : ℝ) + (R₀ : ℝ)*X)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hDiagTerm (i : ℕ × ℕ × ℕ) (hi : i ∈ S₀) (q : ℕ) (hq' : q ∈ Q) :
      F i (q,q) ≤ Z := by
    by_cases hvalid : actualMarkedAdmissible N D i.1 q i.2.1
    · letI : NeZero (i.1*q) := ⟨Nat.mul_ne_zero (hr _ (hS₀ hi).1).1.ne' (hq q hq').1.ne_zero⟩
      have hsf : Squarefree (i.1*q) :=
        Nat.squarefree_mul_iff.mpr ⟨hvalid.1.symm, (hr _ (hS₀ hi).1).2.2.2, (hq q hq').1.squarefree⟩
      have hprod : (i.1*q : ℝ) ≤ (R₀ : ℝ)*X := by
        exact_mod_cast Nat.mul_le_mul (hr _ (hS₀ hi).1).2.1 (hq q hq').2.1
      dsimp only [F, actualMarkedPairSummand, Z]
      simp only [actualMarkedRankThree_eq]
      apply mul_le_mul (actualMarkedPairWeight_norm_le hW
        (hw _ (hS₀ hi).1 _ hq' _ (hS₀ hi).2.1) (hw _ (hS₀ hi).1 _ hq' _ (hS₀ hi).2.2))
        _ (norm_nonneg _) (sq_nonneg W)
      refine (dyadicRankThreePair_repeated_norm_le hsf _ _ H).trans ?_
      simpa only [Nat.cast_mul] using add_le_add (le_refl (⌈3*H⌉₊ : ℝ)) hprod
    · rw [show F i (q,q) = 0 from actualMarkedPairSummand_zero_left hvalid]
      exact hZ
  have hDiag : (∑ i ∈ S₀, ∑ q ∈ Q, F i (q,q)) ≤
      (R₀ : ℝ)*(X : ℝ)*(M₀ : ℝ)^2*W^2*((⌈3*H⌉₊ : ℝ) + (R₀ : ℝ)*X) := by
    have hcount : (S₀.card : ℝ)*(Q.card : ℝ) ≤ (R₀ : ℝ)*(M₀ : ℝ)^2*(X : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hS₀card hQcard
    calc
      _ ≤ ∑ i ∈ S₀, ∑ _q ∈ Q, Z :=
        sum_le_sum fun i hi => sum_le_sum fun q hq' => hDiagTerm i hi q hq'
      _ = (S₀.card : ℝ)*(Q.card : ℝ)*Z := by simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((R₀ : ℝ)*(M₀ : ℝ)^2*(X : ℝ))*Z := mul_le_mul_of_nonneg_right hcount hZ
      _ = _ := by dsimp only [Z]; ring
  rw [actualMarkedPairMass_reindex]
  change (∑ i ∈ S₀, ∑ b ∈ Q ×ˢ Q, F i b) ≤ _
  simp_rw [hDiagSplit]
  rw [sum_add_distrib, hOffSupport]
  exact add_le_add hOffBound hDiag
end H1Tail.TypeIII
end
end
/- H1BTypeIIICompletionExponents -/
section
noncomputable section
namespace H1Tail.TypeIII
private theorem mul_le_rpow_of_le {x A B u v : ℝ} (hx : 1 ≤ x)
    (hB₀ : 0 ≤ B) (hA : A ≤ x^u) (hB : B ≤ x^v) :
    A*B ≤ x^(u+v) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_add hx₀]
  exact mul_le_mul hA hB hB₀ (Real.rpow_nonneg hx₀.le _)
theorem swappedCompletion_K4_power_saving {x Q R M H t d k m ε δ : ℝ}
    (hx : 1 ≤ x) (hQ₀ : 0 ≤ Q) (hR₀ : 0 ≤ R) (hM₀ : 0 ≤ M) (hH₀ : 0 ≤ H)
    (ht : 1/3 ≤ t) (hk : 0 < k) (hε : ε ≤ k/100) (hδ : δ ≤ k/100)
    (hm : m ≤ k+ε) (hd : d ≤ (2-t)/3-k-t)
    (hQ : Q ≤ x^t) (hR : R ≤ x^d) (hM : M ≤ x^m)
    (hH : H ≤ x^(3*t+3*d+m-1+δ)) :
    x^δ * Q^3 * R^(3/2 : ℝ) * M^2 + Q*R*M^2*(H+Q*R) ≤
      3*(Q*M)*x^(1-k/3) := by
  obtain ⟨hoff, hdiagH, hdiagR, _⟩ := swappedCompletion_smoothed_exponent_margins ht hm hd
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hQ₂ : Q^2 ≤ x^(t+t) := by
    rw [pow_two]
    exact mul_le_rpow_of_le hx hQ₀ hQ hQ
  have hR₂ : R^2 ≤ x^(d+d) := by
    rw [pow_two]
    exact mul_le_rpow_of_le hx hR₀ hR hR
  have hR₃₂ : R^(3/2 : ℝ) ≤ x^(d*(3/2)) := by
    rw [Real.rpow_mul hx₀]
    exact Real.rpow_le_rpow hR₀ hR (by norm_num)
  have H₁ : x^δ*Q^2*R^(3/2 : ℝ)*M ≤ x^(1-k/3) := by
    have h₁ := mul_le_rpow_of_le hx (sq_nonneg Q) (le_refl (x^δ)) hQ₂
    have h₂ := mul_le_rpow_of_le hx (Real.rpow_nonneg hR₀ _) h₁ hR₃₂
    have h₃ := mul_le_rpow_of_le hx hM₀ h₂ hM
    exact h₃.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have H₂ : R*M*H ≤ x^(1-k/3) := by
    have h₁ := mul_le_rpow_of_le hx hM₀ hR hM
    have h₂ := mul_le_rpow_of_le hx hH₀ h₁ hH
    exact h₂.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have H₃ : Q*R^2*M ≤ x^(1-k/3) := by
    have h₁ := mul_le_rpow_of_le hx (sq_nonneg R) hQ hR₂
    have h₂ := mul_le_rpow_of_le hx hM₀ h₁ hM
    exact h₂.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  calc
    _ = (Q*M) * (x^δ*Q^2*R^(3/2 : ℝ)*M + R*M*H + Q*R^2*M) := by ring
    _ ≤ (Q*M) * (3*x^(1-k/3)) := mul_le_mul_of_nonneg_left
      (by linarith [H₁, H₂, H₃]) (mul_nonneg hQ₀ hM₀)
    _ = _ := by ring
theorem swappedCompletion_tail_power_saving {x Q R M t d k m ε η A : ℝ} (j : ℕ)
    (hx : 1 ≤ x) (hQ₀ : 0 ≤ Q) (hR₀ : 0 ≤ R) (hM₀ : 0 ≤ M)
    (ht : t ≤ 2/5) (hk : 0 < k) (he : ε ≤ k/100)
    (hm : m ≤ k+ε) (hd : d ≤ (2-t)/3-k-t) (hj : η*(j : ℝ) ≥ A+3)
    (hQ : Q ≤ x^t) (hR : R ≤ x^d) (hM : M ≤ x^m) :
    R^4*Q^6*M^2/(1+x^η)^j ≤ x^(-A) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hPow {Y a : ℝ} (e : ℕ) (hY₀ : 0 ≤ Y) (hY : Y ≤ x^a) : Y^e ≤ x^(a*(e : ℝ)) := by
    rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hY₀ hY e
  have h₁ := mul_le_rpow_of_le hx (by positivity : 0 ≤ Q^6) (hPow 4 hR₀ hR) (hPow 6 hQ₀ hQ)
  have h₂ := mul_le_rpow_of_le hx (sq_nonneg M) h₁ (hPow 2 hM₀ hM)
  have hq : R^4*Q^6*M^2 ≤ x^(4*d+6*t+2*m) := by
    convert h₂ using 2 <;> push_cast <;> ring
  have hden : x^(η*(j : ℝ)) ≤ (1+x^η)^j := by
    rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le _) (by linarith) j
  have hden₀ := Real.rpow_pos_of_pos hx₀ (η*(j : ℝ))
  have hExp : 4*d+6*t+2*m-η*(j : ℝ) ≤ -A := by linarith
  calc
    _ ≤ R^4*Q^6*M^2/x^(η*(j : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hden₀ hden
    _ ≤ x^(4*d+6*t+2*m)/x^(η*(j : ℝ)) := div_le_div_of_nonneg_right hq hden₀.le
    _ = x^(4*d+6*t+2*m-η*(j : ℝ)) := (Real.rpow_sub hx₀ _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hExp
end H1Tail.TypeIII
end
end
/- H1BTypeIIIActualK3Scale -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem actualMarkedPairMass_power_bound {κ : ℝ} (hκ : 0 < κ) (hκmax : κ ≤ 1/1000) :
    ∃ U : ℝ, 0 < U ∧
    ∀ {x t d μ : ℝ} (hx : 1 ≤ x) (ht : 1/3 ≤ t) (ht' : t ≤ 2/5)
      (hd : d ≤ (2-t)/3-κ-t) (hμ : μ ≤ κ+κ/100)
      (Rbox Qbox Mbox : Finset ℕ) (Y Q M : ℕ) (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
      (hYx : (Y : ℝ) ≤ x^d) (hQx : (Q : ℝ) ≤ x^t) (hMx : (M : ℝ) ≤ x^μ)
      (hRcard : Rbox.card ≤ Y) (hMcard : Mbox.card ≤ M)
      (hr : ∀ r ∈ Rbox, 0 < r ∧ r ≤ Y ∧ r ≤ Q ∧ Squarefree r)
      (hq : ∀ q ∈ Qbox, q.Prime ∧ q ≤ Q ∧ (Q : ℝ)/2 ≤ (q : ℝ))
      {H : ℝ} (hH : 1 ≤ H) (hHmax : H ≤ (Q : ℝ)^2)
      (hHx : H ≤ x^(3*t+3*d+μ-1+7*(κ/1000)))
      (A B : ℤ) (w : ℕ → ℕ → ℕ → ℂ)
      (hw : ∀ r ∈ Rbox, ∀ q ∈ Qbox, ∀ m ∈ Mbox, ‖w r q m‖ ≤ 1),
    actualMarkedPairMass A B w H Rbox Qbox Mbox ≤
      U*((Q : ℝ)*M)*x^(1-κ/3) := by
  let η := κ/1000
  have hη : 0 < η := by dsimp only [η]; positivity
  have hδ : 7*η ≤ κ/100 := by dsimp only [η]; linarith
  let j := ⌈4/η⌉₊
  have hj : η*(j : ℝ) ≥ (1 : ℝ)+3 := by
    have hj' := mul_le_mul_of_nonneg_left (Nat.le_ceil (4/η)) hη.le
    rw [show η*(4/η) = 4 by field_simp [hη.ne']] at hj'
    exact (show (1:ℝ)+3 = 4 by norm_num).symm ▸ hj'
  obtain ⟨C, E, hC, hE, hPair⟩ := actualMarkedPairMass_le j hη
  refine ⟨3*(2*C+4)+E, by positivity, ?_⟩
  intro x t d μ hx ht ht' hd hμ Rbox Qbox Mbox Y Q M hY hQ hM hYx hQx hMx hRcard
    hMcard hr hq H hH hHmax hHx A B w hw
  let J := x^η
  let G := ((Q : ℝ)*M)*x^(1-κ/3)
  let O := x^(7*η)*(Q : ℝ)^3*(Y : ℝ)^(3/2 : ℝ)*(M : ℝ)^2
  let P := (Q : ℝ)*(Y : ℝ)*(M : ℝ)^2*(H+(Q : ℝ)*Y)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hY₀ : 0 < (Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hJ : 1 ≤ J := Real.one_le_rpow hx hη.le
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hO : 0 ≤ O := by dsimp only [O]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hD : O+P ≤ 3*G := by
    have hh := swappedCompletion_K4_power_saving (δ := 7*η) (ε := κ/100) hx
      (Nat.cast_nonneg Q) (Nat.cast_nonneg Y) (Nat.cast_nonneg M) hH₀.le
      ht hκ le_rfl hδ hμ hd hQx hYx hMx hHx
    simpa only [O, P, G, mul_assoc] using hh
  have hJextra : (J+1)*(Y : ℝ)^(3/2+η) ≤ 2*x^(7*η)*(Y : ℝ)^(3/2 : ℝ) := by
    have hz : (Y : ℝ) ≤ x :=
      hYx.trans (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (show d ≤ (1 : ℝ) by linarith))
    have hyr := Real.rpow_le_rpow hY₀.le hz hη.le
    have hpow : x^η*x^η ≤ x^(7*η) := by
      rw [← Real.rpow_add hx₀]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hh : (J+1)*(Y : ℝ)^η ≤ 2*x^(7*η) := calc
      _ ≤ (2*x^η)*x^η := mul_le_mul (by dsimp only [J] at hJ ⊢; linarith) hyr
        (Real.rpow_nonneg hY₀.le _) (by positivity)
      _ = 2*(x^η*x^η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
    rw [Real.rpow_add hY₀]
    calc
      _ = ((J+1)*(Y : ℝ)^η)*(Y : ℝ)^(3/2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have hOff : C*(J+1)*(Q : ℝ)^3*(Y : ℝ)^(3/2+η)*(M : ℝ)^2 ≤ (2*C)*O := by
    calc
      _ = (C*(Q : ℝ)^3*(M : ℝ)^2)*((J+1)*(Y : ℝ)^(3/2+η)) := by ring
      _ ≤ (C*(Q : ℝ)^3*(M : ℝ)^2)*(2*x^(7*η)*(Y : ℝ)^(3/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hJextra (by positivity)
      _ = _ := by dsimp only [O]; ring
  have hDiag : (Y : ℝ)*(Q : ℝ)*(M : ℝ)^2*((⌈3*H⌉₊ : ℝ)+(Y : ℝ)*Q) ≤ 4*P := by
    have hceil : (⌈3*H⌉₊ : ℝ) ≤ 4*H := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 3*H by positivity)]
    have hQR : 0 ≤ (Q : ℝ)*Y := by positivity
    have hbracket : (⌈3*H⌉₊ : ℝ)+(Y : ℝ)*Q ≤ 4*(H+(Q : ℝ)*Y) := by
      rw [mul_comm (Y : ℝ)]
      linarith
    calc
      _ ≤ (Y : ℝ)*(Q : ℝ)*(M : ℝ)^2*(4*(H+(Q : ℝ)*Y)) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ = _ := by dsimp only [P]; ring
  have hTail : (E/(1+J)^j)*(Y : ℝ)^4*(Q : ℝ)^6*(M : ℝ)^2 ≤ E*G := by
    have hcut := swappedCompletion_tail_power_saving (ε := κ/100) j hx
      (Nat.cast_nonneg Q) (Nat.cast_nonneg Y) (Nat.cast_nonneg M) ht' hκ
      le_rfl hμ hd hj hQx hYx hMx
    have hQM : (1 : ℝ) ≤ (Q : ℝ)*M := by exact_mod_cast Nat.mul_le_mul hQ hM
    have hxe : x^(-1 : ℝ) ≤ x^(1-κ/3) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc
      _ = E*((Y : ℝ)^4*(Q : ℝ)^6*(M : ℝ)^2/(1+x^η)^j) := by dsimp only [J]; ring
      _ ≤ E*x^(-1 : ℝ) := mul_le_mul_of_nonneg_left hcut hE.le
      _ ≤ E*G := mul_le_mul_of_nonneg_left
        (hxe.trans (le_mul_of_one_le_left (by positivity) hQM)) hE.le
  have hPair' := hPair Rbox Qbox Mbox Y Q M hY hQ hRcard hMcard hr hq H J 1
    hH₀ hHmax hJ (by norm_num) A B w hw
  simp only [one_pow, mul_one] at hPair'
  calc
    _ ≤ (2*C)*O+E*G+4*P := hPair'.trans (add_le_add (add_le_add hOff hTail) hDiag)
    _ ≤ (2*C+4)*(O+P)+E*G := by
      have hnon₁ : 0 ≤ 4*O := by positivity
      have hnon₂ : 0 ≤ (2*C)*P := by positivity
      linarith [show (2*C+4)*(O+P)+E*G = (2*C)*O+E*G+4*P+4*O+(2*C)*P by ring]
    _ ≤ (2*C+4)*(3*G)+E*G :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by positivity)) (le_refl (E*G))
    _ = _ := by dsimp only [G]; ring
end H1Tail.TypeIII
end
end

end TypeIIIMovingPair
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7500000 in
theorem movingTerminal_MovingPairMass :
∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
  ∀ {x t d μ:ℝ},1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
  ∀ (R P T:Finset ℕ)(Y Q M:ℕ),1≤Y→1≤Q→1≤M→
  (Y:ℝ)≤x^d→(Q:ℝ)≤x^t→(M:ℝ)≤x^μ→R.card≤Y→T.card≤M→
  (∀ r∈R,0<r∧r≤Y∧r≤Q∧Squarefree r)→
  (∀ q∈P,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→
  ∀ {H:ℝ},1≤H→H≤(Q:ℝ)^2→H≤x^(3*t+3*d+μ-1+7*(κ/1000))→
  ∀ (A B:ℤ)(w:ℕ→ℕ→ℕ→ℂ),(∀ r∈R,∀ q∈P,∀ m∈T,‖w r q m‖≤1)→
  let f:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let L(r q m:ℕ):=q.Coprime r∧m.Coprime (r*q)∧IsUnit (A:ZMod (r*q))∧IsUnit (B:ZMod (r*q));
  let W(r q m:ℕ):=@ite ℂ (L r q m) (Classical.propDecidable _) (w r q m) 0;
  let U(r q m:ℕ):=@dite (ZMod (r*q))ˣ (L r q m) (Classical.propDecidable _) (fun h=>h.2.2.1.unit/h.2.2.2.unit/ZMod.unitOfCoprime m h.2.1) (fun _=>1);
  let K(r q m h:ℕ):ℂ:=
  let n:=r*q;
  if hn:n≠0 then
  letI : NeZero n:=⟨hn⟩;
  if h.Coprime n then
  (n:ℂ)⁻¹*∑ u:(ZMod n)ˣ,∑ v:(ZMod n)ˣ,
  ZMod.stdAddChar ((u:ZMod n)+(v:ZMod n)+((U r q m:ZMod n)*(h:ZMod n))*(↑(u*v)⁻¹:ZMod n))
  else 0 else 0;
  (∑ r∈R,∑ a∈P ×ˢ T,∑ b∈P ×ˢ T,‖W r a.1 a.2*W r b.1 b.2‖*
  ‖∑ h∈Finset.Icc 0 ⌈3*H⌉₊,(f ((h:ℝ)/H):ℂ)*(K r a.1 a.2 h*star (K r b.1 b.2 h))‖)≤
  C*((Q:ℝ)*M)*x^(1-κ/3) := by
  intro κ hκ hκmax
  exact TypeIIIMovingPair.H1Tail.TypeIII.actualMarkedPairMass_power_bound hκ hκmax
end


theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H3 :=
  movingTerminal_MovingPairMass

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
