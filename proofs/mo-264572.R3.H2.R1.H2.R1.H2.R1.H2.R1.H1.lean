import OMAReductions.R_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm
-- Adapted under Apache License 2.0 from:
-- 1. Yin-Kai Yu, YinkaiYu/pi-base-b-irrationality-exponent
--    (commit d8a209a281d3739b584a50264d793e48e857d552, path lean/, Apache-2.0)
-- 2. OpenAI, openai/math
--    (commit 3344da59991ed94f9ba711217b29c1d760badfa6, path lean/OAI/NumberTheory/PiExponent, Apache-2.0)

-- ResearchTaylorDenominator
section
open scoped BigOperators
open OAI.PiExponent
namespace PiNormality.TaylorDenominator
noncomputable def logConstant : ℝ := 4 * Real.log 2
theorem logConstant_pos : 0 < logConstant := by
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
theorem log_lcmUpto_le (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ logConstant * n := by
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  by_cases hn : n < 16
  · have small : ∀ k : Fin 16, Nat.lcmUpto k ≤ 16 ^ (k : ℕ) := by decide
    have h := Real.log_le_log (show (0 : ℝ) < Nat.lcmUpto n by
      exact_mod_cast Nat.lcmUpto_pos n)
      (show (Nat.lcmUpto n : ℝ) ≤ (16 : ℝ) ^ n by exact_mod_cast small ⟨n, hn⟩)
    rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    dsimp [logConstant]
    push_cast at h
    linarith
  · let x : ℝ := n
    have hx : 16 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 16 ≤ n)
    have hs : 4 ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
    have hhalf := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hhalf
    have htan := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 4 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt (by linarith), hfour] at htan
    have hlog : Real.log x ≤ Real.log 2 * Real.sqrt x := by
      nlinarith only [htan, mul_nonneg (show 0 ≤ Real.log 2 - 1/2 by norm_num at hhalf ⊢; linarith)
        (sub_nonneg.mpr hs)]
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    change Chebyshev.psi x ≤ logConstant * x
    have h := Chebyshev.psi_le (show 1 ≤ x by linarith)
    rw [hfour] at h
    have hprod := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    have heq : Real.sqrt x * (Real.log 2 * Real.sqrt x) = Real.log 2 * x := by
      calc
        _ = Real.log 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ x by linarith)]
    rw [heq] at hprod
    dsimp [logConstant]
    linarith
theorem cleared_log_integral (T : ℕ) :
    Polynomial.C (Nat.lcmUpto (T - 1) : ℂ) * PowerSeries.trunc T (PowerSeries.log ℂ) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).range := by
  apply (Polynomial.mem_map_range _).mpr
  intro k
  rw [Polynomial.coeff_C_mul, PowerSeries.coeff_trunc]
  split_ifs with hk
  · by_cases hzero : k = 0
    · simp [hzero]
    obtain ⟨u, hu⟩ := Arithmetic.dvd_lcmUpto_of_pos_le (Nat.pos_of_ne_zero hzero)
      (show k ≤ T - 1 by omega)
    refine ⟨((-1 : ℤ) ^ (k + 1)) * (u : ℤ), ?_⟩
    rw [PowerSeries.coeff_log, if_neg hzero, hu]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hzero
    push_cast
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    field_simp
  · simp
theorem log_product_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F v H : ℝ)
    (hF : 0 ≤ F) (hv : 0 < v) (hH : 0 ≤ H) (hw : ∀ i ∈ s, 0 < w i) :
    Real.log (∏ i ∈ s, (Nat.lcmUpto (⌈F * w i / v⌉₊ - 1) : ℝ) ^ ⌊H / w i⌋₊) ≤
      H * (logConstant * F * s.card / v) := by
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast Nat.lcmUpto_ne_zero _))]
  simp_rw [Real.log_pow]
  calc
    _ ≤ ∑ i ∈ s, H * (logConstant * F / v) := by
      apply Finset.sum_le_sum
      intro i hi
      let x := F * w i / v
      have hx : 0 ≤ x := div_nonneg (mul_nonneg hF (hw i hi).le) hv.le
      have hpred : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
        by_cases hc : ⌈x⌉₊ = 0
        · simpa [hc] using hx
        · rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hx]
      have hfac := (log_lcmUpto_le (⌈x⌉₊ - 1)).trans
        (mul_le_mul_of_nonneg_left hpred logConstant_pos.le)
      have hfloor := Nat.floor_le (div_nonneg hH (hw i hi).le)
      calc
        _ ≤ (H / w i) * (logConstant * x) :=
          mul_le_mul hfloor hfac
            (Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos (⌈x⌉₊ - 1)))
            (div_nonneg hH (hw i hi).le)
        _ = _ := by dsimp [x]; field_simp [(hw i hi).ne', hv.ne']
    _ = _ := by simp; ring
theorem product_coeff_integral {m : ℕ} (T e d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      (∏ i, PowerSeries.trunc (T i) (PowerSeries.log ℂ) ^ d i).coeff k ∈
      (Int.castRingHom ℂ).range := by
  let φ := Int.castRingHom ℂ
  let S := (Polynomial.mapRingHom φ).range
  let L (i : Fin m) := Nat.lcmUpto (T i - 1)
  let f (i : Fin m) := PowerSeries.trunc (T i) (PowerSeries.log ℂ)
  have hi (i : Fin m) : Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S := by
    have hL : Polynomial.C (L i : ℂ) ∈ S := ⟨Polynomial.C (L i : ℤ), by simp [φ]⟩
    have h := S.mul_mem (S.pow_mem hL (e i - d i)) (S.pow_mem (cleared_log_integral (T i)) (d i))
    change Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S
    rw [show e i = (e i - d i) + d i from (Nat.sub_add_cancel (hd i)).symm, pow_add]
    simpa only [map_mul, map_pow, mul_pow, mul_assoc, L, f] using h
  have hprod := S.prod_mem (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.prod_mul_distrib, ← map_prod] at hprod
  exact (by simpa only [Polynomial.coeff_C_mul] using
    (Polynomial.mem_map_range φ).mp hprod k)
end PiNormality.TaylorDenominator
end
-- ResearchClearedRows
section
open scoped BigOperators
open OAI.PiExponent
namespace PiNormality.ClearedRows
open InterpolationMatrix
theorem scale_entry {m : ℕ} (q r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (hq : ∀ i, q i ≠ 0)
    (j s h : ℕ) (β α : Fin m → ℕ) :
    ((∏ i, q i ^ α i) / (∏ i, q i ^ β i)) * entry r G j s β h α =
      entry (fun i => q i * r i) (fun i => Polynomial.C (q i) * G i) j s β h α := by
  classical
  by_cases hβα : ∀ i, β i ≤ α i
  · have hratio : (∏ i, q i ^ α i) / (∏ i, q i ^ β i) =
        ∏ i, q i ^ (α i - β i) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [div_eq_mul_inv] using (pow_sub₀ (q i) (hq i) (hβα i)).symm
    have hm := scalar_product_mul_coeff q (fun i => α i - β i)
      ((1 + Polynomial.X) ^ h)
      (fun i => Polynomial.C ((j : ℂ) * r i) + G i) s
    have hp (i : Fin m) : Polynomial.C (q i) *
        (Polynomial.C ((j : ℂ) * r i) + G i) =
        Polynomial.C ((j : ℂ) * (q i * r i)) + Polynomial.C (q i) * G i := by
      rw [mul_add, ← map_mul]
      congr 2
      ring
    simp_rw [hp] at hm
    rw [hratio, entry_eq_binomial_product, entry_eq_binomial_product,
      mul_left_comm, hm]
  · rw [entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα,
      entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα, mul_zero]
theorem support_shift_subset {m : ℕ} (z : Fin m → ℂ) (α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (RowTranslation.shift (fun i => Polynomial.C (z i))
      (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))).support ⊆ S := by
  classical
  intro a ha
  apply hS
  intro i
  by_contra! h
  apply MvPolynomial.mem_support_iff.mp ha
  change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
  rw [RowTranslation.shiftCoefficient_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt h]
noncomputable def centerFactor {m : ℕ} (z : Fin m → ℂ)
    (a : Fin m →₀ ℕ) (α : Fin m → ℕ) : ℂ :=
  ∏ i, ((α i).choose (a i) : ℂ) * z i ^ (α i - a i)
theorem shift_split {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    RowTranslation.shiftCoefficient
      (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
      (exponentVector β) (exponentVector α) =
    ∑ a ∈ S, Polynomial.C (centerFactor z a α *
          (∏ i, ((a i).choose (β i) : ℂ)) * ∏ i, q i ^ (a i - β i)) *
        ∏ i, G i ^ (a i - β i) := by
  classical
  let p := RowTranslation.shift (fun i => Polynomial.C (z i))
    (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))
  have hcc (a : Fin m →₀ ℕ) : p.coeff a = Polynomial.C (centerFactor z a α) := by
    change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
    rw [RowTranslation.shiftCoefficient_eq]
    simp [centerFactor]
  have hsplit : RowTranslation.shiftCoefficient
        (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
        (exponentVector β) (exponentVector α) =
      (RowTranslation.shift (fun i => Polynomial.C (q i) * G i) p).coeff
        (exponentVector β) := by
    simp only [p, RowTranslation.shift_add, RowTranslation.shiftCoefficient, add_comm]
  rw [hsplit, RowTranslation.coeff_shift_over _ _ _ S (support_shift_subset z α S hS)]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcc, RowTranslation.shiftCoefficient_eq]
  simp only [exponentVector_apply, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod,
    map_pow, map_natCast]
  ring
theorem entry_expansion {m : ℕ} (r q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j s h : ℕ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    entry r (fun i => Polynomial.C (q i) * G i) j s β h α =
      ∑ a ∈ S, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, q i ^ (a i - β i)) *
          (∏ i, G i ^ (a i - β i)).coeff kl.2) *
        ((h.choose kl.1 : ℂ) * centerFactor (fun i => (j : ℂ) * r i) a α) := by
  classical
  have hm : (monomialImage r (fun i => Polynomial.C (q i) * G i) j h α).coeff
      (exponentVector β) = (1 + Polynomial.X) ^ h *
        RowTranslation.shiftCoefficient
          (fun i => Polynomial.C ((j : ℂ) * r i) + Polynomial.C (q i) * G i)
          (exponentVector β) (exponentVector α) := by
    rw [monomialImage, MvPolynomial.coeff_C_mul, RowTranslation.shiftCoefficient,
      RowTranslation.shift_monomial_one]
    simp only [exponentVector_apply, add_comm]
  rw [entry, hm, shift_split _ q G β α S hS, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro kl _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]
  ring
theorem row_scalar_integral {m : ℕ} (T e β : Fin m → ℕ) (a : Fin m →₀ ℕ)
    (hdeg : ∀ i, a i - β i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k ∈ (Int.castRingHom ℂ).range := by
  have h := TaylorDenominator.product_coeff_integral T e (fun i => a i - β i) hdeg k
  have hc : (∏ i, ((a i).choose (β i) : ℂ)) ∈ (Int.castRingHom ℂ).range := by
    exact ⟨(∏ i, ((a i).choose (β i) : ℤ)), by simp⟩
  convert (Int.castRingHom ℂ).range.mul_mem h hc using 1
  unfold truncatedLog
  ring
theorem fixed_labels (s L : ℕ) (f : ℕ → ℕ → ℂ)
    (hz : ∀ l k, L < l → f l k = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, f p.1 p.2) =
      ∑ l ∈ Finset.range (L + 1), if l ≤ s then f l (s - l) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  by_cases h : s ≤ L
  · calc
      _ = ∑ l ∈ Finset.range (s + 1), if l ≤ s then f l (s - l) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        simp [show ¬ l ≤ s by omega]
  · calc
      _ = ∑ l ∈ Finset.range (L + 1), f l (s - l) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hl
        simp only [Finset.mem_range] at hl
        exact hz _ _ (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [Finset.mem_range] at hl
        simp [show l ≤ s by omega]
def cost {m : ℕ} (n : Fin m → ℕ) (a : Fin m → ℕ) : ℕ := ∑ i, n i * a i
theorem extract_base {m : ℕ} (b : ℕ) (n β : Fin m → ℕ) (a : Fin m →₀ ℕ) :
    (∏ i, ((a i).choose (β i) : ℂ)) *
        (∏ i, ((b : ℂ) ^ n i) ^ (a i - β i)) =
      (∏ i, ((a i).choose (β i) : ℂ)) * (b : ℂ) ^ (cost n a - cost n β) := by
  classical
  by_cases hb : ∀ i, β i ≤ a i
  · congr 1
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    have h : (∑ i, n i * (a i - β i)) + cost n β = cost n a := by
      unfold cost
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.mul_add, Nat.sub_add_cancel (hb i)]
    omega
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hz : (∏ i, ((a i).choose (β i) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hi]
    simp [hz]
noncomputable def vectorCoordinate {m : ℕ} (p : Fin m → ℤ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) : ℂ :=
  (h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * (2 * Complex.I * (p i : ℂ))) a α
noncomputable def clearedScalar {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) : ℂ :=
  if l ≤ s then
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) * (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff (s - l)
  else 0
theorem clearedScalar_integer {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) (hdeg : ∀ i, a i - β i ≤ e i) :
    clearedScalar T e β s a l ∈ (Int.castRingHom ℂ).range := by
  unfold clearedScalar
  split
  · exact row_scalar_integral _ _ _ _ hdeg _
  · exact (Int.castRingHom ℂ).range.zero_mem
theorem clearedScalar_integral {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) (hdeg : ∀ i, a i - β i ≤ e i) :
    clearedScalar T e β s a l ∈ GaussianInt.toComplex.range := by
  obtain ⟨z, hz⟩ := clearedScalar_integer T e β s a l hdeg
  exact ⟨(z : GaussianInt), by simpa using hz⟩
theorem vectorCoordinate_integral {m : ℕ} (p : Fin m → ℤ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) :
    vectorCoordinate p j a l h α ∈ GaussianInt.toComplex.range := by
  classical
  unfold vectorCoordinate centerFactor
  apply GaussianInt.toComplex.range.mul_mem
  · exact ⟨(h.choose l : GaussianInt), by simp⟩
  apply GaussianInt.toComplex.range.prod_mem
  intro i _
  apply GaussianInt.toComplex.range.mul_mem
  · exact ⟨((α i).choose (a i) : GaussianInt), by simp⟩
  apply GaussianInt.toComplex.range.pow_mem
  exact ⟨(⟨0, 2 * (j : ℤ) * p i⟩ : GaussianInt), gaussian_center_cast j (p i)⟩
theorem cleared_entry_expansion {m : ℕ} (b : ℕ) (hb : b ≠ 0) (n : Fin m → ℕ)
    (p : Fin m → ℤ) (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      ((∏ i, ((b : ℂ) ^ n i) ^ α i) / (∏ i, ((b : ℂ) ^ n i) ^ β i)) *
      entry (fun i => 2 * Complex.I * (p i : ℂ) / ((b : ℂ) ^ n i))
        (fun i => truncatedLog (T i)) j s β h α =
    ∑ a ∈ S, ∑ l ∈ Finset.range (L + 1),
      ((b : ℂ) ^ (cost n a - cost n β) * clearedScalar T e β s a l) *
        vectorCoordinate p j a l h α := by
  classical
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hq (i : Fin m) : (b : ℂ) ^ n i ≠ 0 := pow_ne_zero _ hbC
  rw [mul_assoc, scale_entry _ _ _ hq]
  have hcenter (i : Fin m) : (b : ℂ) ^ n i *
      (2 * Complex.I * (p i : ℂ) / (b : ℂ) ^ n i) =
      2 * Complex.I * (p i : ℂ) := by field_simp [hq i]
  simp_rw [hcenter]
  rw [entry_expansion _ _ _ _ _ _ _ _ S hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_labels s L (fun l k =>
    ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, ((b : ℂ) ^ n i) ^ (a i - β i)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k) *
        ((h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * (2 * Complex.I * (p i : ℂ))) a α))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold clearedScalar vectorCoordinate
    split
    · rw [extract_base]
      ring
    · simp
  · intro l k hl
    simp [Nat.choose_eq_zero_of_lt (show h < l by omega)]
noncomputable def labels {m : ℕ} (w : Fin m → ℝ) (H : ℝ) : Finset (Fin m →₀ ℕ) :=
  (realWeightedSimplex w H).map Finsupp.equivFunOnFinite.symm.toEmbedding
theorem labels_card {m : ℕ} (w : Fin m → ℝ) (H : ℝ) :
    (labels w H).card = (realWeightedSimplex w H).card := Finset.card_map _
theorem mem_labels {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (a : Fin m →₀ ℕ) :
    a ∈ labels w H ↔ ∑ i, w i * (a i : ℝ) ≤ H := by
  classical
  rw [labels, Finset.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem_realWeightedSimplex hw).mp hv
  · intro h
    exact ⟨Finsupp.equivFunOnFinite a, (mem_realWeightedSimplex hw).mpr h,
      Finsupp.equivFunOnFinite.symm_apply_apply a⟩
theorem labels_column {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H)
    (a : Fin m →₀ ℕ) (ha : ∀ i, a i ≤ c.1 i.succ) : a ∈ labels w H := by
  apply (mem_labels w hw H a).mpr
  have hs : (∑ i, w i * (a i : ℝ)) ≤ ∑ i, w i * (c.1 i.succ : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) (hw i).le
  have hh := column_weight_le hw0 hw c
  have h0 : 0 ≤ w0 * (c.1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
  linarith
theorem label_degree {m : ℕ} {H : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {a : Fin m →₀ ℕ} (ha : a ∈ labels w H) (i : Fin m) :
    a i ≤ ⌊H / w i⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (hw i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => w j * (a j : ℝ))
    (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans
      ((mem_labels w hw H a).mp ha)
theorem column_horizontal_degree {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    c.1 0 ≤ ⌊H / w0⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ hw0).mpr
  have hs : (0 : ℝ) ≤ ∑ i, w i * (c.1 i.succ : ℝ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
  have hh := column_weight_le hw0 hw c
  linarith
open MatrixArithmetic
theorem selectedMinor_expansion {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
    ∑ a ∈ labels (logWeights q) H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1),
      ((b : ℂ) ^ (cost n a - cost n (fun i => ρ.2.1 i.succ)) *
        clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
          (fun i => ρ.2.1 i.succ) (ρ.2.1 0) a l) *
        vectorCoordinate p ρ.1.val a l ((selection σ).1 0) (fun i => (selection σ).1 i.succ) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hqC (i : Fin m) : (q i : ℂ) = (b : ℂ) ^ n i := by
    rw [hqn i, Nat.cast_pow]
  have he := cleared_entry_expansion b hb n p (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ)
    (fun i => (selection σ).1 i.succ) ρ.1.val (ρ.2.1 0) ((selection σ).1 0)
    ⌊H / w0⌋₊ (column_horizontal_degree hw0 hw (selection σ))
    (labels (logWeights q) H) (labels_column hw0 hw (selection σ))
  rw [← he]
  have hcenters : rationalCenters p q = (fun i => 2 * Complex.I * (p i : ℂ) / (b : ℂ) ^ n i) := by
    funext i
    change 2 * Complex.I * (p i : ℂ) / (q i : ℂ) = _
    rw [hqC i]
  simp only [denominator, rowScale, columnScale, selectedMinor, truncatedLogMatrix,
    matrix, Matrix.submatrix_apply, id_eq, Complex.ofReal_prod, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_inv, hcenters, hqC]
  ring
end PiNormality.ClearedRows
end
-- ResearchDeterminant
section
open Finset Matrix
namespace PiOrbit.Determinant
theorem shared_power_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J]
    (b : R) (L : ℕ) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (hL : ∀ f : I → J, Function.Injective f → L ≤ ∑ i, e i (f i)) :
    b ^ L ∣ Matrix.det (fun i => ∑ j, (b ^ e i j * c i j) • v j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  change b^L ∣ D.toMultilinearMap (fun i => ∑ j, (b ^ e i j * c i j) • v j)
  rw [D.toMultilinearMap.map_sum]
  refine Finset.dvd_sum (fun f _ => ?_)
  change b ^ L ∣ D (fun i => (b^e i (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ, smul_eq_mul]
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow b (hL f hf)) _) _
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
    have H : D (fun i => v (f i)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hik) hne
    simp [H]
theorem weight_budget {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) (f : I → J) (hf : Function.Injective f) :
    (Fintype.card I - bad.card) * A - ∑ i, offset i ≤
      ∑ i, (cost (f i) - offset i) := by
  classical
  let good := univ.filter (fun i : I => f i ∉ bad)
  let low := univ.filter (fun i : I => f i ∈ bad)
  have hl : low.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun i hi => (mem_filter.mp hi).2
    · exact hf.injOn
  have hcard : good.card + low.card = Fintype.card I := by
    simpa [good, low, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => f i ∈ bad))
  have hbase : (Fintype.card I - bad.card) * A ≤ ∑ i, cost (f i) := calc
    _ ≤ good.card * A := by gcongr; omega
    _ = ∑ _i ∈ good, A := by simp
    _ ≤ ∑ i ∈ good, cost (f i) :=
      sum_le_sum (fun i hi => hbad (f i) (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  apply Nat.sub_le_of_le_add
  apply hbase.trans
  rw [← sum_add_distrib]
  exact sum_le_sum (fun _ _ => by omega)
theorem capacity_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : R) (A : ℕ) (cost : J → ℕ) (offset : I → ℕ)
    (c : I → J → R) (v : J → I → R) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) :
    b^((Fintype.card I - bad.card) * A - ∑ i, offset i) ∣
      Matrix.det (fun i => ∑ j, (b ^ (cost j - offset i) * c i j) • v j) :=
  shared_power_dvd_det b _ _ c v (weight_budget cost offset A bad hbad)
theorem row_decomposition_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : Matrix I I R) (b : R) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hrow : ∀ i, U i = ∑ j, (b ^ e i j * c i j) • v j)
    (hexp : ∀ i j, c i j ≠ 0 → e i j = cost j - offset i)
    (hbad : ∀ j ∉ bad, A ≤ cost j) :
    b ^ ((Fintype.card I - bad.card) * A - ∑ i, offset i) ∣ U.det := by
  have hU : U = fun i => ∑ j, (b ^ (cost j - offset i) * c i j) • v j := by
    funext i
    rw [hrow]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hc : c i j = 0
    · simp [hc]
    · rw [hexp i j hc]
  rw [hU]
  exact capacity_dvd_det b A cost offset c v bad hbad
end PiOrbit.Determinant
end
-- ResearchClearedMinor
section
open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic
namespace PiNormality.ClearedMinor
noncomputable section
abbrev Label {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) :=
  Fin K × ↥(labels w H) × Fin (⌊H / w0⌋₊ + 1)
theorem sum_labels {m K : ℕ} (w : Fin m → ℝ) (w0 H : ℝ) (j : Fin K)
    (f : (Fin m →₀ ℕ) → ℕ → ℂ) :
    (∑ t : Label K w w0 H, if t.1 = j then f t.2.1.1 t.2.2.val else 0) =
      ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [ite_true, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_attach (labels w H) (fun a => ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l)
  · intro i _ hij
    simp [hij]
  · simp
def clearedMatrix {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    Matrix (Row K v0 θ (logWeights q) H) (Row K v0 θ (logWeights q) H) ℂ :=
  fun ρ σ =>
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ)
def labelCost {m K : ℕ} {w0 H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (t : Label K w w0 H) : ℕ := cost n t.2.1.1
def rowOffset {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ} (n : Fin m → ℕ)
    (ρ : Row K v0 θ w H) : ℕ := cost n (fun i => ρ.2.1 i.succ)
def labelScalar {m K : ℕ} {w0 v0 θ F H : ℝ} (q : Fin m → ℕ)
    (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H) : ℂ :=
  if t.1 = ρ.1 then clearedScalar (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ) (ρ.2.1 0)
    t.2.1.1 t.2.2.val else 0
def labelVector {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ} (p : Fin m → ℤ)
    (selection : Row K v0 θ w H → Column w0 w H) (t : Label K w w0 H)
    (σ : Row K v0 θ w H) : ℂ :=
  vectorCoordinate p t.1.val t.2.1.1 t.2.2.val
    ((selection σ).1 0) (fun i => (selection σ).1 i.succ)
theorem selectedMinor_row_decomposition {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    (∀ (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H),
      labelScalar (F := F) q ρ t ∈ (Int.castRingHom ℂ).range) ∧
    (∀ t σ, labelVector p selection t σ ∈ GaussianInt.toComplex.range) ∧
    (∀ ρ σ, clearedMatrix (F := F) p q selection ρ σ =
      ∑ t, ((b : ℂ) ^ (labelCost n t - rowOffset n ρ) * labelScalar (F := F) q ρ t) *
        labelVector p selection t σ) := by
  refine ⟨?_, fun t σ => vectorCoordinate_integral _ _ _ _ _ _, ?_⟩
  · intro ρ t
    unfold labelScalar
    split
    · apply clearedScalar_integer
      intro i
      exact (Nat.sub_le _ _).trans (label_degree (fun i => ceil_log_weight_pos (hq i)) t.2.1.2 i)
    · exact (Int.castRingHom ℂ).range.zero_mem
  · intro ρ σ
    rw [clearedMatrix, selectedMinor_expansion p b hb n q hqn hq hw0 selection]
    rw [← sum_labels (logWeights q) w0 H ρ.1]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [labelScalar, labelVector, rowOffset, labelCost]
    split
    · rename_i ht
      rw [ht]
    · simp
theorem cleared_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t) :
    ∃ z : GaussianInt, (clearedMatrix (F := F) p q selection).det =
      ((b : ℂ) ^ ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ)) * (z : ℂ) := by
  classical
  let I := Row K v0 θ (logWeights q) H
  let J := Label K (logWeights q) w0 H
  obtain ⟨hc, hv, hrows⟩ := selectedMinor_row_decomposition (F := F) p b hb n q hqn hq hw0 selection
  let c (ρ : I) (t : J) : GaussianInt := ((hc ρ t).choose : ℤ)
  let v (t : J) (σ : I) : GaussianInt := (hv t σ).choose
  let B : Matrix I I GaussianInt :=
    fun ρ => ∑ t : J, ((b : GaussianInt) ^ (labelCost n t - rowOffset n ρ) * c ρ t) • v t
  have hce (ρ : I) (t : J) : GaussianInt.toComplex (c ρ t) = labelScalar (F := F) q ρ t := by
    simpa [c] using (hc ρ t).choose_spec
  have hve (t : J) (σ : I) : GaussianInt.toComplex (v t σ) = labelVector p selection t σ :=
    (hv t σ).choose_spec
  have he (ρ σ : I) : GaussianInt.toComplex (B ρ σ) =
      clearedMatrix (F := F) p q selection ρ σ := by
    simpa only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_natCast, hce, hve] using (hrows ρ σ).symm
  have hmatrix : B.map GaussianInt.toComplex = clearedMatrix (F := F) p q selection :=
    Matrix.ext he
  obtain ⟨z, hz⟩ := PiOrbit.Determinant.capacity_dvd_det (b : GaussianInt) A
    (labelCost n : J → ℕ) (rowOffset n : I → ℕ) c v bad hbad
  refine ⟨z, ?_⟩
  rw [← hmatrix]
  change (GaussianInt.toComplex.mapMatrix B).det = _
  rw [← RingHom.map_det]
  change B.det = _ at hz
  rw [hz, map_mul, map_pow, map_natCast]
theorem scale_log {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (r c : I → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0) :
    Real.log ‖Matrix.det (fun i j => (r i : ℂ) * ((c j : ℂ) * A i j))‖ =
      (∑ i, Real.log (r i)) + (∑ i, Real.log (c i)) + Real.log ‖A.det‖ := by
  classical
  rw [Arithmetic.det_row_column_scale, norm_mul, norm_mul, norm_prod, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _), abs_of_pos (hc _)]
  have hrp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hcp : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  rw [Real.log_mul (mul_pos hrp hcp).ne' (norm_ne_zero_iff.mpr hA),
    Real.log_mul hrp.ne' hcp.ne', Real.log_prod (fun i _ => (hr i).ne'),
    Real.log_prod (fun i _ => (hc i).ne')]
theorem rowOffset_log {m K : ℕ} {v0 θ H : ℝ} (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) :
    (∑ ρ : Row K v0 θ (logWeights q) H, (rowOffset n ρ : ℝ)) * Real.log b =
      rowCost K v0 θ q H := by
  unfold rowCost rowOffset cost
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro i _
  rw [hqn, Nat.cast_pow, Real.log_pow]
  ring
theorem selectedMinor_log_lower {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A : ℕ) : ℝ) * Real.log b -
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H) - columnCost q selection ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by
  let J := Row K v0 θ (logWeights q) H
  let M := Fintype.card J
  let B := clearedMatrix (F := F) p q selection
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let R (ρ : J) := rowScale q (fun i => ρ.2.1 i.succ)
  let C (σ : J) := columnScale q (fun i => (selection σ).1 i.succ)
  let V := selectedMinor K w0 v0 θ F H p q selection
  have hqp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hD : 0 < D := denominator_pos _ _ _
  have hR (i : J) : 0 < R i := rowScale_pos hqp _
  have hC (i : J) : 0 < C i := columnScale_pos hqp _
  have hform : B = fun i j => ((D * R i : ℝ) : ℂ) * ((C j : ℂ) * V i j) := by
    ext i j
    dsimp only [B, clearedMatrix, D, R, C, V]
    rw [Complex.ofReal_mul]
  have hB : B.det ≠ 0 := by
    rw [hform, Arithmetic.det_row_column_scale]
    apply mul_ne_zero _ hdet
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (mul_pos hD (hR i)).ne'
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (hC i).ne'
  have hlogEq : Real.log ‖B.det‖ =
      (M : ℝ) * Real.log D - rowCost K v0 θ q H + columnCost q selection +
        Real.log ‖V.det‖ := by
    rw [hform, scale_log V _ _ (fun i => mul_pos hD (hR i)) hC hdet]
    simp_rw [Real.log_mul hD.ne' (hR _).ne']
    simp only [R, C, log_rowScale hqp, log_columnScale hqp, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib,
      rowCost, columnCost, M, J]
    ring
  let U := (M - bad.card) * A
  let W := ∑ ρ : J, rowOffset n ρ
  obtain ⟨z, hz⟩ := cleared_det_exists (F := F) p b (by omega) n q hqn hq hw0 selection A bad hbad
  change B.det = (b : ℂ) ^ (U - W) * (z : ℂ) at hz
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, mul_zero] at hz
    exact hB hz
  have hbp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hnormz : (0 : ℝ) < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one
    (Arithmetic.gaussian_norm_one_le z hzn)
  have hpow : ((U - W : ℕ) : ℝ) * Real.log b ≤ Real.log ‖B.det‖ := by
    rw [hz, norm_mul, norm_pow, Complex.norm_natCast, Real.log_mul
      (pow_pos hbp _).ne' hnormz.ne', Real.log_pow]
    have hh := Real.log_nonneg (Arithmetic.gaussian_norm_one_le z hzn)
    linarith
  have hNat : (U : ℝ) - (W : ℝ) ≤ ((U - W : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : U ≤ (U - W) + W)
  have hwc : (W : ℝ) * Real.log b = rowCost K v0 θ q H := by
    simpa only [W, Nat.cast_sum] using rowOffset_log (K := K) (v0 := v0) (θ := θ) (H := H) b n q hqn
  have hReal := mul_le_mul_of_nonneg_right hNat (Real.log_nonneg hb1)
  rw [hlogEq] at hpow
  change (U : ℝ) * _ - (M : ℝ) * _ - _ ≤ _
  linarith
def cheap {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) : Finset (Label K w w0 H) :=
  Finset.univ.filter (fun t => t.2.1.1 ∈ labels w U)
theorem cheap_card {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) :
    (cheap K w w0 H U).card ≤ K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w U).card := by
  classical
  let f (t : ↥(cheap K w w0 H U)) : Fin K × ↥(labels w U) × Fin (⌊H / w0⌋₊ + 1) :=
    (t.1.1, ⟨t.1.2.1.1, (Finset.mem_filter.mp t.2).2⟩, t.1.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨⟨j,⟨a,ha⟩,l⟩,hx⟩ ⟨⟨j',⟨a',ha'⟩,l'⟩,hy⟩ hh
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl,rfl⟩
    rfl
  have h := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, labels_card, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
theorem cheap_cost {m K : ℕ} {w0 H U wmin : ℝ} (b : ℕ) (hb : 2 ≤ b)
    (n q : Fin m → ℕ) (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (t : Label K (logWeights q) w0 H) (ht : t ∉ cheap K (logWeights q) w0 H U) :
    ⌈(U - H / wmin) / Real.log b⌉₊ ≤ labelCost n t := by
  classical
  let w := logWeights q
  let a := t.2.1.1
  have hw : ∀ i, 0 < w i := fun i => ceil_log_weight_pos (hq i)
  have hhi : ¬ a ∈ labels w U := fun ha => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hgt := lt_of_not_ge (fun hh => hhi ((mem_labels w hw U a).mpr hh))
  have hinc := (mem_labels w hw H a).mp t.2.1.2
  have hn (i : Fin m) : Real.log (q i) = n i * Real.log b := by
    rw [hqn, Nat.cast_pow, Real.log_pow]
  have hcost : (∑ i, (a i : ℝ) * Real.log (q i)) = (labelCost n t : ℝ) * Real.log b := by
    simp only [labelCost, cost, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn]
    dsimp only [a]
    ring
  have hweight := Arithmetic.row_log_cost_lower Finset.univ a q wmin H hmin
    (fun i _ => hwm i) (by simpa [w, logWeights, mul_comm] using hinc)
  have hweight' : (∑ i, w i * (a i : ℝ)) - H / wmin ≤ (labelCost n t : ℝ) * Real.log b := by
    rw [← hcost]
    simpa only [w, logWeights, mul_comm] using hweight
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))).mpr
  linarith
theorem selectedMinor_normalized_lower_exact {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (TaylorDenominator.logConstant * F * m / v0 + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  let I := Row K v0 θ (logWeights q) H
  let R := Fintype.card I
  let B := cheap K (logWeights q) w0 H (A * H)
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let X := ⌈(A * H - H / wmin) / Real.log (b : ℝ)⌉₊
  let E := TaylorDenominator.logConstant * F * m / v0
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hR : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hB : (B.card : ℝ) ≤ η * R := (by exact_mod_cast cheap_card K (logWeights q) w0 H (A * H) :
    (B.card : ℝ) ≤ ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ)).trans hcount
  have he := selectedMinor_log_lower (F := F) p b hb n q hqn hq hw0 selection X B
    (fun t ht => cheap_cost b hb n q hqn hq hmin hwm t ht) hdet
  have hD : Real.log D ≤ H * E := by
    simpa [D, denominator, truncationOrders, E] using
      TaylorDenominator.log_product_le Finset.univ (logWeights q) F v0 H hF hv0 hH.le (fun i _ => hw i)
  have hC := selected_column_log_cost_le q hq hw0 selection
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hX : A * H - H / wmin ≤ (X : ℝ) * Real.log b :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  have hkeep : ((R - B.card : ℕ) : ℝ) ≥ (1 - η) * R := by
    have hdiff : (R : ℝ) - B.card ≤ ((R - B.card : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : R ≤ (R - B.card) + B.card)
    linarith
  have hkeep' : ((R - B.card : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le _ _
  have hLX := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (R - B.card) : (0 : ℝ) ≤ _)
  have hAX := mul_le_mul_of_nonneg_right hkeep (mul_nonneg hA hH.le)
  have hMX := mul_le_mul_of_nonneg_right hkeep' (div_nonneg hH.le hmin.le)
  have hDX := mul_le_mul_of_nonneg_left hD hR.le
  change (((R - B.card) * X : ℕ) : ℝ) * Real.log b - (R : ℝ) * Real.log D -
    columnCost q selection ≤ _ at he
  rw [Nat.cast_mul] at he
  apply (le_div_iff₀ (mul_pos hR hH)).mpr
  change (-1 + (1 - η) * A - (E + 1 / wmin)) * ((R : ℝ) * H) ≤ _
  change columnCost q selection ≤ (R : ℝ) * H at hC
  ring_nf at he hLX hAX hMX hDX hC ⊢
  linarith only [he, hLX, hAX, hMX, hDX, hC]
theorem selectedMinor_normalized_lower {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  have h := selectedMinor_normalized_lower_exact p b hb n q hqn hq hw0 hK hv0 hθ hH
    hF hA hmin hwm hcount selection hdet
  have hconst : TaylorDenominator.logConstant ≤ Arithmetic.lcmConstant := by
    unfold TaylorDenominator.logConstant Arithmetic.lcmConstant
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at *
    linarith
  have hmain := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hF) (Nat.cast_nonneg m)) hv0.le
  have hsum : 0 ≤ Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i :=
    mul_nonneg Arithmetic.lcmConstant_pos.le (Finset.sum_nonneg (fun i _ =>
      div_nonneg zero_le_one (le_trans hmin.le (hwm i))))
  linarith only [h, hmain, hsum]
end
end PiNormality.ClearedMinor
end
-- ResearchCheapTags
section
open OAI.PiExponent
namespace PiNormality.ClearedMinor
theorem cheap_count_of_collision {K M N : ℕ} {w H c η : ℝ}
    (hw : 0 < w) (hH : w ≤ H) (hK : 2 * K ≤ w)
    (hc1 : c ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hrate : 1 ≤ c * η ^ 2 * (M : ℝ) / (H * N)) :
    ((K * (⌊H / w⌋₊ + 1) * N : ℕ) : ℝ) ≤ η * M := by
  have hp : 0 < H := hw.trans_le hH
  have hN : N ≠ 0 := by
    intro hz
    simp [hz] at hrate
    linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hfloor : (⌊H / w⌋₊ : ℝ) ≤ H / w := Nat.floor_le (div_nonneg hp.le hw.le)
  have h1 : 1 ≤ H / w := (le_div_iff₀ hw).mpr (by linarith)
  have h2 : (⌊H / w⌋₊ : ℝ) + 1 ≤ 2 * (H / w) := by linarith
  have h3 : (K : ℝ) * ((⌊H / w⌋₊ : ℝ) + 1) ≤ H := calc
    _ ≤ K * (2 * (H / w)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((2 * K : ℝ) / w) * H := by ring
    _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hw).mpr hK) hp.le
    _ = H := one_mul _
  have hsum := (le_div_iff₀ (mul_pos hp hn)).mp hrate
  have hsquare : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hcη : c * η ^ 2 ≤ η := (mul_le_of_le_one_left (sq_nonneg _) hc1).trans hsquare
  push_cast
  exact (mul_le_mul_of_nonneg_right h3 hn.le).trans
    ((by linarith : H * (N : ℝ) ≤ c * η ^ 2 * (M : ℝ)).trans
      (mul_le_mul_of_nonneg_right hcη (Nat.cast_nonneg _)))
theorem horizontal_of_margin {K : ℕ} {w E ε : ℝ}
    (hw : 0 < w) (hE : 0 ≤ E) (hε : ε ≤ 1 / 2)
    (hmargin : E + 100 * (K : ℝ) / w < ε / 3) : (2 : ℝ) * K ≤ w := by
  have h : 100 * (K : ℝ) / w < 1 := by linarith
  have h' := (div_lt_iff₀ hw).mp h
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  linarith
end PiNormality.ClearedMinor
end
-- ResearchRestrictedArithmetic
section
open Filter OAI OAI.PiExponent PiNormality.RestrictedParameters
open scoped Topology
namespace PiNormality.RestrictedComparison
theorem arithmeticAggregate {b : ℕ} (hb : 2 ≤ b) : ArithmeticAggregateStatement b := by
  classical
  intro ν _ d
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  have hlim : 1 < collisionLimit d := by
    change 1 < collisionConstant * _
    linarith only [d.collision_margin]
  have hrate := (tendsto_collisionRate d).eventually (Ioi_mem_nhds hlim)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcost : 0 ≤ (Arithmetic.lcmConstant * d.F0 * (d.m : ℝ) + 2 * Real.log 2) /
      (d.v0 : ℝ) := div_nonneg (add_nonneg (mul_nonneg
        (mul_nonneg Arithmetic.lcmConstant_pos.le d.F0_pos.le) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) hlog)) d.v0_pos.le
  have hK := ClearedMinor.horizontal_of_margin d.w0_pos hcost d.epsilon_le_half d.dimension_margin
  have hc1 : collisionConstant ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold collisionConstant
    linarith
  let n (i : Fin d.m) : ℕ := (d.q_power i.val).choose
  have hqn (i : Fin d.m) : finiteDenominators d i = b ^ n i := (d.q_power i.val).choose_spec
  have hwm (i : Fin d.m) : d.wstar ≤ MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact d.wstar_lower i
  filter_upwards [hrate, eventually_ge_atTop (d.w0 : ℝ)] with H hr hH
  intro sel hdet
  have hcount := ClearedMinor.cheap_count_of_collision (K := d.K)
    (M := actualRowCount d H) (N := lowIndexCount d H) d.w0_pos hH hK hc1
    d.base.eta_pos.le d.base.eta_lt_one.le
    (le_of_lt (show 1 < collisionRate d H from hr))
  have hlo := ClearedMinor.selectedMinor_normalized_lower
    (finiteNumerators d) b hb n (finiteDenominators d) hqn (finiteDenominators_two_le d)
    d.w0_pos (Nat.zero_lt_of_lt d.K_pos) d.v0_pos d.base.theta_pos (d.w0_pos.trans_le hH)
    d.F0_pos.le d.base.A_pos.le d.wstar_pos hwm hcount sel hdet
  simp_rw [logWeights_eq] at hlo
  change -(1 - (d.base.A : ℝ) * (1 - d.base.eta)) - d.arithmeticError - 0 ≤ _
  unfold actualMinor actualRowCount Data.arithmeticError
  linarith only [hlo]
end PiNormality.RestrictedComparison
end

theorem OMA.solution : OMA.R_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  PiNormality.RestrictedComparison.arithmeticAggregate (by norm_num)

