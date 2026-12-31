import OMAReductions.R_arxiv_2609_06553_R3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.Proof_arxiv_2609_06553_R1_H2

open Matrix Filter Topology
open OMA.S_arxiv_2609_06553

-- ### Section 1: Basic Helper Lemmas, Relabeling, and Symmetry Inheritance

private noncomputable def phi (x : ℝ) : ℝ := (3 * x - x ^ 3) / 2

private lemma normalGram_apply (K : FaceMatrix) (i j : Fin 4) :
    normalGram K i j = phi (K i j) := rfl

private lemma phi_one : phi 1 = 1 := by unfold phi; ring

private lemma phi_strictAntiOn : StrictAntiOn phi (Set.Icc 1 2) := by
  intro x hx y hy hxy
  unfold phi
  have h1 : 1 ≤ x := hx.1
  have h2 : x < y := hxy
  have h3 : 3 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  have h4 : (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) > 0 := mul_pos (sub_pos.mpr h2) (sub_pos.mpr h3)
  linarith [show (3 * x - x ^ 3) - (3 * y - y ^ 3) = (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) by ring]

private lemma phi_mem_Ioo {x : ℝ} (h1 : 1 < x) (h2 : x < 2) :
    -1 < phi x ∧ phi x < 1 := by
  unfold phi
  constructor
  · have : (2 - x) * (x + 1) ^ 2 > 0 := by positivity
    linarith [show (3 * x - x ^ 3) + 2 = (2 - x) * (x + 1) ^ 2 by ring]
  · have : (x - 1) ^ 2 * (x + 2) > 0 := by positivity
    linarith [show 2 - (3 * x - x ^ 3) = (x - 1) ^ 2 * (x + 2) by ring]

private lemma one_sub_phi (x : ℝ) : 1 - phi x = (x - 1) ^ 2 * (x + 2) / 2 := by
  unfold phi; ring

private lemma one_add_phi (x : ℝ) : 1 + phi x = (2 - x) * (x + 1) ^ 2 / 2 := by
  unfold phi; ring

private lemma normalGram_transpose (K : FaceMatrix) (hs : Kᵀ = K) :
    (normalGram K)ᵀ = normalGram K := by
  ext i j
  have hji : K j i = K i j := by
    have := congrFun (congrFun hs i) j
    simpa [Matrix.transpose_apply] using this
  simp [Matrix.transpose_apply, normalGram, hji]

private lemma scale_eq_of_kernel_local (K : FaceMatrix) (hs : Kᵀ = K)
    (S d : Fin 4 → ℝ)
    (hzero : (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) -
      vecMulVec d d) * K).mulVec S = 0) :
    ∀ i, d i * (K.mulVec S) i = d 0 * (K.mulVec S) 0 := by
  let v := K.mulVec S
  let M := (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d
  have hz : K.mulVec (M.mulVec v) = 0 := by
    simpa only [v, M, mulVec_mulVec, Matrix.mul_assoc] using hzero
  have he : v ⬝ᵥ (M.mulVec v) = 0 := by
    calc
      v ⬝ᵥ (M.mulVec v) = (M.mulVec v) ⬝ᵥ (Kᵀ.mulVec S) := by
        rw [hs]
        exact dotProduct_comm _ _
      _ = S ⬝ᵥ (K.mulVec (M.mulVec v)) := dotProduct_transpose_mulVec _ _ _
      _ = 0 := by rw [hz, dotProduct_zero]
  have energy :
      4 * (∑ i, (d i * v i) ^ 2) - (∑ i, d i * v i) ^ 2 = 0 := by
    simp only [M, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four] at he ⊢
    nlinarith
  simp only [Fin.sum_univ_four] at energy
  have s01 := sq_nonneg (d 0 * v 0 - d 1 * v 1)
  have s02 := sq_nonneg (d 0 * v 0 - d 2 * v 2)
  have s03 := sq_nonneg (d 0 * v 0 - d 3 * v 3)
  have s12 := sq_nonneg (d 1 * v 1 - d 2 * v 2)
  have s13 := sq_nonneg (d 1 * v 1 - d 3 * v 3)
  have s23 := sq_nonneg (d 2 * v 2 - d 3 * v 3)
  intro i
  change d i * v i = d 0 * v 0
  have hsq : (d i * v i - d 0 * v 0) ^ 2 = 0 := by
    fin_cases i
    · change (d 0 * v 0 - d 0 * v 0) ^ 2 = 0; simp
    · change (d 1 * v 1 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 2 * v 2 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 3 * v 3 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
  by_contra h
  exact (pow_ne_zero 2 (sub_ne_zero.mpr h)) hsq

private lemma mulVec_pos_local (K : FaceMatrix) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (i : Fin 4) : 0 < (K.mulVec S) i := by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  apply mul_pos _ (hS j)
  by_cases hij : i = j
  · simp [hij, hd]
  · exact zero_lt_one.trans (ho i j hij).1

private lemma ker_eq_span_of_rank_three (H : FaceMatrix) (hr : H.rank = 3)
    (S : Fin 4 → ℝ) (hS_ne : S ≠ 0) (hker : H.mulVec S = 0)
    (v : Fin 4 → ℝ) (hv : H.mulVec v = 0) : ∃ c : ℝ, v = c • S := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker H.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    have hrank : Module.finrank ℝ (LinearMap.range H.mulVecLin) = 3 := by
      simpa [Matrix.rank] using hr
    have hfin : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    omega
  have hS_mem : S ∈ LinearMap.ker H.mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker
  have hv_mem : v ∈ LinearMap.ker H.mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
  have hspan_le : Submodule.span ℝ ({S} : Set (Fin 4 → ℝ)) ≤ LinearMap.ker H.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hS_mem)
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({S} : Set (Fin 4 → ℝ))) = 1 :=
    finrank_span_singleton hS_ne
  have heq : Submodule.span ℝ ({S} : Set (Fin 4 → ℝ)) = LinearMap.ker H.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
  have hv_span : v ∈ Submodule.span ℝ ({S} : Set (Fin 4 → ℝ)) := heq ▸ hv_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
  exact ⟨c, hc.symm⟩

private lemma symmetry_inherits_S_and_d (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (τ : Equiv.Perm (Fin 4)) (hτ : ∀ i j, K (τ i) (τ j) = K i j) :
    (∀ i, S (τ i) = S i) ∧ (∀ i, d (τ i) = d i) := by
  have hHτ : ∀ i j, normalGram K (τ i) (τ j) = normalGram K i j := by
    intro i j; simp [normalGram, hτ]
  have hkerτ : (normalGram K).mulVec (S ∘ τ) = 0 := by
    ext i
    have h0 := congrFun hker (τ i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at h0 ⊢
    rw [← Equiv.sum_comp τ (fun j => normalGram K (τ i) j * S j)] at h0
    simpa [hHτ] using h0
  have hS_ne : S ≠ 0 := by
    intro h
    have := hS 0
    simp [h] at this
  obtain ⟨c, hc⟩ := ker_eq_span_of_rank_three (normalGram K) hr S hS_ne hker (S ∘ τ) hkerτ
  have hc1 : c = 1 := by
    have hsum1 : ∑ i : Fin 4, (S ∘ τ) i = ∑ i : Fin 4, S i := Equiv.sum_comp τ S
    have hsum2 : ∑ i : Fin 4, (S ∘ τ) i = c * ∑ i : Fin 4, S i := by
      simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hpos : 0 < ∑ i : Fin 4, S i := Finset.sum_pos (fun i _ => hS i) Finset.univ_nonempty
    nlinarith
  have hSτ : ∀ i, S (τ i) = S i := by
    intro i
    have := congrFun hc i
    simpa [hc1] using this
  have hKSτ : ∀ i, (K.mulVec S) (τ i) = (K.mulVec S) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp τ (fun j => K (τ i) j * S j)]
    exact Finset.sum_congr rfl fun j _ => by rw [hτ i j, hSτ j]
  have hscale := scale_eq_of_kernel_local K hs S d (by rw [← hreg]; exact hker)
  have hdτ : ∀ i, d (τ i) = d i := by
    intro i
    have h1 := hscale (τ i)
    have h2 := hscale i
    have hpos := mulVec_pos_local K hd ho S hS i
    rw [hKSτ i] at h1
    nlinarith
  exact ⟨hSτ, hdτ⟩

-- ### Section 2: Strict Negative Definiteness of `K` on `1^⊥`

private noncomputable def cSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 3
  | 2 => Real.sqrt 3 / 18
  | m + 3 => cSeq (m + 1) * (((m + 1 : ℝ) ^ 2 - 1 / 9) / (((m + 2 : ℝ) * (m + 3 : ℝ))))

private lemma cSeq_pos : ∀ m : ℕ, 1 ≤ m → 0 < cSeq m
  | 0, h => by omega
  | 1, _ => by unfold cSeq; positivity
  | 2, _ => by unfold cSeq; positivity
  | m + 3, _ => by
    unfold cSeq
    have ih := cSeq_pos (m + 1) (by omega)
    have hnum : (0 : ℝ) < (m + 1 : ℝ) ^ 2 - 1 / 9 := by
      have : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      nlinarith
    have hden : (0 : ℝ) < (m + 2 : ℝ) * (m + 3 : ℝ) := by positivity
    exact mul_pos ih (div_pos hnum hden)

private lemma cSeq_nonneg (m : ℕ) : 0 ≤ cSeq m := by
  cases m with
  | zero => simp [cSeq]
  | succ k => exact (cSeq_pos (k + 1) (by omega)).le

private lemma cSeq_le_one : ∀ m : ℕ, cSeq m ≤ 1
  | 0 => by simp [cSeq]
  | 1 => by unfold cSeq; norm_num
  | 2 => by
    unfold cSeq
    have h : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  | m + 3 => by
    unfold cSeq
    have ih := cSeq_le_one (m + 1)
    have hnn := cSeq_nonneg (m + 1)
    have hfrac : ((m + 1 : ℝ) ^ 2 - 1 / 9) / ((m + 2 : ℝ) * (m + 3 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    nlinarith

private lemma cSeq_rec (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℝ) * (m + 2 : ℝ)) * cSeq (m + 2) = ((m : ℝ) ^ 2 - 1 / 9) * cSeq m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : k + 1 + 2 = k + 3 := by omega
  have hdef : cSeq (k + 3) =
      cSeq (k + 1) * (((k + 1 : ℝ) ^ 2 - 1 / 9) / (((k + 2 : ℝ) * (k + 3 : ℝ)))) := rfl
  rw [h1, hdef]
  have hden : ((k + 2 : ℝ) * (k + 3 : ℝ)) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp [hden]
  ring

private lemma summable_cSeq_pow {h : ℝ} (hh : |h| < 1) :
    Summable (fun m : ℕ => cSeq m * h ^ m) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg h) hh) ?_
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cSeq_nonneg m), abs_pow]
  have h1 := cSeq_le_one m
  have h2 : 0 ≤ |h| ^ m := by positivity
  nlinarith

private lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  simpa using h

private lemma summable_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ m) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  simpa using h

private noncomputable def gFun (h : ℝ) : ℝ := Real.sqrt 3 - ∑' m : ℕ, cSeq m * h ^ m
private noncomputable def gDeriv (h : ℝ) : ℝ := -(∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ (m - 1))
private noncomputable def gDeriv2 (h : ℝ) : ℝ :=
  -(∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2))

private lemma hasDerivAt_gFun {h : ℝ} (hh : |h| < 1) : HasDerivAt gFun (gDeriv h) h := by
  let r : ℝ := (|h| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg h]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hhr : |h| < r := by dsimp [r]; linarith
  have hu : Summable (fun m : ℕ => (m : ℝ) * r ^ (m - 1)) := by
    have h1 := summable_nat_mul_pow hr0.le hr1
    refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ (h1.mul_left r⁻¹)
    intro m
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      have : r⁻¹ * ((↑(k + 1) : ℝ) * (r ^ k * r)) = (↑(k + 1) : ℝ) * r ^ k := by
        field_simp [hr0.ne']
      linarith
  have hd : HasDerivAt (fun z : ℝ => ∑' m : ℕ, cSeq m * z ^ m)
      (∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ (m - 1)) h := by
    have hmain := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
      (u := fun m : ℕ => (m : ℝ) * r ^ (m - 1))
      (g := fun m z => cSeq m * z ^ m)
      (g' := fun m z => ((m : ℝ) * cSeq m) * z ^ (m - 1))
      (t := Set.Ioo (-r) r) (y₀ := 0) (y := h)
      hu isOpen_Ioo isPreconnected_Ioo
      (fun m y _ => by
        have h1 := (hasDerivAt_pow m y).const_mul (cSeq m)
        have h2 : cSeq m * ((m : ℝ) * y ^ (m - 1)) = ((m : ℝ) * cSeq m) * y ^ (m - 1) := by ring
        rwa [h2] at h1)
      (fun m y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
          abs_of_nonneg (cSeq_nonneg m), abs_pow]
        have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hpow : |y| ^ (m - 1) ≤ r ^ (m - 1) := pow_le_pow_left₀ (abs_nonneg y) hyr _
        have hc1 := cSeq_le_one m
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        calc (m : ℝ) * cSeq m * |y| ^ (m - 1)
            ≤ (m : ℝ) * 1 * |y| ^ (m - 1) := by gcongr
          _ = (m : ℝ) * |y| ^ (m - 1) := by ring
          _ ≤ (m : ℝ) * r ^ (m - 1) := by gcongr)
      ⟨by linarith, hr0⟩
      (by simpa using summable_cSeq_pow (h := 0) (by norm_num))
      (abs_lt.mp hhr)
    exact hmain
  unfold gFun gDeriv
  exact hd.const_sub (Real.sqrt 3)

private lemma hasDerivAt_gDeriv {h : ℝ} (hh : |h| < 1) : HasDerivAt gDeriv (gDeriv2 h) h := by
  let r : ℝ := (|h| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg h]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hhr : |h| < r := by dsimp [r]; linarith
  have hu : Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ (m - 2)) := by
    have h1 := summable_nat_sq_mul_pow hr0.le hr1
    refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ (h1.mul_left (r ^ 2)⁻¹)
    intro m
    rcases m with _ | _ | k
    · simp
    · have h1 : (1 : ℝ) ≤ r / r ^ 2 := by
        rw [one_le_div (by positivity)]
        nlinarith
      have hsub : (1 : ℕ) - 2 = 0 := rfl
      rw [hsub, pow_zero, pow_one]
      have h2 : (r ^ 2)⁻¹ * ((1 : ℕ) ^ 2 * r) = r / r ^ 2 := by push_cast; ring
      have h3 : ((1 : ℕ) : ℝ) ^ 2 * 1 = 1 := by norm_num
      linarith
    · simp only [show k + 2 - 2 = k by omega]
      have hr2 : r ^ 2 ≠ 0 := by positivity
      have : (r ^ 2)⁻¹ * ((↑(k + 2) : ℝ) ^ 2 * r ^ (k + 2)) = (↑(k + 2) : ℝ) ^ 2 * r ^ k := by
        rw [pow_add]
        field_simp [hr2]
      linarith
  have hd : HasDerivAt (fun z : ℝ => ∑' m : ℕ, ((m : ℝ) * cSeq m) * z ^ (m - 1))
      (∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2)) h := by
    refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
      (u := fun m : ℕ => (m : ℝ) ^ 2 * r ^ (m - 2))
      (g := fun m z => ((m : ℝ) * cSeq m) * z ^ (m - 1))
      (g' := fun m z => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * z ^ (m - 2))
      (t := Set.Ioo (-r) r) (y₀ := 0) (y := h)
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hhr)
    · intro m y _
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        exact hasDerivAt_const y (0 : ℝ)
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h1 := (hasDerivAt_pow k y).const_mul ((↑(k + 1) : ℝ) * cSeq (k + 1))
        have hsub : k + 1 - 2 = k - 1 := by omega
        have h2 : ((↑(k + 1) : ℝ) * cSeq (k + 1)) * ((k : ℝ) * y ^ (k - 1)) =
            ((↑(k + 1) : ℝ) * ((↑(k + 1) : ℝ) - 1) * cSeq (k + 1)) * y ^ (k + 1 - 2) := by
          rw [hsub]; push_cast; ring
        rwa [h2] at h1
    · intro m y hy
      rw [Real.norm_eq_abs]
      cases m with
      | zero => simp
      | succ k =>
        have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hpow : |y| ^ (k + 1 - 2) ≤ r ^ (k + 1 - 2) := pow_le_pow_left₀ (abs_nonneg y) hyr _
        have hc1 := cSeq_le_one (k + 1)
        have hc0 := cSeq_nonneg (k + 1)
        have hkm : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hkm_le : ((k + 1 : ℕ) : ℝ) - 1 ≤ ((k + 1 : ℕ) : ℝ) := by linarith
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hkm,
          abs_of_nonneg hc0, abs_pow]
        have h1 : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * cSeq (k + 1) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            nlinarith
          nlinarith
        exact mul_le_mul h1 hpow (by positivity) (by positivity)
    · refine summable_of_ne_finset_zero (s := {1}) ?_
      intro m hm
      simp only [Finset.mem_singleton] at hm
      cases m with
      | zero => simp
      | succ k =>
        have hk : k ≠ 0 := by omega
        simp [zero_pow hk]
  unfold gDeriv gDeriv2
  exact hd.neg

private lemma gFun_ode {h : ℝ} (hh : |h| < 1) :
    (1 - h ^ 2) * gDeriv2 h - h * gDeriv h + (1 / 9) * gFun h = 0 := by
  have hs0 : Summable (fun m : ℕ => cSeq m * h ^ m) := summable_cSeq_pow hh
  have hs1 : Summable (fun m : ℕ => ((m : ℝ) * cSeq m) * h ^ m) := by
    refine Summable.of_norm_bounded (summable_nat_mul_pow (abs_nonneg h) hh) ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
      abs_of_nonneg (cSeq_nonneg m), abs_pow]
    have := cSeq_le_one m
    calc (m : ℝ) * cSeq m * |h| ^ m
        ≤ (m : ℝ) * 1 * |h| ^ m := by gcongr
      _ = (m : ℝ) * |h| ^ m := by ring
  have hs2 : Summable (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) := by
    refine Summable.of_norm_bounded (summable_nat_sq_mul_pow (abs_nonneg h) hh) ?_
    intro m
    rw [Real.norm_eq_abs]
    cases m with
    | zero => simp
    | succ k =>
      have hkm : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hkm,
        abs_of_nonneg (cSeq_nonneg _), abs_pow]
      have hc1 := cSeq_le_one (k + 1)
      have hc0 := cSeq_nonneg (k + 1)
      have hle : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * cSeq (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hle0 : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hs2_shift : Summable (fun m : ℕ => (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2)) * h ^ m) := by
    have hdom : Summable (fun m : ℕ => ((m : ℝ) ^ 2 + 4 * (m : ℝ) + 4) * |h| ^ m) := by
      have hA := summable_nat_sq_mul_pow (abs_nonneg h) hh
      have hB := (summable_nat_mul_pow (abs_nonneg h) hh).mul_left 4
      have hC := (summable_geometric_of_lt_one (abs_nonneg h) hh).mul_left 4
      convert (hA.add hB).add hC using 1
      ext m; ring
    refine Summable.of_norm_bounded hdom ?_
    intro m
    rw [Real.norm_eq_abs]
    have hkm : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hkm,
      abs_of_nonneg (cSeq_nonneg _), abs_pow]
    have hc1 := cSeq_le_one (m + 2)
    have hc0 := cSeq_nonneg (m + 2)
    have hp0 : 0 ≤ |h| ^ m := by positivity
    have hle : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2) ≤
        (m : ℝ) ^ 2 + 4 * (m : ℝ) + 4 := by
      push_cast
      nlinarith
    exact mul_le_mul_of_nonneg_right hle hp0
  have hsum_g2 : Summable (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2)) := by
    rw [← summable_nat_add_iff 2]
    simpa using hs2_shift
  have hg2_eq : gDeriv2 h = -(∑' m : ℕ, (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2)) * h ^ m) := by
    unfold gDeriv2
    congr 1
    rw [hsum_g2.tsum_eq_zero_add]
    have hsum1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * cSeq (m + 1)) * h ^ (m + 1 - 2)) :=
      (summable_nat_add_iff 1).mpr hsum_g2
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, sub_self, mul_zero]
    refine tsum_congr fun m => ?_
    simp [show m + 1 + 1 = m + 2 by omega]
  have hh2_g2 : h ^ 2 * gDeriv2 h = -(∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) := by
    unfold gDeriv2
    rw [mul_neg, ← tsum_mul_left]
    congr 1
    have hEq : (fun m : ℕ => h ^ 2 * (((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2))) =
        (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) := by
      ext m
      rcases m with _ | _ | k
      · simp
      · simp
      · simp only [show k + 2 - 2 = k by omega]
        rw [pow_add]
        ring
    rw [hEq]
  have hh_g1 : h * gDeriv h = -(∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ m) := by
    unfold gDeriv
    rw [mul_neg, ← tsum_mul_left]
    congr 1
    have hEq : (fun m : ℕ => h * (((m : ℝ) * cSeq m) * h ^ (m - 1))) =
        (fun m : ℕ => ((m : ℝ) * cSeq m) * h ^ m) := by
      ext m
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hEq]
  have hcombine : (∑' m : ℕ, (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2)) * h ^ m) -
      (∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) -
      (∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ m) +
      (1 / 9 : ℝ) * (∑' m : ℕ, cSeq m * h ^ m) = Real.sqrt 3 / 9 := by
    have h1 := ((hs2_shift.sub hs2).sub hs1).add (hs0.mul_left (1 / 9))
    rw [← tsum_mul_left, ← hs2_shift.tsum_sub hs2, ← (hs2_shift.sub hs2).tsum_sub hs1,
      ← ((hs2_shift.sub hs2).sub hs1).tsum_add (hs0.mul_left (1 / 9))]
    rw [h1.tsum_eq_zero_add]
    have hterm0 : (((0 + 2 : ℕ) : ℝ) * (((0 + 2 : ℕ) : ℝ) - 1) * cSeq (0 + 2)) * h ^ 0 -
        ((0 : ℝ) * ((0 : ℝ) - 1) * cSeq 0) * h ^ 0 - ((0 : ℝ) * cSeq 0) * h ^ 0 +
        (1 / 9 : ℝ) * (cSeq 0 * h ^ 0) = Real.sqrt 3 / 9 := by
      simp [cSeq]
      ring
    have hrest : (fun m : ℕ =>
        (((m + 1 + 2 : ℕ) : ℝ) * (((m + 1 + 2 : ℕ) : ℝ) - 1) * cSeq (m + 1 + 2)) * h ^ (m + 1) -
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * cSeq (m + 1)) * h ^ (m + 1) -
        (((m + 1 : ℕ) : ℝ) * cSeq (m + 1)) * h ^ (m + 1) +
        (1 / 9 : ℝ) * (cSeq (m + 1) * h ^ (m + 1))) = fun _ => 0 := by
      ext m
      have hrec := cSeq_rec (m + 1) (by omega)
      have hcast : (((m + 1 + 2 : ℕ) : ℝ) * (((m + 1 + 2 : ℕ) : ℝ) - 1)) =
          (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) := by push_cast; ring
      rw [hcast]
      have hrec' : ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * cSeq (m + 1 + 2) =
          ((((m + 1 : ℕ) : ℝ)) ^ 2 - 1 / 9) * cSeq (m + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hrec
      linear_combination h ^ (m + 1) * hrec'
    rw [hrest, tsum_zero, add_zero]
    simpa using hterm0
  have h1 : (1 - h ^ 2) * gDeriv2 h = gDeriv2 h - h ^ 2 * gDeriv2 h := by ring
  rw [h1, hh2_g2, hg2_eq, hh_g1]
  unfold gFun
  linarith [hcombine]

private lemma gFun_zero : gFun 0 = Real.sqrt 3 := by
  unfold gFun
  have hzero : (fun m : ℕ => cSeq m * (0 : ℝ) ^ m) = fun _ => 0 := by
    ext m
    cases m with
    | zero => simp [cSeq]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hzero, tsum_zero, sub_zero]

private lemma gDeriv_zero : gDeriv 0 = -(1 / 3) := by
  unfold gDeriv
  congr 1
  rw [tsum_eq_single 1]
  · simp [cSeq]
  · intro m hm
    cases m with
    | zero => simp
    | succ k => simp [zero_pow (by omega : k ≠ 0)]

private lemma gFun_sin_eq {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    gFun (Real.sin θ) = 2 * Real.cos (Real.pi / 6 + θ / 3) := by
  let w : ℝ → ℝ := fun t => gFun (Real.sin t) - 2 * Real.cos (Real.pi / 6 + t / 3)
  let w' : ℝ → ℝ := fun t => Real.cos t * gDeriv (Real.sin t) + (2 / 3) * Real.sin (Real.pi / 6 + t / 3)
  let E : ℝ → ℝ := fun t => (w' t) ^ 2 + (w t) ^ 2 / 9
  have hsin_lt : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), |Real.sin t| < 1 := by
    intro t ht
    rw [abs_lt]
    constructor
    · have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩)
        (Set.mem_Icc.mpr ⟨ht.1.le, ht.2.le⟩) ht.1
      simpa [Real.sin_neg, Real.sin_pi_div_two] using this
    · have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨ht.1.le, ht.2.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩) ht.2
      simpa [Real.sin_pi_div_two] using this
  have hw_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt w (w' t) t := by
    intro t ht
    have hsin := hsin_lt t ht
    have h1 : HasDerivAt (fun x => gFun (Real.sin x)) (gDeriv (Real.sin t) * Real.cos t) t :=
      (hasDerivAt_gFun hsin).comp t (Real.hasDerivAt_sin t)
    have h2 : HasDerivAt (fun x => 2 * Real.cos (Real.pi / 6 + x / 3))
        (2 * (-Real.sin (Real.pi / 6 + t / 3) * (1 / 3))) t := by
      have ha : HasDerivAt (fun x => Real.pi / 6 + x / 3) (1 / 3) t := by
        simpa using ((hasDerivAt_id t).div_const 3).const_add (Real.pi / 6)
      exact ((Real.hasDerivAt_cos _).comp t ha).const_mul 2
    have h3 : gDeriv (Real.sin t) * Real.cos t - 2 * (-Real.sin (Real.pi / 6 + t / 3) * (1 / 3)) = w' t := by
      dsimp only [w']; ring
    rw [← h3]
    exact h1.sub h2
  have hw'_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt w' (-(w t) / 9) t := by
    intro t ht
    have hsin := hsin_lt t ht
    have h1 : HasDerivAt (fun x => Real.cos x * gDeriv (Real.sin x))
        ((-Real.sin t) * gDeriv (Real.sin t) + Real.cos t * (gDeriv2 (Real.sin t) * Real.cos t)) t :=
      (Real.hasDerivAt_cos t).mul ((hasDerivAt_gDeriv hsin).comp t (Real.hasDerivAt_sin t))
    have h2 : HasDerivAt (fun x => (2 / 3) * Real.sin (Real.pi / 6 + x / 3))
        ((2 / 3) * (Real.cos (Real.pi / 6 + t / 3) * (1 / 3))) t := by
      have ha : HasDerivAt (fun x => Real.pi / 6 + x / 3) (1 / 3) t := by
        simpa using ((hasDerivAt_id t).div_const 3).const_add (Real.pi / 6)
      exact ((Real.hasDerivAt_sin _).comp t ha).const_mul (2 / 3)
    have hode := gFun_ode hsin
    have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    have h3 : (-Real.sin t * gDeriv (Real.sin t) + Real.cos t * (gDeriv2 (Real.sin t) * Real.cos t)) +
        (2 / 3) * (Real.cos (Real.pi / 6 + t / 3) * (1 / 3)) = -(w t) / 9 := by
      dsimp only [w]
      linear_combination hode + gDeriv2 (Real.sin t) * hcs
    rw [← h3]
    exact h1.add h2
  have hE_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt E 0 t := by
    intro t ht
    have h1 := ((hw'_deriv t ht).pow 2).add (((hw_deriv t ht).pow 2).div_const 9)
    have h2 : ((2 : ℕ) : ℝ) * w' t ^ (2 - 1) * (-w t / 9) + ((2 : ℕ) : ℝ) * w t ^ (2 - 1) * w' t / 9 = 0 := by
      norm_num; ring
    rw [← h2]
    exact h1
  have hE_const : E θ = E 0 := by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hsub : Set.Icc θ 0 ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        intro x hx; exact ⟨by linarith [(abs_lt.mp hθ).1, hx.1], by linarith [hx.2, Real.pi_pos]⟩
      have hcont : ContinuousOn E (Set.Icc θ 0) :=
        fun x hx => (hE_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ E (Set.Ioo θ 0) :=
        fun x hx => (hE_deriv x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope E hlt hcont hdiff
      have hc0 : deriv E c = 0 := (hE_deriv c (hsub ⟨hc.1.le, hc.2.le⟩)).deriv
      rw [hc0] at hslope
      have hne : (0 : ℝ) - θ ≠ 0 := by linarith
      have hnum : E 0 - E θ = 0 := by
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        exact this
      linarith
    · rfl
    · have hsub : Set.Icc 0 θ ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        intro x hx; exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [(abs_lt.mp hθ).2, hx.2]⟩
      have hcont : ContinuousOn E (Set.Icc 0 θ) :=
        fun x hx => (hE_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ E (Set.Ioo 0 θ) :=
        fun x hx => (hE_deriv x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope E hgt hcont hdiff
      have hc0 : deriv E c = 0 := (hE_deriv c (hsub ⟨hc.1.le, hc.2.le⟩)).deriv
      rw [hc0] at hslope
      have hne : θ - 0 ≠ 0 := by linarith
      have hnum : E θ - E 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith
  have hw0 : w 0 = 0 := by
    dsimp [w]
    rw [Real.sin_zero, gFun_zero, zero_div, add_zero, Real.cos_pi_div_six]
    ring
  have hw'0 : w' 0 = 0 := by
    dsimp [w']
    rw [Real.cos_zero, Real.sin_zero, gDeriv_zero, zero_div, add_zero, Real.sin_pi_div_six]
    ring
  have hE0 : E 0 = 0 := by dsimp [E]; rw [hw0, hw'0]; ring
  have hEθ : E θ = 0 := hE_const.trans hE0
  have hwθ : w θ = 0 := by
    dsimp [E] at hEθ
    nlinarith [sq_nonneg (w' θ), sq_nonneg (w θ)]
  dsimp [w] at hwθ
  linarith

private lemma gFun_phi_eq {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    gFun (phi q) = q := by
  have hmem := phi_mem_Ioo hq1 hq2
  let θ : ℝ := Real.arcsin (phi q)
  have hθ : |θ| < Real.pi / 2 := by
    rw [abs_lt]
    exact ⟨(Real.neg_pi_div_two_lt_arcsin).mpr hmem.1, (Real.arcsin_lt_pi_div_two).mpr hmem.2⟩
  have hsinθ : Real.sin θ = phi q := Real.sin_arcsin hmem.1.le hmem.2.le
  have hg : gFun (phi q) = 2 * Real.cos (Real.pi / 6 + θ / 3) := by
    rw [← hsinθ]
    exact gFun_sin_eq hθ
  let q' : ℝ := 2 * Real.cos (Real.pi / 6 + θ / 3)
  have hq'_phi : phi q' = phi q := by
    change (3 * q' - q' ^ 3) / 2 = phi q
    dsimp only [q']
    have hcos3 := Real.cos_three_mul (Real.pi / 6 + θ / 3)
    have hangle : 3 * (Real.pi / 6 + θ / 3) = θ + Real.pi / 2 := by ring
    rw [hangle, Real.cos_add_pi_div_two] at hcos3
    rw [hsinθ] at hcos3
    linarith
  have hq'_mem : q' ∈ Set.Icc (1 : ℝ) 2 := by
    dsimp [q']
    have hα_lo : 0 < Real.pi / 6 + θ / 3 := by linarith [(abs_lt.mp hθ).1, Real.pi_pos]
    have hα_hi : Real.pi / 6 + θ / 3 < Real.pi / 3 := by linarith [(abs_lt.mp hθ).2, Real.pi_pos]
    have hc_lo : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / 6 + θ / 3) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα_lo.le (by linarith [Real.pi_pos]) hα_hi.le
    have hc_hi : Real.cos (Real.pi / 6 + θ / 3) ≤ 1 := Real.cos_le_one _
    rw [Real.cos_pi_div_three] at hc_lo
    constructor <;> linarith
  have hq_mem : q ∈ Set.Icc (1 : ℝ) 2 := ⟨hq1.le, hq2.le⟩
  have heq : q' = q := phi_strictAntiOn.injOn hq'_mem hq_mem hq'_phi
  rw [hg]
  exact heq

private lemma summable_cSeq : Summable cSeq := by
  refine summable_of_sum_le (c := Real.sqrt 3 - 1) cSeq_nonneg ?_
  intro u
  have hbound : ∀ t : ℝ, 0 < t → t < 1 → ∑ m ∈ u, cSeq m * t ^ m ≤ Real.sqrt 3 - 1 := by
    intro t ht0 ht1
    have ht_abs : |t| < 1 := by rwa [abs_of_pos ht0]
    have hsum := summable_cSeq_pow ht_abs
    have hle : ∑ m ∈ u, cSeq m * t ^ m ≤ ∑' m : ℕ, cSeq m * t ^ m :=
      hsum.sum_le_tsum u (fun m _ => mul_nonneg (cSeq_nonneg m) (pow_nonneg ht0.le m))
    have hgt1 : 1 ≤ gFun t := by
      let θ : ℝ := Real.arcsin t
      have hθ : |θ| < Real.pi / 2 := by
        rw [abs_lt]
        exact ⟨(Real.neg_pi_div_two_lt_arcsin).mpr (by linarith),
          (Real.arcsin_lt_pi_div_two).mpr ht1⟩
      have hsinθ : Real.sin θ = t := Real.sin_arcsin (by linarith) ht1.le
      rw [← hsinθ, gFun_sin_eq hθ]
      have hα_lo : 0 ≤ Real.pi / 6 + θ / 3 := by linarith [(abs_lt.mp hθ).1, Real.pi_pos]
      have hα_hi : Real.pi / 6 + θ / 3 ≤ Real.pi / 3 := by linarith [(abs_lt.mp hθ).2, Real.pi_pos]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi hα_lo (by linarith [Real.pi_pos]) hα_hi
      rw [Real.cos_pi_div_three] at hc
      linarith
    unfold gFun at hgt1
    linarith
  have htend : Tendsto (fun t : ℝ => ∑ m ∈ u, cSeq m * t ^ m) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ m ∈ u, cSeq m)) := by
    have hcont : Continuous (fun t : ℝ => ∑ m ∈ u, cSeq m * t ^ m) :=
      continuous_finsetSum u (fun m _ => continuous_const.mul (continuous_pow m))
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
  exact hbound t ht.1 ht.2

private lemma tsum_cSeq_eq : ∑' m : ℕ, cSeq m = Real.sqrt 3 - 1 := by
  have htend1 : Tendsto (fun t : ℝ => ∑' m : ℕ, cSeq m * t ^ m) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑' m : ℕ, cSeq m)) := by
    refine tendsto_tsum_of_dominated_convergence summable_cSeq ?_ ?_
    · intro m
      have hcont : Continuous (fun t : ℝ => cSeq m * t ^ m) :=
        continuous_const.mul (continuous_pow m)
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht m
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cSeq_nonneg m), abs_pow, abs_of_pos ht.1]
      have hpow : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      have hc0 := cSeq_nonneg m
      nlinarith
  have htend2 : Tendsto (fun t : ℝ => Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin t / 3))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.sqrt 3 - 1)) := by
    have hcont : Continuous (fun t : ℝ => Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin t / 3)) :=
      continuous_const.sub (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.add (Real.continuous_arcsin.div_const 3))))
    have hval : Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin 1 / 3) = Real.sqrt 3 - 1 := by
      rw [Real.arcsin_one]
      have hangle : Real.pi / 6 + Real.pi / 2 / 3 = Real.pi / 3 := by ring
      rw [hangle, Real.cos_pi_div_three]
      ring
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ => ∑' m : ℕ, cSeq m * t ^ m) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (fun t : ℝ => Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin t / 3)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hθ : |Real.arcsin t| < Real.pi / 2 := by
      rw [abs_lt]
      exact ⟨(Real.neg_pi_div_two_lt_arcsin).mpr (by linarith [ht.1]),
        (Real.arcsin_lt_pi_div_two).mpr ht.2⟩
    have hsin : Real.sin (Real.arcsin t) = t := Real.sin_arcsin (by linarith [ht.1]) ht.2.le
    have hg := gFun_sin_eq hθ
    rw [hsin] at hg
    unfold gFun at hg
    linarith
  exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)

private lemma hadamard_pow_posSemidef {H : FaceMatrix} (hH : H.PosSemidef) :
    ∀ m : ℕ, (Matrix.of (fun i j => (H i j) ^ m) : FaceMatrix).PosSemidef
  | 0 => by
    have h1 : (Matrix.of (fun _ _ : Fin 4 => (1 : ℝ))).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j; simp
      · intro x
        have hval : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin 4 => (1 : ℝ))).mulVec x =
            (∑ i : Fin 4, x i) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
          ring
        rw [hval]
        positivity
    simpa using h1
  | m + 1 => by
    have ih := hadamard_pow_posSemidef hH m
    have heq : (Matrix.of (fun i j => (H i j) ^ (m + 1)) : FaceMatrix) =
        (Matrix.of (fun i j => (H i j) ^ m) : FaceMatrix) ⊙ H := by
      ext i j
      simp [pow_succ]
    rw [heq]
    exact ih.hadamard hH

private lemma K_neg_def_on_perp (K : FaceMatrix) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (z : Fin 4 → ℝ) (hz_ne : z ≠ 0) (hz_sum : ∑ i : Fin 4, z i = 0) :
    z ⬝ᵥ K.mulVec z < 0 := by
  let H := normalGram K
  have hK_entry : ∀ i j : Fin 4, K i j = Real.sqrt 3 - ∑' m : ℕ, cSeq m * (H i j) ^ m := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hH1 : H i i = 1 := by simp [H, normalGram, hd]; norm_num
      rw [hd i, hH1]
      simp only [one_pow, mul_one, tsum_cSeq_eq]
      ring
    · have h1 := (ho i j hij).1
      have h2 := (ho i j hij).2
      have hg := gFun_phi_eq h1 h2
      simpa [H, normalGram_apply, gFun] using hg.symm
  have hsum_ij : ∀ i j : Fin 4, Summable (fun m : ℕ => cSeq m * (z i * (H i j) ^ m * z j)) := by
    intro i j
    have habs : |H i j| ≤ 1 := by
      by_cases hij : i = j
      · subst hij; simp [H, normalGram, hd]; norm_num
      · have hm := phi_mem_Ioo (ho i j hij).1 (ho i j hij).2
        exact abs_le.mpr ⟨hm.1.le, hm.2.le⟩
    refine Summable.of_norm_bounded (summable_cSeq.mul_left (|z i| * |z j|)) ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (cSeq_nonneg m), abs_pow]
    have hpow : |H i j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
    have hc0 := cSeq_nonneg m
    have hz0 : 0 ≤ |z i| * |z j| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow hz0]
  have hsum_quad : Summable (fun m : ℕ => cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z)) := by
    have hfin : Summable (fun m : ℕ => ∑ i : Fin 4, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j)) :=
      summable_sum fun i _ => summable_sum fun j _ => hsum_ij i j
    have hEq : (fun m : ℕ => ∑ i : Fin 4, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j)) =
        (fun m : ℕ => cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z)) := by
      ext m
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [← hEq]
  have hquad_eq : z ⬝ᵥ K.mulVec z =
      -(∑' m : ℕ, cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z)) := by
    have h1 : z ⬝ᵥ K.mulVec z = ∑ i : Fin 4, ∑ j : Fin 4, z i * K i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 : ∑ i : Fin 4, ∑ j : Fin 4, z i * K i j * z j =
        Real.sqrt 3 * (∑ i : Fin 4, z i) ^ 2 -
          ∑ i : Fin 4, ∑ j : Fin 4, ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j) := by
      have hterm : ∀ i j : Fin 4, z i * K i j * z j =
          Real.sqrt 3 * (z i * z j) - ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j) := by
        intro i j
        rw [hK_entry i j]
        have hscale : z i * (∑' m : ℕ, cSeq m * (H i j) ^ m) * z j =
            ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j) := by
          rw [mul_comm (z i), mul_assoc, ← tsum_mul_right]
          congr 1; ext m; ring
        linarith [show z i * (Real.sqrt 3 - ∑' m : ℕ, cSeq m * (H i j) ^ m) * z j =
            Real.sqrt 3 * (z i * z j) - z i * (∑' m : ℕ, cSeq m * (H i j) ^ m) * z j by ring]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      simp only [Fin.sum_univ_four]
      ring
    rw [h2, hz_sum, sq, mul_zero, mul_zero, zero_sub]
    congr 1
    calc ∑ i : Fin 4, ∑ j : Fin 4, ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j)
        = ∑ i : Fin 4, ∑' m : ℕ, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (Summable.tsum_finsetSum (fun j _ => hsum_ij i j)).symm
      _ = ∑' m : ℕ, ∑ i : Fin 4, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j) :=
          (Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hsum_ij i j)).symm
      _ = ∑' m : ℕ, cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z) := by
          congr 1
          ext m
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z) := by
    intro m
    refine mul_nonneg (cSeq_nonneg m) ?_
    have hpsd := (hadamard_pow_posSemidef hp m).dotProduct_mulVec_nonneg z
    simpa using hpsd
  have hle_m1 : cSeq 1 * (z ⬝ᵥ H.mulVec z) ≤
      ∑' m : ℕ, cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z) := by
    have h1 := hsum_quad.le_tsum 1 (fun m _ => hterm_nonneg m)
    have hEq1 : (Matrix.of (fun i j => (H i j) ^ 1) : FaceMatrix) = H := by
      ext i j; simp
    rwa [hEq1] at h1
  have hHz_pos : 0 < z ⬝ᵥ H.mulVec z := by
    have hnn : 0 ≤ z ⬝ᵥ H.mulVec z := by simpa using hp.dotProduct_mulVec_nonneg z
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    have hHz0 : H.mulVec z = 0 := (hp.dotProduct_mulVec_zero_iff z).mp (by simpa using hzero.symm)
    have hS_ne : S ≠ 0 := fun h => by have := hS 0; simp [h] at this
    obtain ⟨c, hc⟩ := ker_eq_span_of_rank_three H hr S hS_ne hker z hHz0
    have hsum_c : c * ∑ i : Fin 4, S i = 0 := by
      have : ∑ i : Fin 4, z i = c * ∑ i : Fin 4, S i := by
        simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      linarith
    have hS_sum : 0 < ∑ i : Fin 4, S i := Finset.sum_pos (fun i _ => hS i) Finset.univ_nonempty
    have hc0 : c = 0 := by nlinarith
    exact hz_ne (by rw [hc, hc0, zero_smul])
  have hc1_pos : (0 : ℝ) < cSeq 1 := cSeq_pos 1 le_rfl
  linarith [mul_pos hc1_pos hHz_pos]

-- ### Section 3: Computable Integer Polynomial and Bernstein Positivity Toolkit

private abbrev Poly1 := List ℤ

private def p1Eval (p : Poly1) (x : ℝ) : ℝ :=
  p.foldr (fun c acc => (c : ℝ) + x * acc) 0

private def p1Add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: p1Add p q

private def p1Neg (p : Poly1) : Poly1 := p.map (- ·)

private def p1Sub (p q : Poly1) : Poly1 := p1Add p (p1Neg q)

private def p1Scale (c : ℤ) (p : Poly1) : Poly1 :=
  if c = 0 then [] else p.map (c * ·)

private def p1Mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q => p1Add (p1Scale a q) (0 :: p1Mul p q)

private def p1Pow (p : Poly1) : ℕ → Poly1
  | 0 => [1]
  | n + 1 => p1Mul p (p1Pow p n)

private def p1Trim (p : Poly1) : Poly1 :=
  (p.reverse.dropWhile (· == 0)).reverse

private lemma p1Eval_nil (x : ℝ) : p1Eval [] x = 0 := rfl

private lemma p1Eval_cons (a : ℤ) (p : Poly1) (x : ℝ) :
    p1Eval (a :: p) x = (a : ℝ) + x * p1Eval p x := rfl

private lemma p1Eval_add (p q : Poly1) (x : ℝ) :
    p1Eval (p1Add p q) x = p1Eval p x + p1Eval q x := by
  induction p generalizing q with
  | nil => simp [p1Add, p1Eval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, p1Eval_nil]
    | cons b q =>
      simp only [p1Add, p1Eval_cons, Int.cast_add, ih]
      ring

private lemma p1Eval_neg (p : Poly1) (x : ℝ) : p1Eval (p1Neg p) x = -(p1Eval p x) := by
  induction p with
  | nil => simp [p1Neg, p1Eval_nil]
  | cons a p ih =>
    rw [p1Neg, List.map_cons, p1Eval_cons, Int.cast_neg, p1Eval_cons]
    have : p1Eval (List.map (fun x => -x) p) x = -(p1Eval p x) := ih
    rw [this]
    ring

private lemma p1Eval_sub (p q : Poly1) (x : ℝ) :
    p1Eval (p1Sub p q) x = p1Eval p x - p1Eval q x := by
  rw [p1Sub, p1Eval_add, p1Eval_neg, sub_eq_add_neg]

private lemma p1Eval_scale (c : ℤ) (p : Poly1) (x : ℝ) :
    p1Eval (p1Scale c p) x = (c : ℝ) * p1Eval p x := by
  unfold p1Scale
  split_ifs with hc
  · subst hc; simp [p1Eval_nil]
  · induction p with
    | nil => simp [p1Eval_nil]
    | cons a p ih =>
      simp only [List.map_cons, p1Eval_cons, Int.cast_mul, ih]
      ring

private lemma p1Eval_mul (p q : Poly1) (x : ℝ) :
    p1Eval (p1Mul p q) x = p1Eval p x * p1Eval q x := by
  induction p with
  | nil => simp [p1Mul, p1Eval_nil]
  | cons a p ih =>
    simp only [p1Mul, p1Eval_add, p1Eval_scale, p1Eval_cons, ih, Int.cast_zero, zero_add]
    ring

private lemma p1Eval_pow (p : Poly1) (n : ℕ) (x : ℝ) :
    p1Eval (p1Pow p n) x = (p1Eval p x) ^ n := by
  induction n with
  | zero => simp [p1Pow, p1Eval_cons, p1Eval_nil]
  | succ n ih => simp [p1Pow, p1Eval_mul, ih, pow_succ']

private lemma p1Eval_append (p q : Poly1) (x : ℝ) :
    p1Eval (p ++ q) x = p1Eval p x + x ^ p.length * p1Eval q x := by
  induction p with
  | nil => simp [p1Eval_nil]
  | cons a p ih =>
    simp only [List.cons_append, p1Eval_cons, List.length_cons, ih, pow_succ']
    ring

private lemma p1Eval_trim (p : Poly1) (x : ℝ) : p1Eval (p1Trim p) x = p1Eval p x := by
  unfold p1Trim
  have hdrop : ∀ l : List ℤ, p1Eval (l.dropWhile (· == 0)).reverse x = p1Eval l.reverse x := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons,
          p1Eval_append, p1Eval_cons, p1Eval_nil, Int.cast_zero, mul_zero, add_zero]
        exact ih
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne]
  simpa [List.reverse_reverse] using hdrop p.reverse

private lemma p1Eval_eq_sum (p : Poly1) (x : ℝ) :
    p1Eval p x = ∑ i ∈ Finset.range p.length, ((p.getD i 0 : ℤ) : ℝ) * x ^ i := by
  induction p with
  | nil => simp [p1Eval_nil]
  | cons a p ih =>
    rw [p1Eval_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

/-- Exact integer scaled Bernstein expansion on `[0, 1]` of degree `n`:
`p1Eval p x = ∑ i ≤ n, (bern1Coeff n p i : ℝ) * x ^ i * (1 - x) ^ (n - i)`. -/
private def bern1Coeff (n : ℕ) (p : Poly1) (i : ℕ) : ℤ :=
  (List.range (i + 1)).foldl
    (fun acc a => acc + p.getD a 0 * ((Nat.choose (n - a) (i - a) : ℕ) : ℤ)) 0

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma bern1Coeff_eq_sum (n : ℕ) (p : Poly1) (i : ℕ) :
    (bern1Coeff n p i : ℝ) =
      ∑ a ∈ Finset.range (i + 1), ((p.getD a 0 : ℤ) : ℝ) * ((Nat.choose (n - a) (i - a) : ℕ) : ℝ) := by
  unfold bern1Coeff
  rw [foldl_add_eq_sum, zero_add, list_range_map_sum]
  push_cast
  rfl

private lemma pow_eq_bern_sum (n a : ℕ) (ha : a ≤ n) (x : ℝ) :
    x ^ a = ∑ i ∈ Finset.Icc a n, ((Nat.choose (n - a) (i - a) : ℕ) : ℝ) * x ^ i * (1 - x) ^ (n - i) := by
  have hpow : (x + (1 - x)) ^ (n - a) = 1 := by ring_nf
  have hbin := add_pow x (1 - x) (n - a)
  rw [hpow] at hbin
  have h1 : x ^ a = ∑ j ∈ Finset.range (n - a + 1),
      ((Nat.choose (n - a) j : ℕ) : ℝ) * x ^ (a + j) * (1 - x) ^ (n - a - j) := by
    calc x ^ a = x ^ a * 1 := (mul_one _).symm
      _ = x ^ a * ∑ j ∈ Finset.range (n - a + 1),
            x ^ j * (1 - x) ^ (n - a - j) * ((Nat.choose (n - a) j : ℕ) : ℝ) := by rw [← hbin]
      _ = ∑ j ∈ Finset.range (n - a + 1),
            ((Nat.choose (n - a) j : ℕ) : ℝ) * x ^ (a + j) * (1 - x) ^ (n - a - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [h1]
  refine Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp [show a + j - a = j by omega, show n - (a + j) = n - a - j by omega]

private lemma p1Eval_eq_bern1_sum (n : ℕ) (p : Poly1) (hlen : p.length ≤ n + 1) (x : ℝ) :
    p1Eval p x = ∑ i ∈ Finset.range (n + 1), (bern1Coeff n p i : ℝ) * x ^ i * (1 - x) ^ (n - i) := by
  rw [p1Eval_eq_sum]
  have hpad : ∑ a ∈ Finset.range p.length, ((p.getD a 0 : ℤ) : ℝ) * x ^ a =
      ∑ a ∈ Finset.range (n + 1), ((p.getD a 0 : ℤ) : ℝ) * x ^ a := by
    refine Finset.sum_subset (Finset.range_mono hlen) fun a _ ha => ?_
    rw [Finset.mem_range, not_lt] at ha
    have hnone : p[a]? = none := List.getElem?_eq_none ha
    simp [List.getD_eq_getElem?_getD, hnone]
  rw [hpad]
  have hstep1 : ∑ a ∈ Finset.range (n + 1), ((p.getD a 0 : ℤ) : ℝ) * x ^ a =
      ∑ a ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if a ≤ i then ((p.getD a 0 : ℤ) : ℝ) * ((Nat.choose (n - a) (i - a) : ℕ) : ℝ) *
          x ^ i * (1 - x) ^ (n - i) else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [pow_eq_bern_sum n a (by omega) x, Finset.mul_sum]
    have hfilter : (Finset.range (n + 1)).filter (fun i => a ≤ i) = Finset.Icc a n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilter]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [bern1Coeff_eq_sum, Finset.sum_mul, Finset.sum_mul]
  have hfilter : (Finset.range (n + 1)).filter (fun a => a ≤ i) = Finset.range (i + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hfilter]

/-- Shift `p(x)` to `D^d * p(a/D + (b - a)/D * u)` as an exact integer polynomial in `u`,
so `x = (a + (b - a) * u) / D` with `u ∈ [0, 1]` corresponds to `x ∈ [a/D, b/D]`. -/
private def p1Shift (p : Poly1) (a b D : ℤ) : Poly1 :=
  let d := p.length - 1
  (List.range p.length).foldl
    (fun acc k =>
      let c := p.getD k 0
      if c = 0 then acc
      else p1Add acc (p1Scale (c * D ^ (d - k)) (p1Pow [a, b - a] k)))
    []

private lemma p1Eval_shift (p : Poly1) (a b D : ℤ) (hD : (D : ℝ) ≠ 0) (u : ℝ) :
    p1Eval (p1Shift p a b D) u =
      (D : ℝ) ^ (p.length - 1) * p1Eval p (((a : ℝ) + ((b : ℝ) - (a : ℝ)) * u) / (D : ℝ)) := by
  unfold p1Shift
  set d := p.length - 1
  have hfold : ∀ (l : List ℕ) (init : Poly1),
      p1Eval (l.foldl (fun acc k =>
        let c := p.getD k 0
        if c = 0 then acc
        else p1Add acc (p1Scale (c * D ^ (d - k)) (p1Pow [a, b - a] k))) init) u =
      p1Eval init u + (l.map (fun k =>
        ((p.getD k 0 : ℤ) : ℝ) * (D : ℝ) ^ (d - k) * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * u) ^ k)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons k l ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs with hc
      · rw [hc]; simp
      · rw [p1Eval_add, p1Eval_scale, p1Eval_pow]
        have hlin : p1Eval [a, b - a] u = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * u := by
          simp [p1Eval_cons, p1Eval_nil]; ring
        rw [hlin]
        push_cast
        ring
  rw [hfold, p1Eval_nil, zero_add, list_range_map_sum, p1Eval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkd : k ≤ d := by omega
  rw [div_pow]
  have hpowD : (D : ℝ) ^ d = (D : ℝ) ^ (d - k) * (D : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkd]
  rw [hpowD]
  have hDk : (D : ℝ) ^ k ≠ 0 := pow_ne_zero k hD
  field_simp [hDk]

private def p1BernAllPosOn (p : Poly1) (a b D : ℤ) : Bool :=
  let q := p1Shift p a b D
  let n := p.length - 1
  (q.length ≤ n + 1) && (List.range (n + 1)).all (fun i => decide (0 < bern1Coeff n q i))

private def p1BernAllNegOn (p : Poly1) (a b D : ℤ) : Bool :=
  p1BernAllPosOn (p1Neg p) a b D

private lemma p1Eval_pos_of_bern1 {p : Poly1} {a b D : ℤ}
    (hD : 0 < D) (hab : a < b)
    (hcert : p1BernAllPosOn p a b D = true)
    {x : ℝ} (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x ≤ (b : ℝ) / (D : ℝ)) :
    0 < p1Eval p x := by
  unfold p1BernAllPosOn at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨hlen, hall⟩
  set n := p.length - 1
  set q := p1Shift p a b D
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  let u : ℝ := ((D : ℝ) * x - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have hu0 : 0 ≤ u := by
    dsimp [u]
    apply div_nonneg _ (sub_pos.mpr habR).le
    have := (div_le_iff₀ hDR).mp hlo
    linarith
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one (sub_pos.mpr habR)]
    have := (le_div_iff₀ hDR).mp hhi
    linarith
  have hx : ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * u) / (D : ℝ) = x := by
    dsimp [u]
    have hba : (b : ℝ) - (a : ℝ) ≠ 0 := (sub_pos.mpr habR).ne'
    field_simp [hba, hDR.ne']
    ring
  have hshift := p1Eval_shift p a b D hDR.ne' u
  rw [hx] at hshift
  have hq_pos : 0 < p1Eval q u := by
    rw [p1Eval_eq_bern1_sum n q hlen u]
    have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ (bern1Coeff n q i : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
      intro i hi
      have hpos : (0 : ℝ) < (bern1Coeff n q i : ℝ) := by
        exact_mod_cast hall i (Finset.mem_range.mp hi)
      have h1u : 0 ≤ 1 - u := by linarith
      positivity
    have hsum_pos : 0 < ∑ i ∈ Finset.range (n + 1), (bern1Coeff n q i : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
      by_cases hu_eq0 : u = 0
      · rw [hu_eq0]
        refine Finset.sum_pos' (by simpa [hu_eq0] using hnn) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have hpos : (0 : ℝ) < (bern1Coeff n q 0 : ℝ) := by exact_mod_cast hall 0 (by omega)
        simp [hpos]
      · by_cases hu_eq1 : u = 1
        · rw [hu_eq1]
          refine Finset.sum_pos' (by simpa [hu_eq1] using hnn) ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
          have hpos : (0 : ℝ) < (bern1Coeff n q n : ℝ) := by exact_mod_cast hall n (by omega)
          simp [hpos]
        · have hu_gt0 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq0)
          have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hu_eq1
          refine Finset.sum_pos' hnn ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          have hpos : (0 : ℝ) < (bern1Coeff n q 0 : ℝ) := by exact_mod_cast hall 0 (by omega)
          have h1u : 0 < 1 - u := by linarith
          positivity
    exact hsum_pos
  have hDpow : 0 < (D : ℝ) ^ n := pow_pos hDR n
  nlinarith

private lemma p1Eval_neg_of_bern1 {p : Poly1} {a b D : ℤ}
    (hD : 0 < D) (hab : a < b)
    (hcert : p1BernAllNegOn p a b D = true)
    {x : ℝ} (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x ≤ (b : ℝ) / (D : ℝ)) :
    p1Eval p x < 0 := by
  have hpos := p1Eval_pos_of_bern1 hD hab hcert hlo hhi
  rw [p1Eval_neg] at hpos
  linarith

-- #### Bivariate integer polynomials `Poly2 := List Poly1` (`ℤ[t][x]`)

private abbrev Poly2 := List Poly1

private def p2Eval (p : Poly2) (t x : ℝ) : ℝ :=
  p.foldr (fun c acc => p1Eval c t + x * acc) 0

private def p2Add : Poly2 → Poly2 → Poly2
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p1Add a b :: p2Add p q

private def p2Neg (p : Poly2) : Poly2 := p.map p1Neg

private def p2Sub (p q : Poly2) : Poly2 := p2Add p (p2Neg q)

private def p2Scale1 (c : Poly1) (p : Poly2) : Poly2 :=
  p.map (p1Mul c)

private def p2ScaleZ (c : ℤ) (p : Poly2) : Poly2 :=
  if c = 0 then [] else p.map (p1Scale c)

private def p2Mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | a :: p, q => p2Add (p2Scale1 a q) ([] :: p2Mul p q)

private lemma p2Eval_nil (t x : ℝ) : p2Eval [] t x = 0 := rfl

private lemma p2Eval_cons (a : Poly1) (p : Poly2) (t x : ℝ) :
    p2Eval (a :: p) t x = p1Eval a t + x * p2Eval p t x := rfl

private lemma p2Eval_add (p q : Poly2) (t x : ℝ) :
    p2Eval (p2Add p q) t x = p2Eval p t x + p2Eval q t x := by
  induction p generalizing q with
  | nil => simp [p2Add, p2Eval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add, p2Eval_nil]
    | cons b q =>
      simp only [p2Add, p2Eval_cons, p1Eval_add, ih]
      ring

private lemma p2Eval_neg (p : Poly2) (t x : ℝ) : p2Eval (p2Neg p) t x = -(p2Eval p t x) := by
  induction p with
  | nil => simp [p2Neg, p2Eval_nil]
  | cons a p ih =>
    rw [p2Neg, List.map_cons, p2Eval_cons, p1Eval_neg, p2Eval_cons]
    have : p2Eval (List.map p1Neg p) t x = -(p2Eval p t x) := ih
    rw [this]
    ring

private lemma p2Eval_sub (p q : Poly2) (t x : ℝ) :
    p2Eval (p2Sub p q) t x = p2Eval p t x - p2Eval q t x := by
  rw [p2Sub, p2Eval_add, p2Eval_neg, sub_eq_add_neg]

private lemma p2Eval_scale1 (c : Poly1) (p : Poly2) (t x : ℝ) :
    p2Eval (p2Scale1 c p) t x = p1Eval c t * p2Eval p t x := by
  induction p with
  | nil => simp [p2Scale1, p2Eval_nil]
  | cons a p ih =>
    simp only [p2Scale1, List.map_cons, p2Eval_cons, p1Eval_mul]
    change p1Eval c t * p1Eval a t + x * p2Eval (p2Scale1 c p) t x = _
    rw [ih]
    ring

private lemma p2Eval_scaleZ (c : ℤ) (p : Poly2) (t x : ℝ) :
    p2Eval (p2ScaleZ c p) t x = (c : ℝ) * p2Eval p t x := by
  unfold p2ScaleZ
  split_ifs with hc
  · subst hc; simp [p2Eval_nil]
  · induction p with
    | nil => simp [p2Eval_nil]
    | cons a p ih =>
      simp only [List.map_cons, p2Eval_cons, p1Eval_scale, ih]
      ring

private lemma p2Eval_mul (p q : Poly2) (t x : ℝ) :
    p2Eval (p2Mul p q) t x = p2Eval p t x * p2Eval q t x := by
  induction p with
  | nil => simp [p2Mul, p2Eval_nil]
  | cons a p ih =>
    simp only [p2Mul, p2Eval_add, p2Eval_scale1, p2Eval_cons, p1Eval_nil, zero_add, ih]
    ring

private lemma p2Eval_eq_sum (p : Poly2) (t x : ℝ) :
    p2Eval p t x = ∑ i ∈ Finset.range p.length, p1Eval (p.getD i []) t * x ^ i := by
  induction p with
  | nil => simp [p2Eval_nil]
  | cons a p ih =>
    rw [p2Eval_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

-- #### Trivariate integer polynomials `Poly3 := List Poly2` (`ℤ[z][t][x]`) for Appendix A

private abbrev Poly3 := List Poly2

private def p3Eval (p : Poly3) (z t x : ℝ) : ℝ :=
  p.foldr (fun c acc => p2Eval c z t + x * acc) 0

private def p3Add : Poly3 → Poly3 → Poly3
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p2Add a b :: p3Add p q

private def p3Neg (p : Poly3) : Poly3 := p.map p2Neg

private def p3Sub (p q : Poly3) : Poly3 := p3Add p (p3Neg q)

private def p3Scale2 (c : Poly2) (p : Poly3) : Poly3 := p.map (p2Mul c)

private def p3ScaleZ (c : ℤ) (p : Poly3) : Poly3 :=
  if c = 0 then [] else p.map (p2ScaleZ c)

private def p3Mul : Poly3 → Poly3 → Poly3
  | [], _ => []
  | a :: p, q => p3Add (p3Scale2 a q) ([] :: p3Mul p q)

private def p3Const (c : ℤ) : Poly3 := [[[c]]]
private def p3Z : Poly3 := [[[0, 1]]]
private def p3T : Poly3 := [[[], [1]]]
private def p3X : Poly3 := [[], [[1]]]

private lemma p3Eval_nil (z t x : ℝ) : p3Eval [] z t x = 0 := rfl

private lemma p3Eval_cons (a : Poly2) (p : Poly3) (z t x : ℝ) :
    p3Eval (a :: p) z t x = p2Eval a z t + x * p3Eval p z t x := rfl

private lemma p3Eval_add (p q : Poly3) (z t x : ℝ) :
    p3Eval (p3Add p q) z t x = p3Eval p z t x + p3Eval q z t x := by
  induction p generalizing q with
  | nil => simp [p3Add, p3Eval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [p3Add, p3Eval_nil]
    | cons b q =>
      simp only [p3Add, p3Eval_cons, p2Eval_add, ih]
      ring

private lemma p3Eval_neg (p : Poly3) (z t x : ℝ) : p3Eval (p3Neg p) z t x = -(p3Eval p z t x) := by
  induction p with
  | nil => simp [p3Neg, p3Eval_nil]
  | cons a p ih =>
    rw [p3Neg, List.map_cons, p3Eval_cons, p2Eval_neg, p3Eval_cons]
    have : p3Eval (List.map p2Neg p) z t x = -(p3Eval p z t x) := ih
    rw [this]
    ring

private lemma p3Eval_sub (p q : Poly3) (z t x : ℝ) :
    p3Eval (p3Sub p q) z t x = p3Eval p z t x - p3Eval q z t x := by
  rw [p3Sub, p3Eval_add, p3Eval_neg, sub_eq_add_neg]

private lemma p3Eval_scale2 (c : Poly2) (p : Poly3) (z t x : ℝ) :
    p3Eval (p3Scale2 c p) z t x = p2Eval c z t * p3Eval p z t x := by
  induction p with
  | nil => simp [p3Scale2, p3Eval_nil]
  | cons a p ih =>
    simp only [p3Scale2, List.map_cons, p3Eval_cons, p2Eval_mul]
    change p2Eval c z t * p2Eval a z t + x * p3Eval (p3Scale2 c p) z t x = _
    rw [ih]
    ring

private lemma p3Eval_scaleZ (c : ℤ) (p : Poly3) (z t x : ℝ) :
    p3Eval (p3ScaleZ c p) z t x = (c : ℝ) * p3Eval p z t x := by
  unfold p3ScaleZ
  split_ifs with hc
  · subst hc; simp [p3Eval_nil]
  · induction p with
    | nil => simp [p3Eval_nil]
    | cons a p ih =>
      simp only [List.map_cons, p3Eval_cons, p2Eval_scaleZ, ih]
      ring

private lemma p3Eval_mul (p q : Poly3) (z t x : ℝ) :
    p3Eval (p3Mul p q) z t x = p3Eval p z t x * p3Eval q z t x := by
  induction p with
  | nil => simp [p3Mul, p3Eval_nil]
  | cons a p ih =>
    simp only [p3Mul, p3Eval_add, p3Eval_scale2, p3Eval_cons, p2Eval_nil, zero_add, ih]
    ring

private lemma p3Eval_const (c : ℤ) (z t x : ℝ) : p3Eval (p3Const c) z t x = (c : ℝ) := by
  simp [p3Const, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_Z (z t x : ℝ) : p3Eval p3Z z t x = z := by
  simp [p3Z, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_T (z t x : ℝ) : p3Eval p3T z t x = t := by
  simp [p3T, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_X (z t x : ℝ) : p3Eval p3X z t x = x := by
  simp [p3X, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_eq_sum (p : Poly3) (z t x : ℝ) :
    p3Eval p z t x = ∑ i ∈ Finset.range p.length, p2Eval (p.getD i []) z t * x ^ i := by
  induction p with
  | nil => simp [p3Eval_nil]
  | cons a p ih =>
    rw [p3Eval_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

/-- Exact integer scaled 3D Bernstein coefficient of `p` at `(i, j, k)` for degrees `(nx, nt, nz)`. -/
private def bern3Coeff (nx nt nz : ℕ) (p : Poly3) (i j k : ℕ) : ℤ :=
  (List.range (i + 1)).foldl (fun accA a =>
    let ca := (Nat.choose (nx - a) (i - a) : ℕ)
    let pa := p.getD a []
    accA + (ca : ℤ) * (List.range (j + 1)).foldl (fun accB b =>
      let cb := (Nat.choose (nt - b) (j - b) : ℕ)
      let pab := pa.getD b []
      accB + (cb : ℤ) * bern1Coeff nz pab k) 0) 0

private lemma bern3Coeff_eq_sum (nx nt nz : ℕ) (p : Poly3) (i j k : ℕ) :
    (bern3Coeff nx nt nz p i j k : ℝ) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
          (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) := by
  unfold bern3Coeff
  rw [foldl_add_eq_sum, zero_add]
  have h1 : ∀ a, (List.range (j + 1)).foldl (fun accB b =>
        accB + ((Nat.choose (nt - b) (j - b) : ℕ) : ℤ) * bern1Coeff nz ((p.getD a []).getD b []) k) 0 =
      ∑ b ∈ Finset.range (j + 1),
        ((Nat.choose (nt - b) (j - b) : ℕ) : ℤ) * bern1Coeff nz ((p.getD a []).getD b []) k := by
    intro a
    rw [foldl_add_eq_sum, zero_add, list_range_map_sum]
  rw [list_range_map_sum]
  simp only [h1]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private def p3BoundsOk (nx nt nz : ℕ) (p : Poly3) : Bool :=
  (p.length ≤ nx + 1) &&
    p.all (fun q => (q.length ≤ nt + 1) && q.all (fun r => r.length ≤ nz + 1))

private lemma p3Eval_eq_bern3_sum (nx nt nz : ℕ) (p : Poly3)
    (hb : p3BoundsOk nx nt nz p = true) (z t x : ℝ) :
    p3Eval p z t x =
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        (bern3Coeff nx nt nz p i j k : ℝ) *
          (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) * (z ^ k * (1 - z) ^ (nz - k)) := by
  unfold p3BoundsOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  rcases hb with ⟨hpx, hp_all⟩
  have hpt : ∀ a, (p.getD a []).length ≤ nt + 1 := by
    intro a
    by_cases ha : a < p.length
    · rw [List.getD_eq_getElem _ _ ha]
      exact (hp_all _ (List.getElem_mem ha)).1
    · rw [List.getD_eq_default _ _ (not_lt.mp ha)]; simp
  have hpz : ∀ a b, ((p.getD a []).getD b []).length ≤ nz + 1 := by
    intro a b
    by_cases ha : a < p.length
    · rw [List.getD_eq_getElem _ _ ha]
      have hq := hp_all _ (List.getElem_mem ha)
      by_cases hb' : b < p[a].length
      · rw [List.getD_eq_getElem _ _ hb']
        exact hq.2 _ (List.getElem_mem hb')
      · rw [List.getD_eq_default _ _ (not_lt.mp hb')]; simp
    · rw [List.getD_eq_default _ _ (not_lt.mp ha)]; simp
  rw [p3Eval_eq_sum]
  have hpadX : ∑ a ∈ Finset.range p.length, p2Eval (p.getD a []) z t * x ^ a =
      ∑ a ∈ Finset.range (nx + 1), p2Eval (p.getD a []) z t * x ^ a := by
    refine Finset.sum_subset (Finset.range_mono hpx) fun a _ ha => ?_
    rw [Finset.mem_range, not_lt] at ha
    rw [List.getD_eq_default _ _ ha, p2Eval_nil, zero_mul]
  rw [hpadX]
  have hpadT : ∀ a, p2Eval (p.getD a []) z t =
      ∑ b ∈ Finset.range (nt + 1), p1Eval ((p.getD a []).getD b []) z * t ^ b := by
    intro a
    rw [p2Eval_eq_sum]
    refine Finset.sum_subset (Finset.range_mono (hpt a)) fun b _ hb' => ?_
    rw [Finset.mem_range, not_lt] at hb'
    rw [List.getD_eq_default _ _ hb', p1Eval_nil, zero_mul]
  simp_rw [hpadT]
  have hstep : ∑ a ∈ Finset.range (nx + 1),
      (∑ b ∈ Finset.range (nt + 1), p1Eval ((p.getD a []).getD b []) z * t ^ b) * x ^ a =
      ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1),
        ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
          if a ≤ i ∧ b ≤ j then
            ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
              (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
              (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
              (z ^ k * (1 - z) ^ (nz - k))
          else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb' => ?_
    rw [Finset.mem_range] at hb'
    rw [p1Eval_eq_bern1_sum nz ((p.getD a []).getD b []) (hpz a b) z,
      pow_eq_bern_sum nx a (by omega) x, pow_eq_bern_sum nt b (by omega) t]
    have hfi : (Finset.range (nx + 1)).filter (fun i => a ≤ i) = Finset.Icc a nx := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    have hfj : (Finset.range (nt + 1)).filter (fun j => b ≤ j) = Finset.Icc b nt := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    calc (∑ k ∈ Finset.range (nz + 1),
            (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) * z ^ k * (1 - z) ^ (nz - k)) *
          (∑ j ∈ Finset.Icc b nt, ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) * t ^ j * (1 - t) ^ (nt - j)) *
          (∑ i ∈ Finset.Icc a nx, ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * x ^ i * (1 - x) ^ (nx - i))
        = ∑ i ∈ Finset.Icc a nx, ∑ j ∈ Finset.Icc b nt, ∑ k ∈ Finset.range (nz + 1),
            ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
              (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
              (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
              (z ^ k * (1 - z) ^ (nz - k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
            if a ≤ i ∧ b ≤ j then
              ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
                (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
                (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
                (z ^ k * (1 - z) ^ (nz - k))
            else 0 := by
          rw [← hfi, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hai : a ≤ i
          · simp only [hai, true_and, ↓reduceIte]
            rw [← hfj, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hbj : b ≤ j
            · simp [hbj]
            · simp [hbj]
          · simp [hai]
  rw [hstep]
  let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b i j k =>
    if a ≤ i ∧ b ≤ j then
      ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
        (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
        (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
        (z ^ k * (1 - z) ^ (nz - k))
    else 0
  change ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1),
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        F a b i j k = _
  have hswap1 :
      ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1),
        ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1), F a b i j k =
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1), F a b i j k := by
    have hs1 : ∀ a, ∑ b ∈ Finset.range (nt + 1),
        ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1), F a b i j k =
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        ∑ b ∈ Finset.range (nt + 1), F a b i j k := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [hswap1]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mem_range] at hi hj
  rw [bern3Coeff_eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have hfa : (Finset.range (nx + 1)).filter (fun a => a ≤ i) = Finset.range (i + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hfb : (Finset.range (nt + 1)).filter (fun b => b ≤ j) = Finset.range (j + 1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← hfa, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hai : a ≤ i
  · simp only [hai, true_and, ↓reduceIte, F]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← hfb, Finset.sum_filter]
  · simp [hai, F]

private def p3BernPosCheck (nx nt nz : ℕ) (p : Poly3) (i0 j0 k0 : ℕ) : Bool :=
  p3BoundsOk nx nt nz p &&
    decide (i0 ≤ nx) && decide (j0 ≤ nt) && decide (k0 ≤ nz) &&
    decide (0 < bern3Coeff nx nt nz p i0 j0 k0) &&
    (List.range (nx + 1)).all (fun i =>
      (List.range (nt + 1)).all (fun j =>
        (List.range (nz + 1)).all (fun k =>
          decide (0 ≤ bern3Coeff nx nt nz p i j k))))

private lemma p3Eval_pos_on_cube {nx nt nz i0 j0 k0 : ℕ} {p : Poly3}
    (hcert : p3BernPosCheck nx nt nz p i0 j0 k0 = true)
    {z t x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    0 < p3Eval p z t x := by
  unfold p3BernPosCheck at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hb, hi0⟩, hj0⟩, hk0⟩, hstrict⟩, hall⟩
  rw [p3Eval_eq_bern3_sum nx nt nz p hb z t x]
  have h1x : 0 < 1 - x := by linarith
  have h1t : 0 < 1 - t := by linarith
  have h1z : 0 < 1 - z := by linarith
  refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_)
    ⟨i0, Finset.mem_range.mpr (by omega), ?_⟩
  · have hc : (0 : ℝ) ≤ (bern3Coeff nx nt nz p i j k : ℝ) := by
      exact_mod_cast hall i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
    positivity
  · refine Finset.sum_pos' (fun j hj => Finset.sum_nonneg fun k hk => ?_)
      ⟨j0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hc : (0 : ℝ) ≤ (bern3Coeff nx nt nz p i0 j k : ℝ) := by
        exact_mod_cast hall i0 (by omega) j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
      positivity
    · refine Finset.sum_pos' (fun k hk => ?_) ⟨k0, Finset.mem_range.mpr (by omega), ?_⟩
      · have hc : (0 : ℝ) ≤ (bern3Coeff nx nt nz p i0 j0 k : ℝ) := by
          exact_mod_cast hall i0 (by omega) j0 (by omega) k (Finset.mem_range.mp hk)
        positivity
      · have hc : (0 : ℝ) < (bern3Coeff nx nt nz p i0 j0 k0 : ℝ) := by exact_mod_cast hstrict
        positivity

-- ### Section 4: Isosceles Case (`Theorem 10.1`) and Double-Transposition Case (`Theorem 11.1`)

private def appA_u : Poly3 := p3Mul p3X (p3Add (p3Const 1) p3T)
private def appA_v : Poly3 := p3Mul p3T (p3Mul p3X p3X)
private def appA_D0 : Poly3 := p3Add p3X (p3Const 3)
private def appA_W : Poly3 := p3Mul p3Z (p3Mul p3T (p3Add (p3Mul p3T p3X) (p3Const 3)))

private def appA_N : Poly3 :=
  p3Sub
    (p3Sub
      (p3ScaleZ 2 (p3Mul appA_u (p3Mul (p3Add (p3ScaleZ 2 appA_u) (p3Const 3)) (p3Mul appA_D0 appA_D0))))
      (p3ScaleZ 6 (p3Mul appA_u (p3Mul appA_W appA_D0))))
    (p3Mul appA_v
      (p3Add (p3Add (p3Mul appA_W appA_W) (p3ScaleZ 4 (p3Mul appA_W appA_D0)))
        (p3ScaleZ 11 (p3Mul appA_D0 appA_D0))))

private def appA_C0 : Poly3 :=
  p3Add
    (p3Add
      (p3Mul appA_v (p3Mul (p3Add appA_u (p3Const 5)) appA_D0))
      (p3Mul appA_v (p3Mul (p3Add appA_u (p3Const 1)) appA_W)))
    (p3ScaleZ 2 (p3Mul appA_W (p3Mul appA_u (p3Add appA_u (p3Const 3)))))

private def appA_numE : Poly3 :=
  p3Sub (p3Mul appA_N appA_C0)
    (p3ScaleZ 6
      (p3Mul (p3Add appA_u (p3Const 1))
        (p3Mul (p3Add (p3Add appA_v (p3ScaleZ 2 appA_u)) (p3Const 4))
          (p3Mul appA_v
            (p3Mul (p3Sub appA_D0 appA_W)
              (p3Mul (p3Add appA_D0 appA_W) (p3Add appA_D0 appA_W)))))))

private def appA_E : Poly3 := appA_numE.drop 2

private def appA_B0 : Poly3 :=
  p3Add
    (p3Sub
      (p3Mul (p3Sub (p3Add (p3Mul appA_u appA_u) (p3ScaleZ 3 appA_u)) (p3Const 6))
        (p3Mul appA_D0 appA_D0))
      (p3ScaleZ 6 (p3Mul appA_W appA_D0)))
    (p3ScaleZ 2 (p3Mul appA_v (p3Sub (p3Add (p3Mul appA_W appA_W) (p3Mul appA_W appA_D0))
      (p3Mul appA_D0 appA_D0))))

private def p3BernTerm (nx ix nt it nz iz : ℕ) : Poly3 :=
  let bx : Poly3 := p3ScaleZ ((Nat.choose nx ix : ℕ) : ℤ)
    (p3Mul (List.replicate ix [] ++ [[[1]]])
      ((List.range (nx - ix)).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3X)) (p3Const 1)))
  let bt : Poly3 := p3ScaleZ ((Nat.choose nt it : ℕ) : ℤ)
    (p3Mul ((List.range it).foldl (fun acc _ => p3Mul acc p3T) (p3Const 1))
      ((List.range (nt - it)).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3T)) (p3Const 1)))
  let bz : Poly3 := p3ScaleZ ((Nat.choose nz iz : ℕ) : ℤ)
    (p3Mul ((List.range iz).foldl (fun acc _ => p3Mul acc p3Z) (p3Const 1))
      ((List.range (nz - iz)).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3Z)) (p3Const 1)))
  p3Mul bx (p3Mul bt bz)

private def appA_Q : Poly3 :=
  let terms : List (ℕ × ℕ × ℕ × ℤ) :=
    [ (0, 1, 1, 1852), (0, 2, 1, 983), (0, 3, 1, 3893), (0, 4, 0, 2880),
      (0, 4, 1, 1440), (1, 1, 1, 149), (1, 3, 1, 2864), (1, 4, 0, 6518),
      (2, 0, 1, 3647), (2, 1, 1, 4838), (2, 2, 1, 24258), (2, 4, 0, 5110) ]
  terms.foldl (fun acc ⟨i, j, k, c⟩ => p3Add acc (p3ScaleZ c (p3BernTerm 2 i 4 j 1 k))) []

private def appA_R0 : Poly3 :=
  p3Sub (p3Neg (p3ScaleZ 420 appA_E)) (p3Mul appA_B0 appA_Q)

private lemma appA_numE_div_x2 :
    (appA_numE.getD 0 []).all (fun r => r.all (· == 0)) = true ∧
    (appA_numE.getD 1 []).all (fun r => r.all (· == 0)) = true := by
  decide

private lemma appA_R0_bern_pos :
    p3BernPosCheck 6 9 3 appA_R0 0 1 1 = true := by
  decide

private lemma p3BernTerm_nonneg (nx ix nt it nz iz : ℕ) {z t x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ p3Eval (p3BernTerm nx ix nt it nz iz) z t x := by
  have hpowX : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3X)) (p3Const 1)) z t x =
      (1 - x) ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3X)) init) z t x =
          p3Eval init z t x * (1 - x) ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_sub, p3Eval_const, p3Eval_X,
          List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpowT : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc p3T) (p3Const 1)) z t x = t ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc p3T) init) z t x = p3Eval init z t x * t ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_T, List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpow1T : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3T)) (p3Const 1)) z t x =
      (1 - t) ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3T)) init) z t x =
          p3Eval init z t x * (1 - t) ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_sub, p3Eval_const, p3Eval_T,
          List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpowZ : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc p3Z) (p3Const 1)) z t x = z ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc p3Z) init) z t x = p3Eval init z t x * z ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_Z, List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpow1Z : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3Z)) (p3Const 1)) z t x =
      (1 - z) ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3Z)) init) z t x =
          p3Eval init z t x * (1 - z) ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_sub, p3Eval_const, p3Eval_Z,
          List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hrepX : ∀ n, p3Eval (List.replicate n [] ++ [[[1]]]) z t x = x ^ n := by
    intro n
    induction n with
    | zero => simp [p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, p3Eval_cons, p2Eval_nil, zero_add, ih, pow_succ']
  unfold p3BernTerm
  simp only [p3Eval_mul, p3Eval_scaleZ, hrepX, hpowX, hpowT, hpow1T, hpowZ, hpow1Z]
  have h1x : 0 ≤ 1 - x := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have h1z : 0 ≤ 1 - z := by linarith
  positivity

private lemma appA_Q_nonneg {z t x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ p3Eval appA_Q z t x := by
  unfold appA_Q
  simp only [List.foldl_cons, List.foldl_nil, p3Eval_add, p3Eval_scaleZ, p3Eval_nil, zero_add]
  have hnn : ∀ i j k, 0 ≤ p3Eval (p3BernTerm 2 i 4 j 1 k) z t x :=
    fun i j k => p3BernTerm_nonneg 2 i 4 j 1 k hx0 hx1 ht0 ht1 hz0 hz1
  have h0 := hnn 0 1 1; have h1 := hnn 0 2 1; have h2 := hnn 0 3 1; have h3 := hnn 0 4 0
  have h4 := hnn 0 4 1; have h5 := hnn 1 1 1; have h6 := hnn 1 3 1; have h7 := hnn 1 4 0
  have h8 := hnn 2 0 1; have h9 := hnn 2 1 1; have h10 := hnn 2 2 1; have h11 := hnn 2 4 0
  push_cast
  linarith

private lemma appA_incompatibility {x t z : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hB0 : 0 < p3Eval appA_B0 z t x) (hE : p3Eval appA_numE z t x = 0) : False := by
  have hzero1 : ∀ r : Poly1, r.all (· == 0) = true → p1Eval r z = 0 := by
    intro r hr
    induction r with
    | nil => rfl
    | cons c r ihr =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hr
      rw [p1Eval_cons, hr.1, ihr hr.2]
      simp
  have hzero2 : ∀ q : Poly2, q.all (fun r => r.all (· == 0)) = true → p2Eval q z t = 0 := by
    intro q hq
    induction q with
    | nil => rfl
    | cons r q ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hq
      rw [p2Eval_cons, ih hq.2, hzero1 r hq.1]
      ring
  have hE0 : p3Eval appA_E z t x = 0 := by
    have hdiv := appA_numE_div_x2
    rcases h1 : appA_numE with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp [appA_E, h1, p3Eval_nil]
    · simp [appA_E, h1, p3Eval_nil]
    · have hc0 : p2Eval c0 z t = 0 := hzero2 c0 (by simpa [h1] using hdiv.1)
      have hc1 : p2Eval c1 z t = 0 := hzero2 c1 (by simpa [h1] using hdiv.2)
      rw [h1, p3Eval_cons, hc0, zero_add, p3Eval_cons, hc1, zero_add] at hE
      have hrest : p3Eval rest z t x = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hE).resolve_left hx0.ne')).resolve_left hx0.ne'
      simpa [appA_E, h1] using hrest
  have hR0_pos : 0 < p3Eval appA_R0 z t x :=
    p3Eval_pos_on_cube appA_R0_bern_pos hx0 hx1 ht0 ht1 hz0 hz1
  have hQ_nn : 0 ≤ p3Eval appA_Q z t x :=
    appA_Q_nonneg hx0.le hx1.le ht0.le ht1.le hz0.le hz1.le
  have hR0_eq : p3Eval appA_R0 z t x = -(420 * p3Eval appA_E z t x) - p3Eval appA_B0 z t x * p3Eval appA_Q z t x := by
    unfold appA_R0
    rw [p3Eval_sub, p3Eval_neg, p3Eval_scaleZ, p3Eval_mul]
    push_cast
    ring
  rw [hR0_eq, hE0] at hR0_pos
  nlinarith

private lemma appA_eval_helpers (z t x : ℝ) :
    p3Eval appA_u z t x = x * (1 + t) ∧
    p3Eval appA_v z t x = t * x ^ 2 ∧
    p3Eval appA_D0 z t x = x + 3 ∧
    p3Eval appA_W z t x = z * t * (t * x + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [appA_u, appA_v, appA_D0, appA_W,
      p3Eval_add, p3Eval_mul, p3Eval_const, p3Eval_X, p3Eval_T, p3Eval_Z] <;>
    push_cast <;> ring

private lemma appA_B0_eval_eq (z t x : ℝ) (hx3 : x + 3 ≠ 0) :
    let u := x * (1 + t)
    let v := t * x ^ 2
    let w := z * t * (t * x + 3) / (x + 3)
    p3Eval appA_B0 z t x =
      (x + 3) ^ 2 * (u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1)) := by
  obtain ⟨hu, hv, hD, hW⟩ := appA_eval_helpers z t x
  dsimp only
  simp only [appA_B0, p3Eval_add, p3Eval_sub, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hu, hv, hD, hW]
  push_cast
  field_simp [hx3]

private lemma appA_numE_eval_eq (z t x : ℝ) (hx3 : x + 3 ≠ 0) :
    let u := x * (1 + t)
    let v := t * x ^ 2
    let w := z * t * (t * x + 3) / (x + 3)
    p3Eval appA_numE z t x =
      (x + 3) ^ 3 * ((2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
        (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
        6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2) := by
  obtain ⟨hu, hv, hD, hW⟩ := appA_eval_helpers z t x
  dsimp only
  have hN : p3Eval appA_N z t x =
      (x + 3) ^ 2 * (2 * (x * (1 + t)) * (2 * (x * (1 + t)) + 3 - 3 * (z * t * (t * x + 3) / (x + 3))) -
        (t * x ^ 2) * ((z * t * (t * x + 3) / (x + 3)) ^ 2 + 4 * (z * t * (t * x + 3) / (x + 3)) + 11)) := by
    simp only [appA_N, p3Eval_add, p3Eval_sub, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hu, hv, hD, hW]
    push_cast
    field_simp [hx3]
    ring
  have hC : p3Eval appA_C0 z t x =
      (x + 3) * ((t * x ^ 2) * (x * (1 + t) + 5 + (z * t * (t * x + 3) / (x + 3)) * (x * (1 + t) + 1)) +
        2 * (z * t * (t * x + 3) / (x + 3)) * (x * (1 + t)) * (x * (1 + t) + 3)) := by
    simp only [appA_C0, p3Eval_add, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hu, hv, hD, hW]
    push_cast
    field_simp [hx3]
  simp only [appA_numE, p3Eval_add, p3Eval_sub, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hN, hC, hu, hv, hD, hW]
  push_cast
  field_simp [hx3]

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3

/-- Theorem 10.1 (Isosceles / disphenoid case): when opposite entries of `K` coincide,
two of `(p, q, r)` coincide, yielding four equal cross edges. -/
private lemma isosceles_case (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (d : Fin 4 → ℝ) (_hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hp_eq : K 0 1 = K 2 3) (hq_eq : K 0 2 = K 1 3) (hr_eq : K 0 3 = K 1 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3) := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let p := K 0 1; let q := K 0 2; let r := K 0 3
  have hp1 : 1 < p := (ho 0 1 (by decide)).1
  have hq1 : 1 < q := (ho 0 2 (by decide)).1
  have hr1 : 1 < r := (ho 0 3 (by decide)).1
  have hrowsum : 1 + phi p + phi q + phi r = 0 := by
    have h0 := congrFun hker 0
    have h1 := congrFun hker 1
    have h2 := congrFun hker 2
    have h3 := congrFun hker 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply] at h0 h1 h2 h3
    rw [hd 0, phi_one] at h0
    rw [hd 1, phi_one, hsym 1 0, ← hr_eq, ← hq_eq] at h1
    rw [hd 2, phi_one, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq] at h2
    rw [hd 3, phi_one, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq] at h3
    change 1 * S 0 + phi p * S 1 + phi q * S 2 + phi r * S 3 = 0 at h0
    change phi p * S 0 + 1 * S 1 + phi r * S 2 + phi q * S 3 = 0 at h1
    change phi q * S 0 + phi r * S 1 + 1 * S 2 + phi p * S 3 = 0 at h2
    change phi r * S 0 + phi q * S 1 + phi p * S 2 + 1 * S 3 = 0 at h3
    have hSsum : 0 < S 0 + S 1 + S 2 + S 3 := by linarith [hS 0, hS 1, hS 2, hS 3]
    have htot : (1 + phi p + phi q + phi r) * (S 0 + S 1 + S 2 + S 3) = 0 := by linarith
    nlinarith
  have hH_ones : (normalGram K).mulVec (fun _ => (1 : ℝ)) = 0 := by
    ext i
    revert i
    refine forall_fin4 ?_ ?_ ?_ ?_
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one, hd 0, phi_one]
      exact hrowsum
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one,
        hd 1, phi_one, hsym 1 0, ← hr_eq, ← hq_eq]
      change phi p + 1 + phi r + phi q = 0; linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one,
        hd 2, phi_one, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq]
      change phi q + phi r + 1 + phi p = 0; linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one,
        hd 3, phi_one, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq]
      change phi r + phi q + phi p + 1 = 0; linarith
  have hS_ne : S ≠ 0 := fun h => by have := hS 0; simp [h] at this
  obtain ⟨c, hc⟩ := ker_eq_span_of_rank_three (normalGram K) hr S hS_ne hker (fun _ => 1) hH_ones
  have hS_const : ∀ i, S i = S 0 := by
    have hc_ne : c ≠ 0 := by
      intro h; have := congrFun hc 0; simp [h] at this
    intro i
    have hi := congrFun hc i
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul] at hi h0
    exact mul_left_cancel₀ hc_ne (hi.symm.trans h0)
  have hscale := scale_eq_of_kernel_local K hs S d (by rw [← hreg]; exact hker)
  have hKS_const : ∀ i, (K.mulVec S) i = (1 + p + q + r) * S 0 := by
    refine forall_fin4 ?_ ?_ ?_ ?_
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 0]
      change 1 * S 0 + p * S 0 + q * S 0 + r * S 0 = _; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 1, hsym 1 0, ← hr_eq, ← hq_eq]
      change p * S 0 + 1 * S 0 + r * S 0 + q * S 0 = _; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq]
      change q * S 0 + r * S 0 + 1 * S 0 + p * S 0 = _; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq]
      change r * S 0 + q * S 0 + p * S 0 + 1 * S 0 = _; ring
  let τ := d 0
  have hd_const : ∀ i, d i = τ := by
    intro i
    have h1 := hscale i
    rw [hKS_const i, hKS_const 0] at h1
    have hpos : 0 < (1 + p + q + r) * S 0 := mul_pos (by linarith) (hS 0)
    nlinarith
  let σK := 1 + p + q + r
  have heig : ∀ (v : Fin 4 → ℝ) (u : ℝ),
      (v 0 + v 1 + v 2 + v 3 = 0) →
      (∀ i, (K.mulVec v) i = (2 * u + 2 - σK) * v i) →
      (∀ i, ((normalGram K).mulVec v) i = (2 + 3 * u - u ^ 3) * v i) →
      v 0 = 1 →
      u ^ 3 - 3 * u - 2 + 4 * τ ^ 2 * (2 * u + 2 - σK) ^ 2 = 0 := by
    intro v u hv0 hKv hHv hv_one
    have h0 := congrFun (congrArg (fun M : FaceMatrix => M.mulVec v) hreg) 0
    have hRHS : ((K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K).mulVec v) 0 =
        4 * τ ^ 2 * (2 * u + 2 - σK) ^ 2 * v 0 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      have hKv_eq : K.mulVec v = (2 * u + 2 - σK) • v := by ext i; exact hKv i
      rw [hKv_eq]
      have hM : (((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d).mulVec ((2 * u + 2 - σK) • v)) =
          (4 * τ ^ 2 * (2 * u + 2 - σK)) • v := by
        ext i
        simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, mulVec_diagonal, dotProduct, Fin.sum_univ_four, hd_const,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        have : τ * ((2 * u + 2 - σK) * v 0) + τ * ((2 * u + 2 - σK) * v 1) +
            τ * ((2 * u + 2 - σK) * v 2) + τ * ((2 * u + 2 - σK) * v 3) =
            τ * (2 * u + 2 - σK) * (v 0 + v 1 + v 2 + v 3) := by ring
        rw [this, hv0]
        ring
      rw [hM, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hKv 0]
      ring
    rw [hHv 0, hRHS, hv_one, mul_one, mul_one] at h0
    linarith
  have hcub_p : p ^ 3 - 3 * p - 2 + 4 * τ ^ 2 * (2 * p + 2 - σK) ^ 2 = 0 := by
    let v : Fin 4 → ℝ := ![1, 1, -1, -1]
    refine heig v p (by simp [v]) ?_ ?_ (by simp [v])
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, σK]; change 1 + p - q - r = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 1, hsym 1 0, ← hr_eq, ← hq_eq, σK]
        change p + 1 - r - q = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, σK]
        change q + r - 1 - p = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, σK]
        change r + q - p - 1 = _; ring
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 0, phi_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 1 * 1 + phi p * 1 + phi q * -1 + phi r * -1 = (2 + 3 * p - p ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 1, phi_one,
          hsym 1 0, ← hr_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi p * 1 + 1 * 1 + phi r * -1 + phi q * -1 = (2 + 3 * p - p ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 2, phi_one,
          hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi q * 1 + phi r * 1 + 1 * -1 + phi p * -1 = (2 + 3 * p - p ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 3, phi_one,
          hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi r * 1 + phi q * 1 + phi p * -1 + 1 * -1 = (2 + 3 * p - p ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
  have hcub_q : q ^ 3 - 3 * q - 2 + 4 * τ ^ 2 * (2 * q + 2 - σK) ^ 2 = 0 := by
    let v : Fin 4 → ℝ := ![1, -1, 1, -1]
    refine heig v q (by simp [v]) ?_ ?_ (by simp [v])
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, σK]; change 1 - p + q - r = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 1, hsym 1 0, ← hr_eq, ← hq_eq, σK]
        change p - 1 + r - q = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, σK]
        change q - r + 1 - p = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, σK]
        change r - q + p - 1 = _; ring
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 0, phi_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 1 * 1 + phi p * -1 + phi q * 1 + phi r * -1 = (2 + 3 * q - q ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 1, phi_one,
          hsym 1 0, ← hr_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi p * 1 + 1 * -1 + phi r * 1 + phi q * -1 = (2 + 3 * q - q ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 2, phi_one,
          hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi q * 1 + phi r * -1 + 1 * 1 + phi p * -1 = (2 + 3 * q - q ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 3, phi_one,
          hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi r * 1 + phi q * -1 + phi p * 1 + 1 * -1 = (2 + 3 * q - q ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
  have hcub_r : r ^ 3 - 3 * r - 2 + 4 * τ ^ 2 * (2 * r + 2 - σK) ^ 2 = 0 := by
    let v : Fin 4 → ℝ := ![1, -1, -1, 1]
    refine heig v r (by simp [v]) ?_ ?_ (by simp [v])
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, σK]; change 1 - p - q + r = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 1, hsym 1 0, ← hr_eq, ← hq_eq, σK]
        change p - 1 - r + q = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, σK]
        change q - r - 1 + p = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, σK]
        change r - q - p + 1 = _; ring
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 0, phi_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 1 * 1 + phi p * -1 + phi q * -1 + phi r * 1 = (2 + 3 * r - r ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 1, phi_one,
          hsym 1 0, ← hr_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi p * 1 + 1 * -1 + phi r * -1 + phi q * 1 = (2 + 3 * r - r ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 2, phi_one,
          hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi q * 1 + phi r * -1 + 1 * -1 + phi p * 1 = (2 + 3 * r - r ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 3, phi_one,
          hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi r * 1 + phi q * -1 + phi p * -1 + 1 * 1 = (2 + 3 * r - r ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
  have hcoinc : q = r ∨ p = q ∨ p = r := by
    by_contra h
    push Not at h
    rcases h with ⟨hqr, hpq, hpr⟩
    have hdiff1 : (p - q) * (p ^ 2 + p * q + q ^ 2 - 3 + 16 * τ ^ 2 * (p + q + 2 - σK)) = 0 := by
      linear_combination hcub_p - hcub_q
    have hdiff2 : (p - r) * (p ^ 2 + p * r + r ^ 2 - 3 + 16 * τ ^ 2 * (p + r + 2 - σK)) = 0 := by
      linear_combination hcub_p - hcub_r
    have hlin1 : p ^ 2 + p * q + q ^ 2 - 3 + 16 * τ ^ 2 * (p + q + 2 - σK) = 0 :=
      (mul_eq_zero.mp hdiff1).resolve_left (sub_ne_zero.mpr hpq)
    have hlin2 : p ^ 2 + p * r + r ^ 2 - 3 + 16 * τ ^ 2 * (p + r + 2 - σK) = 0 :=
      (mul_eq_zero.mp hdiff2).resolve_left (sub_ne_zero.mpr hpr)
    have hvieta : (q - r) * (p + q + r + 16 * τ ^ 2) = 0 := by
      linear_combination hlin1 - hlin2
    have hsum0 : p + q + r + 16 * τ ^ 2 = 0 :=
      (mul_eq_zero.mp hvieta).resolve_left (sub_ne_zero.mpr hqr)
    have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
    linarith
  rcases hcoinc with hqr | hpq | hpr
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact hqr
    · simp only [Equiv.Perm.coe_one, id_eq]; rw [← hr_eq]; exact hqr
    · exact hq_eq
  · refine ⟨Equiv.swap (1 : Fin 4) 3, ?_, ?_, ?_⟩
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
        Equiv.swap_apply_right]
      exact hpq.symm
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
        Equiv.swap_apply_left, hsym 3 2, ← hp_eq]
      exact hpq.symm
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
        Equiv.swap_apply_left, Equiv.swap_apply_right, hsym 3 1]
      exact hq_eq
  · refine ⟨Equiv.swap (1 : Fin 4) 2, ?_, ?_, ?_⟩
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
        Equiv.swap_apply_right]
      exact hpr
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_left, Equiv.swap_apply_right, hsym 2 1, ← hr_eq]
      exact hpr
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hp_eq

private lemma two_pairs_delta_identity (P R w a2 b2 k2 : ℝ)
    (hP0 : P ≠ 0) (hR0 : R ≠ 0) (hP2 : P + 2 ≠ 0) (hR2 : R + 2 ≠ 0)
    (h1mw : 1 - w ≠ 0) (h1w : 1 + w ≠ 0)
    (ha2 : a2 = R ^ 2 * (P ^ 2 * (P + 3) - (P * R) * w * (R + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))))
    (hb2 : b2 = P ^ 2 * (R ^ 2 * (R + 3) - (P * R) * w * (P + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))))
    (hk2 : k2 = 4 + 4 * ((P + R) ^ 2 + 3 * (P + R) - 2 * (P * R)) / (3 * (1 + w)) - (P * R) * w / 3) :
    let u := P + R
    let v := P * R
    24 * v * (P + 2) * (R + 2) * (1 - w) * (1 + w) ^ 2 *
      (a2 * (P + 2) - b2 * (R + 2) + k2 * (b2 / (P + 2) - a2 / (R + 2)) -
        ((1 - P) * (P + 2) - (1 - R) * (R + 2)) / 4) =
      -(P - R) * ((2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
        (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
        6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2) := by
  dsimp only
  rw [ha2, hb2, hk2]
  field_simp [hP0, hR0, hP2, hR2, h1mw, h1w]
  ring

private lemma two_pairs_algebra_contra (P R h k a b : ℝ)
    (hR0 : 0 < R) (hRP : R < P) (hP1 : P < 1)
    (hh_ne : h ≠ 0) (hh2_lt : h ^ 2 < P * R) (_hk_pos : 0 < k) (hb0 : 0 < b)
    (hm1 : P ^ 2 * (P + 3) = 8 * a ^ 2 * P ^ 2 + 8 * b ^ 2 * h ^ 2)
    (hm2 : R ^ 2 * (R + 3) = 8 * b ^ 2 * R ^ 2 + 8 * a ^ 2 * h ^ 2)
    (hm3 : (3 * k ^ 2 + h ^ 2 - 12) / 8 = 4 * a ^ 2 * P + 4 * b ^ 2 * R)
    (hp_eq1 : (a * (P + 2) - b * k) ^ 2 = (1 - P) * (P + 2) ^ 2 / 4)
    (hp_eq2 : (a * k - b * (R + 2)) ^ 2 = (1 - R) * (R + 2) ^ 2 / 4)
    (h12 : 12 - k ^ 2 - 3 * h ^ 2 < 0) : False := by
  have hP0 : 0 < P := lt_trans hR0 hRP
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh_ne
  let u := P + R
  let v := P * R
  let w := h ^ 2 / v
  have hv0 : 0 < v := mul_pos hP0 hR0
  have hw0 : 0 < w := div_pos hh2_pos hv0
  have hw1 : w < 1 := (div_lt_one hv0).mpr hh2_lt
  have h1w : 0 < 1 + w := by linarith
  have h1mw : (1 - w : ℝ) ≠ 0 := by linarith
  have hh2_eq : h ^ 2 = v * w := by dsimp [w]; field_simp [hv0.ne']
  have hd1 : P ^ 2 * R ^ 2 - h ^ 4 = v ^ 2 * (1 - w) * (1 + w) := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh2_eq]; dsimp [v]; ring
  have hden_pos : 0 < P ^ 2 * R ^ 2 - h ^ 4 := by
    rw [hd1]
    have h1mw_pos : 0 < 1 - w := by linarith
    positivity
  have ha2_eq : 8 * a ^ 2 = R ^ 2 * (P ^ 2 * (P + 3) - h ^ 2 * (R + 3)) / (P ^ 2 * R ^ 2 - h ^ 4) := by
    rw [eq_div_iff hden_pos.ne']; linear_combination h ^ 2 * hm2 - R ^ 2 * hm1
  have hb2_eq : 8 * b ^ 2 = P ^ 2 * (R ^ 2 * (R + 3) - h ^ 2 * (P + 3)) / (P ^ 2 * R ^ 2 - h ^ 4) := by
    rw [eq_div_iff hden_pos.ne']; linear_combination h ^ 2 * hm1 - P ^ 2 * hm2
  have hw_ub : w < R * (R + 3) / (P * (P + 3)) := by
    have hb2_pos : 0 < 8 * b ^ 2 := by positivity
    rw [hb2_eq, div_pos_iff_of_pos_right hden_pos] at hb2_pos
    have hP2_pos : 0 < P ^ 2 := sq_pos_of_pos hP0
    have hnum_pos : 0 < R ^ 2 * (R + 3) - h ^ 2 * (P + 3) := by nlinarith only [hb2_pos, hP2_pos]
    rw [hh2_eq] at hnum_pos
    rw [lt_div_iff₀ (by positivity)]
    dsimp [v] at hnum_pos
    nlinarith only [hnum_pos, hR0]
  have hk2_eq : k ^ 2 = 4 + 4 * (u ^ 2 + 3 * u - 2 * v) / (3 * (1 + w)) - v * w / 3 := by
    have h1 : 8 * a ^ 2 * P + 8 * b ^ 2 * R = (u ^ 2 + 3 * u - 2 * v) / (1 + w) := by
      rw [ha2_eq, hb2_eq, hh2_eq, hd1]
      dsimp [u, v]
      field_simp [hP0.ne', hR0.ne', h1mw, h1w.ne']
      ring
    have h2 : (3 * k ^ 2 + v * w - 12) = 4 * (8 * a ^ 2 * P + 8 * b ^ 2 * R) := by
      rw [← hh2_eq]; linarith only [hm3]
    rw [h1] at h2
    field_simp [h1w.ne'] at h2 ⊢
    linarith only [h2]
  have hDelta : a ^ 2 * (P + 2) - b ^ 2 * (R + 2) + k ^ 2 * (b ^ 2 / (P + 2) - a ^ 2 / (R + 2)) -
      ((1 - P) * (P + 2) - (1 - R) * (R + 2)) / 4 = 0 := by
    have hP2 : (P + 2 : ℝ) ≠ 0 := by linarith
    have hR2 : (R + 2 : ℝ) ≠ 0 := by linarith
    have h1 : (a * (P + 2) - b * k) ^ 2 / (P + 2) = (1 - P) * (P + 2) / 4 := by
      rw [hp_eq1]; field_simp [hP2]
    have h2 : (a * k - b * (R + 2)) ^ 2 / (R + 2) = (1 - R) * (R + 2) / 4 := by
      rw [hp_eq2]; field_simp [hR2]
    have hsub : (a * (P + 2) - b * k) ^ 2 / (P + 2) - (a * k - b * (R + 2)) ^ 2 / (R + 2) =
        a ^ 2 * (P + 2) - b ^ 2 * (R + 2) + k ^ 2 * (b ^ 2 / (P + 2) - a ^ 2 / (R + 2)) := by
      field_simp [hP2, hR2]; ring
    linarith only [h1, h2, hsub]
  let x : ℝ := P
  let t : ℝ := R / P
  let z : ℝ := w * P * (P + 3) / (R * (R + 3))
  have hx0 : 0 < x := hP0
  have hx1 : x < 1 := hP1
  have ht0 : 0 < t := div_pos hR0 hP0
  have ht1 : t < 1 := (div_lt_one hP0).mpr hRP
  have hz0 : 0 < z := div_pos (by positivity) (by positivity)
  have hz1 : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by positivity)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < P * (P + 3))).mp hw_ub
    linarith
  have hR_xt : R = t * x := by dsimp [t, x]; field_simp [hP0.ne']
  have hu_xt : u = x * (1 + t) := by dsimp [u]; rw [hR_xt]; dsimp [x]; ring
  have hv_xt : v = t * x ^ 2 := by dsimp [v]; rw [hR_xt]; dsimp [x]; ring
  have hw_xtz : w = z * t * (t * x + 3) / (x + 3) := by
    dsimp [z]; rw [hR_xt]
    have hx3 : x + 3 ≠ 0 := by linarith
    have hR3 : t * x * (t * x + 3) ≠ 0 := by positivity
    dsimp [x] at hx3 ⊢
    field_simp [hx3, hR3, hP0.ne']
  have hB0_pos : 0 < p3Eval appA_B0 z t x := by
    have hB_uvw : 0 < u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1) := by
      rw [hk2_eq, hh2_eq] at h12
      have h12' : (12 - (4 + 4 * (u ^ 2 + 3 * u - 2 * v) / (3 * (1 + w)) - v * w / 3) - 3 * (v * w)) * (3 * (1 + w)) < 0 :=
        mul_neg_of_neg_of_pos h12 (by positivity)
      have hsimp : (12 - (4 + 4 * (u ^ 2 + 3 * u - 2 * v) / (3 * (1 + w)) - v * w / 3) - 3 * (v * w)) * (3 * (1 + w)) =
          -4 * (u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1)) := by
        field_simp [h1w.ne']; ring
      linarith only [h12', hsimp]
    have hB_eval : p3Eval appA_B0 z t x =
        (x + 3) ^ 2 * (u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1)) := by
      rw [hu_xt, hv_xt, hw_xtz]
      exact appA_B0_eval_eq z t x (by linarith)
    rw [hB_eval]
    exact mul_pos (by positivity) hB_uvw
  have hE_zero : p3Eval appA_numE z t x = 0 := by
    have hP2 : (P + 2 : ℝ) ≠ 0 := by linarith
    have hR2 : (R + 2 : ℝ) ≠ 0 := by linarith
    have hPR_ne : P - R ≠ 0 := by linarith
    have ha2' : a ^ 2 = R ^ 2 * (P ^ 2 * (P + 3) - (P * R) * w * (R + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))) := by
      have h1 : 8 * a ^ 2 = R ^ 2 * (P ^ 2 * (P + 3) - (P * R) * w * (R + 3)) / ((P * R) ^ 2 * (1 - w) * (1 + w)) := by
        simpa only [hh2_eq, hd1, v] using ha2_eq
      rw [div_mul_eq_div_div_swap, ← h1]; ring
    have hb2' : b ^ 2 = P ^ 2 * (R ^ 2 * (R + 3) - (P * R) * w * (P + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))) := by
      have h1 : 8 * b ^ 2 = P ^ 2 * (R ^ 2 * (R + 3) - (P * R) * w * (P + 3)) / ((P * R) ^ 2 * (1 - w) * (1 + w)) := by
        simpa only [hh2_eq, hd1, v] using hb2_eq
      rw [div_mul_eq_div_div_swap, ← h1]; ring
    have hid := two_pairs_delta_identity P R w (a ^ 2) (b ^ 2) (k ^ 2)
      hP0.ne' hR0.ne' hP2 hR2 h1mw h1w.ne' ha2' hb2' hk2_eq
    have hcomb : 24 * v * (P + 2) * (R + 2) * (1 - w) * (1 + w) ^ 2 *
        (a ^ 2 * (P + 2) - b ^ 2 * (R + 2) + k ^ 2 * (b ^ 2 / (P + 2) - a ^ 2 / (R + 2)) -
          ((1 - P) * (P + 2) - (1 - R) * (R + 2)) / 4) = 0 := by
      rw [hDelta, mul_zero]
    rw [show v = P * R from rfl] at hcomb
    dsimp only at hid
    rw [hid] at hcomb
    have hE_uvw :
        (2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
          (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
        6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2 = 0 :=
      (mul_eq_zero.mp hcomb).resolve_left (neg_ne_zero.mpr hPR_ne)
    have hE_eval : p3Eval appA_numE z t x =
        (x + 3) ^ 3 * ((2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
          (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
          6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2) := by
      rw [hu_xt, hv_xt, hw_xtz]
      exact appA_numE_eval_eq z t x (by linarith)
    rw [hE_eval, hE_uvw, mul_zero]
  exact appA_incompatibility hx0 hx1 ht0 ht1 hz0 hz1 hB0_pos hE_zero

/-- Theorem 11.1 (Double-transposition case `τ = (0 1)(2 3)`): either `q = r` or `p = s`
(which reduces to `isosceles_case`), since `p ≠ s` and `q ≠ r` violate Appendix A. -/
private lemma two_pairs_ordered_impossible (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (d : Fin 4 → ℝ) (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hq_eq : K 0 2 = K 1 3) (hr_eq : K 0 3 = K 1 2)
    (hS01 : S 1 = S 0) (hS23 : S 3 = S 2) (hd01 : d 1 = d 0) (hd23 : d 3 = d 2)
    (hps : K 2 3 < K 0 1) (hqr : K 0 2 ≠ K 0 3) : False := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let p := K 0 1; let q := K 0 2; let r := K 0 3; let s := K 2 3
  let a := d 0; let b := d 2
  have hb0 : 0 < b := hd_pos 2
  have hp1 : 1 < p := (ho 0 1 (by decide)).1
  have hp2 : p < 2 := (ho 0 1 (by decide)).2
  have hs1 : 1 < s := (ho 2 3 (by decide)).1
  have hq1 : 1 < q := (ho 0 2 (by decide)).1
  have hr1 : 1 < r := (ho 0 3 (by decide)).1
  let P := p - 1; let R := s - 1; let h := q - r; let k := q + r
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hRP : R < P := by dsimp [P, R]; linarith
  have hP1 : P < 1 := by dsimp [P]; linarith
  have hP0 : 0 < P := lt_trans hR0 hRP
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hqr
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hh2_lt : h ^ 2 < P * R := by
    let z : Fin 4 → ℝ := ![h, -h, P, -P]
    have hz_ne : z ≠ 0 := by
      intro hz; have := congrFun hz 2; simp [z] at this; linarith
    have hz_sum : ∑ i : Fin 4, z i = 0 := by simp [z, Fin.sum_univ_four]
    have hneg := K_neg_def_on_perp K hd ho hp hr S hS hker z hz_ne hz_sum
    have hval : z ⬝ᵥ K.mulVec z = 2 * P * (h ^ 2 - P * R) := by
      simp only [z, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hd 0, hd 1, hd 2, hd 3,
        hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, ← hq_eq, ← hr_eq]
      dsimp [P, R, h, p, q, r, s]
      ring
    rw [hval] at hneg
    nlinarith only [hneg, hP0]
  have hM_entry : ∀ i j : Fin 4,
      normalGram K i j =
        4 * (K i 0 * a ^ 2 * K 0 j + K i 1 * a ^ 2 * K 1 j + K i 2 * b ^ 2 * K 2 j + K i 3 * b ^ 2 * K 3 j) -
        (K i 0 * a + K i 1 * a + K i 2 * b + K i 3 * b) *
        (a * K 0 j + a * K 1 j + b * K 2 j + b * K 3 j) := by
    intro i j
    have hij := congrFun (congrFun hreg i) j
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four, hd01, hd23,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [a, b]
    ring
  have heq00 := hM_entry 0 0
  have heq01 := hM_entry 0 1
  have heq22 := hM_entry 2 2
  have heq23 := hM_entry 2 3
  have heq02 := hM_entry 0 2
  have heq03 := hM_entry 0 3
  simp only [normalGram_apply, hd 0, hd 1, hd 2, hd 3, phi_one,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, ← hq_eq, ← hr_eq] at heq00 heq01 heq22 heq23 heq02 heq03
  have hm1 : P ^ 2 * (P + 3) = 8 * a ^ 2 * P ^ 2 + 8 * b ^ 2 * h ^ 2 := by
    have h1 := one_sub_phi p
    have h2 : 1 - phi p = 4 * a ^ 2 * (1 - p) ^ 2 + 4 * b ^ 2 * (q - r) ^ 2 := by
      change 1 = _ at heq00; change phi p = _ at heq01; linear_combination heq00 - heq01
    dsimp [P, h, p, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have hm2 : R ^ 2 * (R + 3) = 8 * b ^ 2 * R ^ 2 + 8 * a ^ 2 * h ^ 2 := by
    have h1 := one_sub_phi s
    have h2 : 1 - phi s = 4 * b ^ 2 * (1 - s) ^ 2 + 4 * a ^ 2 * (q - r) ^ 2 := by
      change 1 = _ at heq22; change phi s = _ at heq23; linear_combination heq22 - heq23
    dsimp [R, h, s, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have hm3 : (3 * k ^ 2 + h ^ 2 - 12) / 8 = 4 * a ^ 2 * P + 4 * b ^ 2 * R := by
    have h2 : phi q - phi r = 4 * a ^ 2 * (1 - p) * (q - r) + 4 * b ^ 2 * (q - r) * (1 - s) := by
      change phi q = _ at heq02; change phi r = _ at heq03; linear_combination heq02 - heq03
    have hphi : phi q - phi r = -h * (3 * k ^ 2 + h ^ 2 - 12) / 8 := by
      unfold phi; dsimp [k, h]; ring
    rw [hphi] at h2
    have h3 : h * ((3 * k ^ 2 + h ^ 2 - 12) / 8 - (4 * a ^ 2 * P + 4 * b ^ 2 * R)) = 0 := by
      dsimp [P, R, h]; linarith only [h2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hh_ne)
  have hp_eq1 : (a * (P + 2) - b * k) ^ 2 = (1 - P) * (P + 2) ^ 2 / 4 := by
    have h1 := one_add_phi p
    have h2 : 1 + phi p = 2 * (a * (1 + p) - b * (q + r)) ^ 2 := by
      change 1 = _ at heq00; change phi p = _ at heq01; linear_combination heq00 + heq01
    dsimp [P, k, p, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have hp_eq2 : (a * k - b * (R + 2)) ^ 2 = (1 - R) * (R + 2) ^ 2 / 4 := by
    have h1 := one_add_phi s
    have h2 : 1 + phi s = 2 * (a * (q + r) - b * (1 + s)) ^ 2 := by
      change 1 = _ at heq22; change phi s = _ at heq23; linear_combination heq22 + heq23
    dsimp [R, k, s, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have h12 : 12 - k ^ 2 - 3 * h ^ 2 < 0 := by
    have h0 := congrFun hker 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply,
      hd 0, phi_one, hS01, hS23] at h0
    change 1 * S 0 + phi p * S 0 + phi q * S 2 + phi r * S 2 = 0 at h0
    have h1p : 0 < 1 + phi p := by rw [one_add_phi]; positivity
    have hS0 : 0 < S 0 := hS 0
    have hS2 : 0 < S 2 := hS 2
    have hphi_neg : phi q + phi r < 0 := by nlinarith only [h0, h1p, hS0, hS2]
    have hphi_id : phi q + phi r = k * (12 - k ^ 2 - 3 * h ^ 2) / 8 := by
      unfold phi; dsimp [k, h]; ring
    rw [hphi_id] at hphi_neg
    nlinarith only [hphi_neg, hk_pos]
  exact two_pairs_algebra_contra P R h k a b hR0 hRP hP1 hh_ne hh2_lt hk_pos hb0
    hm1 hm2 hm3 hp_eq1 hp_eq2 h12


private lemma relabel_hypotheses (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (π : Equiv.Perm (Fin 4)) :
    let K' : FaceMatrix := K.submatrix π π
    let S' : Fin 4 → ℝ := S ∘ π
    let d' : Fin 4 → ℝ := d ∘ π
    K'ᵀ = K' ∧ (∀ i, K' i i = 1) ∧ (∀ i j, i ≠ j → 1 < K' i j ∧ K' i j < 2) ∧
    (normalGram K').PosSemidef ∧ (normalGram K').rank = 3 ∧
    (∀ i, 0 < S' i) ∧ (normalGram K').mulVec S' = 0 ∧
    (∀ i, 0 < d' i) ∧
    normalGram K' = K' * ((4 : ℝ) • diagonal (fun i => d' i ^ 2) - vecMulVec d' d') * K' := by
  dsimp only
  have hNG : normalGram (K.submatrix π π) = (normalGram K).submatrix π π := by
    ext i j; simp [normalGram_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hs (π i)) (π j)
    simpa [Matrix.transpose_apply] using this
  · intro i; exact hd (π i)
  · intro i j hij; exact ho (π i) (π j) (π.injective.ne hij)
  · rw [hNG]; exact hp.submatrix π
  · rw [hNG]
    have heq : (normalGram K).submatrix π π =
        Matrix.reindex π.symm π.symm (normalGram K) := by
      ext i j; simp [Matrix.reindex_apply]
    rw [heq, Matrix.rank_reindex]
    exact hr
  · intro i; exact hS (π i)
  · rw [hNG]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
    rw [Equiv.sum_comp π (fun j => normalGram K (π i) j * S j)]
    exact congrFun hker (π i)
  · intro i; exact hd_pos (π i)
  · rw [hNG]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [hreg]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Function.comp_apply]
    rw [← Equiv.sum_comp π (fun k =>
      (∑ x, K (π i) x * (4 * (if x = k then d x ^ 2 else 0) - d x * d k)) * K k (π j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← Equiv.sum_comp π (fun x => K (π i) x * (4 * (if x = π k then d x ^ 2 else 0) - d x * d (π k)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [π.injective.eq_iff]


private lemma two_pairs_case (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hinv : ∀ i j, K ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) i)
                      ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) j) = K i j) :
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3) := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have ht0 : τ 0 = 1 := by decide
  have ht2 : τ 2 = 3 := by decide
  have ht3 : τ 3 = 2 := by decide
  have hq_eq : K 0 2 = K 1 3 := by
    have h := hinv 0 2
    change K (τ 0) (τ 2) = K 0 2 at h
    rw [ht0, ht2] at h
    exact h.symm
  have hr_eq : K 0 3 = K 1 2 := by
    have h := hinv 0 3
    change K (τ 0) (τ 3) = K 0 3 at h
    rw [ht0, ht3] at h
    exact h.symm
  by_cases hqr : K 0 2 = K 0 3
  · refine ⟨1, ?_, ?_, ?_⟩
    · simp [hqr]
    · simp [hqr, hr_eq]
    · simp [hq_eq]
  · have ⟨hSinv, hdinv⟩ := symmetry_inherits_S_and_d K hs hd ho hr S hS hker d hreg τ hinv
    have hS01 : S 1 = S 0 := by simpa [ht0] using hSinv 0
    have hS23 : S 3 = S 2 := by simpa [ht2] using hSinv 2
    have hd01 : d 1 = d 0 := by simpa [ht0] using hdinv 0
    have hd23 : d 3 = d 2 := by simpa [ht2] using hdinv 2
    rcases lt_trichotomy (K 2 3) (K 0 1) with hlt | heq | hgt
    · exact False.elim (two_pairs_ordered_impossible K hs hd ho hp hr S hS hker d hd_pos hreg
        hq_eq hr_eq hS01 hS23 hd01 hd23 hlt hqr)
    · exact isosceles_case K hs hd ho hr S hS hker d hd_pos hreg heq.symm hq_eq hr_eq
    · let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      obtain ⟨hs', hd', ho', hp', hr', hS', hker', hd_pos', hreg'⟩ :=
        relabel_hypotheses K hs hd ho hp hr S d hS hker hd_pos hreg π
      have hp0 : π 0 = 2 := by decide
      have hp1 : π 1 = 3 := by decide
      have hp2 : π 2 = 0 := by decide
      have hp3 : π 3 = 1 := by decide
      have hq_sub : K.submatrix π π 0 2 = K.submatrix π π 1 3 := by simp [hp0, hp1, hp2, hp3, hsym 2 0, hsym 3 1, hq_eq]
      have hr_sub : K.submatrix π π 0 3 = K.submatrix π π 1 2 := by simp [hp0, hp1, hp2, hp3, hsym 2 1, hsym 3 0, hr_eq]
      have hS01' : (S ∘ π) 1 = (S ∘ π) 0 := by simp [hp0, hp1, hS23]
      have hS23' : (S ∘ π) 3 = (S ∘ π) 2 := by simp [hp2, hp3, hS01]
      have hd01' : (d ∘ π) 1 = (d ∘ π) 0 := by simp [hp0, hp1, hd23]
      have hd23' : (d ∘ π) 3 = (d ∘ π) 2 := by simp [hp2, hp3, hd01]
      have hps' : K.submatrix π π 2 3 < K.submatrix π π 0 1 := by simpa [hp0, hp1, hp2, hp3] using hgt
      have hqr' : K.submatrix π π 0 2 ≠ K.submatrix π π 0 3 := by
        simp only [Matrix.submatrix_apply, hp0, hp2, hp3]
        rw [hsym 2 0, hsym 2 1, ← hr_eq]
        exact hqr
      exact False.elim (two_pairs_ordered_impossible _ hs' hd' ho' hp' hr' _ hS' hker' _
        hd_pos' hreg' hq_sub hr_sub hS01' hS23' hd01' hd23' hps' hqr')



private theorem prove_H3 : OMA.R_arxiv_2609_06553_R3.H3 := by
  intro K hs hd ho hp hr hS_ex hm hinv
  obtain ⟨S, hS, hker⟩ := hS_ex
  obtain ⟨d, hd_pos, hreg⟩ := hm
  exact two_pairs_case K hs hd ho hp hr S d hS hker hd_pos hreg hinv

end OMA.Proof_arxiv_2609_06553_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_06553_R3.H3 := OMA.Proof_arxiv_2609_06553_R1_H2.prove_H3
