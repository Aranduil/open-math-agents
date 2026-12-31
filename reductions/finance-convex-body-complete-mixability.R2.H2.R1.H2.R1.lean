import OMAReductions.R_finance_convex_body_complete_mixability_R2_H2_R1
import Mathlib

/-!
# High-dimensional split and parameter-free logarithmic-radius lattice tests for R2.H2.R1.H2

Credit: @Magicalliuning (Liuning Peng), with Google Antigravity and OpenAI Codex.
Original statement by @nlhoahiep. This file targets the higher-dimensional
polytope step (d >= 3) of merged reduction #400843 (R2.H2.R1). Both hypotheses
remain open.

H1 isolates the high-dimensional regime d >= 9000 (matching the threshold of
Fang and Wu, https://zenodo.org/records/25495153, and merged R3.H1).
H2 covers dimensions 3 <= d < 9000 via a purely integer, parameter-free
lattice test with:
- no auxiliary energy weight c0 (unit weight on d * r^2 - sum a_j^2),
- no cut weights (unit weight on every integer affine cut |u . a - t|),
- logarithmic neighborhood radius Nat.clog 2 (d + 1) + 1 instead of linear d + 2,
- nonnegative coordinates 0 <= a_j <= r, and
- arbitrarily tight boundary-to-volume ratio Q * |nearA| <= (Q + 1) * |A|.

Neither measure theory, topology, real numbers, nor convex bodies appear in H2.
Full derivation and equivalence with Wang's problem:
https://github.com/Magicalliuning/math-research-supplements
-/

namespace OMA.R_finance_convex_body_complete_mixability_R2_H2_R1_H2_R1

open OMA.S_finance_convex_body_complete_mixability
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Pointwise RealInnerProductSpace

def H1 : Prop :=
  ∀ d : ℕ, 9000 ≤ d →
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      CompletelyMixable (d + 1) (uniformOn K)

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < 9000 →
    let n := d + 1
    ∀ q : ℕ, 0 < q →
    ∃ Q : ℕ, q ≤ Q ∧
    ∀ A : Finset (Fin d → ℤ), A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1) →
      let rad : ℤ := (Nat.clog 2 (d + 1) : ℤ) + 1
      let nearA := A.biUnion fun a => Fintype.piFinset fun i =>
        Finset.Icc (a i - rad) (a i + rad)
      Q * nearA.card ≤ (Q + 1) * A.card →
      ∀ r : ℤ, (∀ a ∈ nearA, ∀ j, 0 ≤ a j ∧ a j ≤ r) →
      ∀ cuts : List ((Fin d → ℤ) × ℤ),
        ∃ b : Fin n → Fin d → ℤ, (∀ i, b i ∈ nearA) ∧
          (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
            (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
              n * ∑ a ∈ nearA, (r + s * a j + 1)) ∧
          (A.card : ℤ) * ∑ i,
              (((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
                (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
            n * ∑ a ∈ nearA,
              (((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum)

section Helpers

variable {d : ℕ}

private lemma body_prob {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have hpos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)
  have htop : volume K ≠ ∞ := hK.1.measure_lt_top.ne
  constructor
  rw [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hpos.ne' htop]

private lemma body_ae_mem {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    ∀ᵐ x ∂uniformOn K, x ∈ K :=
  (ae_restrict_mem hK.1.measurableSet).filter_mono Measure.smul_absolutelyContinuous.ae_le

private lemma body_int_cont {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    Integrable f (uniformOn K) := by
  have := body_prob hK
  have hi := hf.continuousOn.integrableOn_compact (μ := uniformOn K) hK.1
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (body_ae_mem hK)] at hi

private lemma sample_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) {g : Ω → ℝ} (hgm : Measurable g) (hg : Integrable g P) :
    ∃ ω, p ω ∧ g ω ≤ ∫ t, g t ∂P := by
  by_contra hno
  push Not at hno
  have hlt : ∀ᵐ ω ∂P, 0 < g ω - ∫ t, g t ∂P := hp.mono fun ω hω => sub_pos.mpr (hno ω hω)
  have hnn : 0 ≤ᵐ[P] fun ω => g ω - ∫ t, g t ∂P := hlt.mono fun _ h => h.le
  have hS : MeasurableSet {ω | 0 < g ω - ∫ t, g t ∂P} :=
    measurableSet_lt measurable_const (hgm.sub measurable_const)
  have hsupp : 0 < P (Function.support fun ω => g ω - ∫ t, g t ∂P) := by
    have hsub : {ω | 0 < g ω - ∫ t, g t ∂P} ⊆ Function.support fun ω => g ω - ∫ t, g t ∂P :=
      fun _ h => ne_of_gt h
    have h1 : P {ω | 0 < g ω - ∫ t, g t ∂P} = 1 := by
      rw [← prob_compl_eq_zero_iff hS]
      have hc : P {ω | ¬ (0 < g ω - ∫ t, g t ∂P)} = 0 := ae_iff.mp hlt
      simpa [Set.compl_ofPred] using hc
    calc
      (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = P {ω | 0 < g ω - ∫ t, g t ∂P} := h1.symm
      _ ≤ P (Function.support fun ω => g ω - ∫ t, g t ∂P) := measure_mono hsub
  have hpos : 0 < ∫ ω, (g ω - ∫ t, g t ∂P) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae hnn (hg.sub (integrable_const _))).mpr hsupp
  rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, one_smul, sub_self] at hpos
  exact lt_irrefl 0 hpos

private lemma high_dim_case {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (hcm : CompletelyMixable (d + 1) (uniformOn K))
    {I : Type} [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) :
    let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    ∃ x : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ K) ∧
      (∑ i, x i) = (d + 1) • (∫ z, z ∂uniformOn K) ∧
      (∑ i, f (x i)) ≤ ((d + 1 : ℕ) : ℝ) * ∫ z, f z ∂uniformOn K := by
  intro f
  have := body_prob hK
  obtain ⟨μ, hμ, hmarg, s, hsum⟩ := hcm
  have hid : Integrable (fun z : EuclideanSpace ℝ (Fin d) => z) (uniformOn K) :=
    body_int_cont hK continuous_id
  have hxi (i : Fin (d + 1)) : Integrable (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) => x i) μ := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => z) (μ.map (fun x => x i)) := by
      rwa [hmarg i]
    exact h1.comp_measurable (measurable_pi_apply i)
  have hs_eq : s = (d + 1) • ∫ z, z ∂uniformOn K := by
    have h1 : (∫ x, ∑ i, x i ∂μ) = s := by
      rw [integral_congr_ae hsum, integral_const, probReal_univ, one_smul]
    have h2 : (∫ x, ∑ i, x i ∂μ) = ∑ i : Fin (d + 1), ∫ x, x i ∂μ :=
      integral_finsetSum Finset.univ fun i _ => hxi i
    have h3 (i : Fin (d + 1)) : (∫ x, x i ∂μ) = ∫ z, z ∂uniformOn K := by
      have hm := integral_map (μ := μ) (φ := fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) => x i)
        (f := fun z : EuclideanSpace ℝ (Fin d) => z)
        (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
      rw [hmarg i] at hm
      exact hm.symm
    rw [h2] at h1
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hmem : ∀ᵐ x ∂μ, ∀ i, x i ∈ K :=
    ae_all_iff.mpr fun i =>
      ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hmarg i).symm ▸ body_ae_mem hK)
  have hgood : ∀ᵐ x ∂μ, (∀ i, x i ∈ K) ∧ ∑ i, x i = (d + 1) • ∫ z, z ∂uniformOn K :=
    hmem.and (hs_eq ▸ hsum)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_int : Integrable f (uniformOn K) := body_int_cont hK hf_cont
  have hfi (i : Fin (d + 1)) : Integrable (fun x : Fin (d + 1) → EuclideanSpace ℝ (Fin d) => f (x i)) μ := by
    have h1 : Integrable f (μ.map (fun x => x i)) := by rwa [hmarg i]
    exact h1.comp_measurable (measurable_pi_apply i)
  obtain ⟨x, ⟨hxmem, hxsum⟩, hle⟩ :=
    sample_le hgood (continuous_finsetSum Finset.univ fun i _ => hf_cont.comp (continuous_apply i)).measurable
      (integrable_finsetSum Finset.univ fun i _ => hfi i)
  have hint : (∫ t, ∑ i, f (t i) ∂μ) = ((d + 1 : ℕ) : ℝ) * ∫ z, f z ∂uniformOn K := by
    rw [integral_finsetSum Finset.univ fun i _ => hfi i]
    have h3 (i : Fin (d + 1)) : (∫ t, f (t i) ∂μ) = ∫ z, f z ∂uniformOn K := by
      rw [← hmarg i, integral_map (measurable_pi_apply i).aemeasurable hf_cont.aestronglyMeasurable]
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨x, hxmem, hxsum, hint ▸ hle⟩

private lemma scale_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) + 1 := by positivity

private lemma scale_one (m : ℕ) : (1 : ℝ) ≤ (m : ℝ) + 1 := by simp

private lemma inv_scale_zero : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma nearLog_iff' {A : Finset (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ (A.biUnion fun a => Fintype.piFinset fun i =>
      Finset.Icc (a i - ((Nat.clog 2 (d + 1) : ℤ) + 1)) (a i + ((Nat.clog 2 (d + 1) : ℤ) + 1))) ↔
    ∃ a ∈ A, ∀ i, |z i - a i| ≤ (Nat.clog 2 (d + 1) : ℤ) + 1 := by
  rw [Finset.mem_biUnion]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, abs_le]
  omega

private lemma subset_nearLog' (A : Finset (Fin d → ℤ)) :
    A ⊆ A.biUnion fun a => Fintype.piFinset fun i =>
      Finset.Icc (a i - ((Nat.clog 2 (d + 1) : ℤ) + 1)) (a i + ((Nat.clog 2 (d + 1) : ℤ) + 1)) :=
  fun a ha => nearLog_iff'.mpr ⟨a, ha, fun _ => by simp; positivity⟩

private lemma index_meas' : Measurable (fun x : Fin d → ℝ => fun i => ⌊x i⌋) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).floor

private lemma tile_volume' (a : Fin d → ℤ) :
    (volume : Measure (Fin d → ℝ)) {x | (fun i => ⌊x i⌋) = a} = 1 := by
  have heq : {x : Fin d → ℝ | (fun i => ⌊x i⌋) = a} =
      univ.pi fun i => Ico (a i : ℝ) (a i + 1) := by
    ext x
    simp only [mem_ofPred_eq, funext_iff, Int.floor_eq_iff, Set.mem_pi,
      mem_univ, true_implies, mem_Ico]
  rw [heq, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private lemma cell_sum' (A : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    (∫ x in ⋃ a ∈ A, {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a}, f (fun i => ⌊x i⌋)) =
      ∑ a ∈ A, f a := by
  let tile (a : Fin d → ℤ) := {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a}
  have hm (a : Fin d → ℤ) : MeasurableSet (tile a) := index_meas' (measurableSet_singleton a)
  have hd : (A : Set (Fin d → ℤ)).PairwiseDisjoint tile := fun a _ b _ h =>
    disjoint_left.mpr fun x ha hb => h ((show (fun i => ⌊x i⌋) = a from ha).symm.trans hb)
  have he (a : Fin d → ℤ) : Set.EqOn (fun x => f (fun i => ⌊x i⌋)) (fun _ => f a) (tile a) :=
    fun x hx => congrArg f hx
  have hi (a : Fin d → ℤ) : IntegrableOn (fun x => f (fun i => ⌊x i⌋)) (tile a) :=
    (integrableOn_const (C := f a) (μ := volume) (by rw [tile_volume']; exact ENNReal.one_ne_top)).congr_fun
      (he a).symm (hm a)
  rw [integral_biUnion_finset A (fun a _ => hm a) hd (fun a _ => hi a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [setIntegral_congr_fun (hm a) (he a), setIntegral_const, measureReal_def,
    tile_volume', ENNReal.toReal_one, one_smul]

private lemma index_error' (x : Fin d → ℝ) :
    dist (fun i => (⌊x i⌋ : ℝ)) x ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one (x i)], by linarith [Int.floor_le (x i)]⟩

private lemma rounded_indices' {K : Set (Fin d → ℝ)} (hv : Convex ℝ K)
    (A : Finset (Fin d → ℤ)) (he : (A : Set (Fin d → ℤ)) = (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' K) :
    ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1 := by
  intro u hu v hv'
  obtain ⟨a, ha, rfl⟩ := (show u ∈ (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' K by rwa [← he])
  obtain ⟨b, hb, rfl⟩ := (show v ∈ (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' K by rwa [← he])
  let z : Fin d → ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hz : z ∈ K := hv ha hb (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun i => ⌊z i⌋,
    show (fun i => ⌊z i⌋) ∈ (A : Set (Fin d → ℤ)) by rw [he]; exact mem_image_of_mem _ hz,
    fun i => ?_⟩
  let k : ℤ := ⌊a i⌋ + ⌊b i⌋ - 2 * ⌊z i⌋
  have hk : (-2 : ℝ) < k ∧ (k : ℝ) < 2 := by
    have hh : z i = 1 / 2 * a i + 1 / 2 * b i := rfl
    unfold k
    push_cast
    constructor <;> linarith [Int.floor_le (a i), Int.lt_floor_add_one (a i),
      Int.floor_le (b i), Int.lt_floor_add_one (b i), Int.floor_le (z i), Int.lt_floor_add_one (z i)]
  have hk' : -2 < k ∧ k < 2 := by exact_mod_cast hk
  change |k| ≤ 1
  rw [abs_le]
  omega

private lemma finite_indices' {C : Set (Fin d → ℝ)} (hc : IsCompact C) :
    ((fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' C).Finite := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  apply (Set.Finite.pi (fun _ : Fin d => finite_Icc ⌊-r⌋ ⌊r⌋)).subset
  rintro _ ⟨x, hx, rfl⟩ i _
  have hh := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp (hr hx))
  rw [Real.norm_eq_abs, abs_le] at hh
  exact ⟨Int.floor_mono hh.1, Int.floor_mono hh.2⟩

private lemma int_floor_div_pow (a : ℝ) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun q : ℕ => (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p) atTop (𝓝 a) := by
  have hinv : Tendsto (fun q : ℕ => (((q + 1 : ℕ) : ℝ) ^ p)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, inv_pow, zero_pow hp.ne'] using inv_scale_zero.pow p
  have hlow (q : ℕ) : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤
      (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p := by
    have hs : 0 < ((q + 1 : ℕ) : ℝ) ^ p := by positivity
    have h1 := (Int.lt_floor_add_one (((q + 1 : ℕ) : ℝ) ^ p * a)).le
    have h2 : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ = (((q + 1 : ℕ) : ℝ) ^ p * a - 1) / ((q + 1 : ℕ) : ℝ) ^ p := by
      field_simp [hs.ne']
    rw [h2, div_le_div_iff_of_pos_right hs]; linarith
  have hup (q : ℕ) : (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p ≤ a :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) ^ p)).mpr
      (by rw [mul_comm]; exact Int.floor_le _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv) tendsto_const_nhds hlow hup

private lemma int_floor_div_pow_abs (a : ℝ) (p : ℕ) (q : ℕ) :
    |(⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p| ≤ |a| + 1 := by
  have hs : 0 < ((q + 1 : ℕ) : ℝ) ^ p := by positivity
  have hi : (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact one_le_pow₀ (by push_cast; linarith)
  rw [abs_le]
  constructor
  · have h1 := (Int.lt_floor_add_one (((q + 1 : ℕ) : ℝ) ^ p * a)).le
    have h2 : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤
        (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p := by
      have he : a - (((q + 1 : ℕ) : ℝ) ^ p)⁻¹ = (((q + 1 : ℕ) : ℝ) ^ p * a - 1) / ((q + 1 : ℕ) : ℝ) ^ p := by
        field_simp [hs.ne']
      rw [he, div_le_div_iff_of_pos_right hs]; linarith
    linarith [neg_abs_le a]
  · have h2 : (⌊((q + 1 : ℕ) : ℝ) ^ p * a⌋ : ℝ) / ((q + 1 : ℕ) : ℝ) ^ p ≤ a :=
      (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
    linarith [le_abs_self a]

private lemma translate_body {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    IsConvexBody ((fun x => z₀ + x) '' K) := by
  refine ⟨hK.1.image (continuous_const.add continuous_id), hK.2.1.translate z₀, ?_⟩
  change (interior ((Homeomorph.addLeft z₀) '' K)).Nonempty
  rw [← Homeomorph.image_interior]
  exact hK.2.2.image _

private lemma translate_uniformOn {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    (uniformOn K).map (fun x => z₀ + x) = uniformOn ((fun x => z₀ + x) '' K) := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => z₀ + x) volume volume :=
    measurePreserving_add_left volume z₀
  have hKs : IsCompact ((fun x => z₀ + x) '' K) := hK.1.image (continuous_const.add continuous_id)
  have hvol : volume ((fun x => z₀ + x) '' K) = volume K := by
    rw [← hmp.measure_preimage hKs.measurableSet.nullMeasurableSet,
      preimage_image_eq K (add_right_injective z₀)]
  have hr := Measure.restrict_map (μ := volume) hmp.measurable hKs.measurableSet
  rw [preimage_image_eq K (add_right_injective z₀), hmp.map_eq] at hr
  rw [uniformOn, uniformOn, Measure.map_smul, hvol, hr]

set_option maxHeartbeats 1800000 in
private lemma low_dim_case {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (hg : ∀ q : ℕ, 0 < q →
      ∃ Q : ℕ, q ≤ Q ∧
      ∀ A : Finset (Fin d → ℤ), A.Nonempty →
        (∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1) →
        let rad : ℤ := (Nat.clog 2 (d + 1) : ℤ) + 1
        let nearA := A.biUnion fun a => Fintype.piFinset fun i =>
          Finset.Icc (a i - rad) (a i + rad)
        Q * nearA.card ≤ (Q + 1) * A.card →
        ∀ r : ℤ, (∀ a ∈ nearA, ∀ j, 0 ≤ a j ∧ a j ≤ r) →
        ∀ cuts : List ((Fin d → ℤ) × ℤ),
          ∃ b : Fin (d + 1) → Fin d → ℤ, (∀ i, b i ∈ nearA) ∧
            (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
              (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
                (d + 1) * ∑ a ∈ nearA, (r + s * a j + 1)) ∧
            (A.card : ℤ) * ∑ i,
                (((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
                  (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
              (d + 1) * ∑ a ∈ nearA,
                (((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                  (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum))
    {I : Type} [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) :
    let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    ∃ x : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ K) ∧
      (∑ i, x i) = (d + 1) • (∫ z, z ∂uniformOn K) ∧
      (∑ i, f (x i)) ≤ ((d + 1 : ℕ) : ℝ) * ∫ z, f z ∂uniformOn K := by
  intro f
  let n := d + 1
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let K₀ : Set (Fin d → ℝ) := e '' K
  have hK₀comp : IsCompact K₀ := hK.1.image e.continuous
  obtain ⟨r₀, hr₀⟩ := hK₀comp.isBounded.subset_closedBall 0
  let rad : ℤ := (Nat.clog 2 (d + 1) : ℤ) + 1
  let S : ℤ := max ⌈r₀⌉ 0 + (Nat.clog 2 (d + 1) : ℤ) + 3
  let R : ℤ := max ⌈r₀⌉ 0 + S + (Nat.clog 2 (d + 1) : ℤ) + 2
  let sh : Fin d → ℝ := fun _ => (S : ℝ)
  let z₀ : EuclideanSpace ℝ (Fin d) := e.symm sh
  let Ks : Set (EuclideanSpace ℝ (Fin d)) := (fun x => z₀ + x) '' K
  have hKs : IsConvexBody Ks := translate_body hK z₀
  let K' : Set (Fin d → ℝ) := e '' Ks
  have hK'_eq : K' = (fun y => sh + y) '' K₀ := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simp [z₀, map_add]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨z₀ + x, ⟨x, hx, rfl⟩, by simp [z₀, map_add]⟩
  have hK'comp : IsCompact K' := hKs.1.image e.continuous
  have hK'conv : Convex ℝ K' := hKs.2.1.linear_image e.toLinearEquiv.toLinearMap
  have hK'ne : K'.Nonempty := (hKs.2.2.mono interior_subset).image e
  have hvolK : volume K' = volume Ks := by
    rw [← hmp.measure_preimage hK'comp.measurableSet.nullMeasurableSet, preimage_image_eq Ks e.injective]
  have hvol_pos : 0 < volume.real K' := by
    rw [measureReal_def, hvolK]
    exact ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hKs.2.2).trans_le (measure_mono interior_subset)).ne'
      hKs.1.measure_lt_top.ne
  have hmap_u : (uniformOn Ks).map e = (volume K')⁻¹ • volume.restrict K' := by
    have hr := Measure.restrict_map (μ := volume) hmp.measurable hK'comp.measurableSet
    rw [preimage_image_eq Ks e.injective, hmp.map_eq] at hr
    rw [uniformOn, Measure.map_smul, hvolK, hr]
  have hK'_lo (y : Fin d → ℝ) (hy : y ∈ K') (j : Fin d) :
      (Nat.clog 2 (d + 1) : ℝ) + 3 ≤ y j := by
    rw [hK'_eq] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' := (norm_le_pi_norm w j).trans (mem_closedBall_zero_iff.mp (hr₀ hw))
    rw [Real.norm_eq_abs, abs_le] at hw'
    have hcr : r₀ ≤ (max ⌈r₀⌉ 0 : ℤ) := (Int.le_ceil r₀).trans (by exact_mod_cast le_max_left ⌈r₀⌉ 0)
    change (Nat.clog 2 (d + 1) : ℝ) + 3 ≤ (S : ℝ) + w j
    have hSc : (S : ℝ) = ((max ⌈r₀⌉ 0 : ℤ) : ℝ) + (Nat.clog 2 (d + 1) : ℝ) + 3 := by
      dsimp only [S]; push_cast; rfl
    linarith
  have hK'_hi (y : Fin d → ℝ) (hy : y ∈ K') (j : Fin d) :
      y j ≤ ((max ⌈r₀⌉ 0 + S : ℤ) : ℝ) := by
    rw [hK'_eq] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' := (norm_le_pi_norm w j).trans (mem_closedBall_zero_iff.mp (hr₀ hw))
    rw [Real.norm_eq_abs, abs_le] at hw'
    have hcr : r₀ ≤ (max ⌈r₀⌉ 0 : ℤ) := (Int.le_ceil r₀).trans (by exact_mod_cast le_max_left ⌈r₀⌉ 0)
    have hcast : ((max ⌈r₀⌉ 0 + S : ℤ) : ℝ) = ((max ⌈r₀⌉ 0 : ℤ) : ℝ) + (S : ℝ) := by
      push_cast; rfl
    change (S : ℝ) + w j ≤ ((max ⌈r₀⌉ 0 + S : ℤ) : ℝ)
    linarith [hw'.2, hcr, hcast]
  have hK'bound (y : Fin d → ℝ) (hy : y ∈ K') (j : Fin d) : |y j| ≤ (R : ℝ) := by
    have hlo : 0 ≤ y j := by linarith [hK'_lo y hy j, (by positivity : (0 : ℝ) ≤ (Nat.clog 2 (d + 1) : ℝ) + 3)]
    have hhi : y j ≤ (R : ℝ) := by have := hK'_hi y hy j; push_cast [R] at *; linarith
    exact abs_le.mpr ⟨by linarith, hhi⟩
  let sc (m : ℕ) : ℝ := (m : ℝ) + 1
  let wt (m : ℕ) : ℝ := (sc m ^ d)⁻¹
  let pos (m : ℕ) (a : Fin d → ℤ) : Fin d → ℝ := (sc m)⁻¹ • fun i => (a i : ℝ)
  let cell (m : ℕ) (x : Fin d → ℝ) : Fin d → ℤ := fun i => ⌊sc m * x i⌋
  let nearF (A : Finset (Fin d → ℤ)) := A.biUnion fun a => Fintype.piFinset fun i =>
    Finset.Icc (a i - rad) (a i + rad)
  let sites (m : ℕ) : Finset (Fin d → ℤ) :=
    (finite_indices' (hK'comp.image (f := fun x : Fin d → ℝ => sc m • x) (by fun_prop))).toFinset
  have sites_eq (m : ℕ) : (sites m : Set (Fin d → ℤ)) =
      (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' (sc m • K') := by
    unfold sites; rw [Set.Finite.coe_toFinset]; rfl
  have sites_mem (m : ℕ) (a : Fin d → ℤ) : a ∈ sites m ↔ ∃ x ∈ K', cell m x = a := by
    change a ∈ (sites m : Set (Fin d → ℤ)) ↔ _
    rw [sites_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_smul_set.mp hy
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_image_of_mem _ (mem_smul_set.mpr ⟨x, hx, rfl⟩)
  have sites_ne (m : ℕ) : (sites m).Nonempty := by
    obtain ⟨x, hx⟩ := hK'ne
    exact ⟨cell m x, (sites_mem m _).mpr ⟨x, hx, rfl⟩⟩
  have sites_rd (m : ℕ) : ∀ a ∈ sites m, ∀ b ∈ sites m, ∃ c ∈ sites m, ∀ i, |a i + b i - 2 * c i| ≤ 1 :=
    rounded_indices' (hK'conv.smul _) _ (sites_eq m)
  let outer (m : ℕ) := nearF (sites m)
  let region (m : ℕ) (A : Finset (Fin d → ℤ)) := {x : Fin d → ℝ | cell m x ∈ A}
  let patch := cthickening ((Nat.clog 2 (d + 1) : ℝ) + 3) K'
  have hpatch : IsCompact patch := hK'comp.cthickening
  have cell_meas (m : ℕ) : Measurable (cell m) :=
    index_meas'.comp (f := fun x : Fin d → ℝ => sc m • x) (by fun_prop)
  have region_meas (m : ℕ) (A : Finset (Fin d → ℤ)) : MeasurableSet (region m A) :=
    (cell_meas m) A.finite_toSet.measurableSet
  have region_sum (m : ℕ) (A : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) :
      (∫ x in region m A, g (cell m x)) = wt m * ∑ a ∈ A, g a := by
    have hsr : sc m • region m A = ⋃ a ∈ A, {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a} := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem₀ (scale_pos m).ne']
      change cell m ((sc m)⁻¹ • x) ∈ A ↔ x ∈ ⋃ a ∈ A, {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a}
      have heq : cell m ((sc m)⁻¹ • x) = fun i => ⌊x i⌋ := by
        funext i
        change ⌊sc m * ((sc m)⁻¹ * x i)⌋ = ⌊x i⌋
        rw [← mul_assoc, mul_inv_cancel₀ (scale_pos m).ne', one_mul]
      rw [heq]
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
    have he := Measure.setIntegral_comp_smul_of_pos volume (fun x => g (fun i => ⌊x i⌋))
      (region m A) (scale_pos m)
    rw [hsr, cell_sum', Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at he
    exact he
  have pos_cell (m : ℕ) (x : Fin d → ℝ) : dist (pos m (cell m x)) x ≤ (sc m)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left (index_error' (sc m • x)) (inv_pos.mpr (scale_pos m)).le
    rw [mul_one, ← Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le,
      ← dist_smul₀, inv_smul_smul₀ (scale_pos m).ne',
      Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le] at h
    exact h
  have outer_close (m : ℕ) (a : Fin d → ℤ) (ha : a ∈ outer m) :
      ∃ y ∈ K', dist (pos m a) y ≤ (sc m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 2) := by
    obtain ⟨z, hz, he⟩ := nearLog_iff'.mp ha
    obtain ⟨y, hy, rfl⟩ := (sites_mem m z).mp hz
    have hdz : dist (fun i => (a i : ℝ)) (fun i => (cell m y i : ℝ)) ≤ (Nat.clog 2 (d + 1) : ℝ) + 1 :=
      (dist_pi_le_iff (by positivity)).mpr fun i => by
        rw [Real.dist_eq]; exact_mod_cast he i
    have ht : dist (pos m a) (pos m (cell m y)) ≤ (sc m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 1) := by
      rw [show pos m a = (sc m)⁻¹ • fun i => (a i : ℝ) from rfl,
        show pos m (cell m y) = (sc m)⁻¹ • fun i => (cell m y i : ℝ) from rfl,
        dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le]
      exact mul_le_mul_of_nonneg_left hdz (inv_pos.mpr (scale_pos m)).le
    exact ⟨y, hy, (dist_triangle _ (pos m (cell m y)) _).trans
      ((add_le_add ht (pos_cell m y)).trans (by linarith))⟩
  have region_close (m : ℕ) (x : Fin d → ℝ) (hx : x ∈ region m (outer m)) :
      ∃ y ∈ K', dist x y ≤ (sc m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 3) := by
    obtain ⟨y, hy, he⟩ := outer_close m (cell m x) hx
    have hu := pos_cell m x
    rw [dist_comm] at hu
    exact ⟨y, hy, (dist_triangle _ (pos m (cell m x)) _).trans
      ((add_le_add hu he).trans (by linarith))⟩
  have outer_patch (m : ℕ) (a : Fin d → ℤ) (ha : a ∈ outer m) : pos m a ∈ patch := by
    obtain ⟨y, hy, he⟩ := outer_close m a ha
    exact mem_cthickening_of_dist_le _ _ _ _ hy (he.trans
      ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (scale_one m))).trans (by linarith)))
  have region_patch (m : ℕ) : region m (outer m) ⊆ patch := fun x hx => by
    obtain ⟨y, hy, he⟩ := region_close m x hx
    exact mem_cthickening_of_dist_le _ _ _ _ hy
      (he.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (scale_one m))))
  have hR (m : ℕ) (a : Fin d → ℤ) (ha : a ∈ outer m) (j : Fin d) :
      0 ≤ a j ∧ a j ≤ ((m : ℤ) + 1) * R := by
    obtain ⟨y, hy, hd⟩ := outer_close m a ha
    have hj := (dist_le_pi_dist (pos m a) y j).trans hd
    rw [Real.dist_eq, abs_le] at hj
    have hsm : (sc m)⁻¹ * ((Nat.clog 2 (d + 1) : ℝ) + 2) ≤ (Nat.clog 2 (d + 1) : ℝ) + 2 :=
      mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (scale_one m))
    have hpos_lo : 0 ≤ pos m a j := by linarith [hK'_lo y hy j, hj.1, hsm]
    have hpos_hi : pos m a j ≤ (R : ℝ) := by
      have := hK'_hi y hy j; push_cast [R] at *; linarith [hj.2, hsm]
    refine ⟨?_, ?_⟩
    · change 0 ≤ (sc m)⁻¹ * (a j : ℝ) at hpos_lo
      have : 0 ≤ (a j : ℝ) := nonneg_of_mul_nonneg_right hpos_lo (inv_pos.mpr (scale_pos m))
      exact_mod_cast this
    · change (sc m)⁻¹ * (a j : ℝ) ≤ (R : ℝ) at hpos_hi
      rw [inv_mul_le_iff₀ (scale_pos m)] at hpos_hi
      have h1 : (a j : ℝ) ≤ ((((m : ℤ) + 1) * R : ℤ) : ℝ) := by
        simpa only [sc, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_comm] using hpos_hi
      exact_mod_cast h1
  have inner_mass (m : ℕ) : volume.real K' ≤ wt m * (sites m).card := by
    have hsub : K' ⊆ region m (sites m) := fun x hx => (sites_mem m _).mpr ⟨x, hx, rfl⟩
    have hreg : volume.real (region m (sites m)) = wt m * (sites m).card := by
      simpa only [setIntegral_const, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
        using region_sum m (sites m) (fun _ => 1)
    rw [← hreg]
    refine measureReal_mono hsub ?_
    exact (measure_mono (show region m (sites m) ⊆ patch from fun x hx =>
      region_patch m (subset_nearLog' (sites m) hx))).trans_lt hpatch.measure_lt_top |>.ne
  have region_stable (x : Fin d → ℝ) : ∀ᶠ m in atTop, x ∈ region m (outer m) ↔ x ∈ K' := by
    by_cases hx : x ∈ K'
    · exact Eventually.of_forall fun m => iff_of_true
        (subset_nearLog' (sites m) ((sites_mem m _).mpr ⟨x, hx, rfl⟩)) hx
    have hp : 0 < infDist x K' :=
      (infDist_pos_iff_notMem_closure hK'ne).mp (by rwa [hK'comp.isClosed.closure_eq])
    have ht := inv_scale_zero.mul_const ((Nat.clog 2 (d + 1) : ℝ) + 3)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually_lt_const hp] with m hm
    refine iff_of_false (fun hh => ?_) hx
    obtain ⟨y, hy, he⟩ := region_close m x hh
    exact hm.not_ge ((infDist_le_dist_of_mem hy).trans he)
  have quadrature (g : (Fin d → ℝ) → ℝ) (hgc : Continuous g) :
      Tendsto (fun m => wt m * ∑ a ∈ outer m, g (pos m a)) atTop (𝓝 (∫ x in K', g x)) := by
    let F (m : ℕ) := (region m (outer m)).indicator (fun x => g (pos m (cell m x)))
    obtain ⟨C, hC⟩ := hpatch.bddAbove_image hgc.norm.continuousOn
    let b := patch.indicator (fun _ => max C 0)
    have hb : Integrable b :=
      (integrableOn_const (C := max C 0) hpatch.measure_lt_top.ne).integrable_indicator hpatch.measurableSet
    have hm (m : ℕ) : AEStronglyMeasurable (F m) volume :=
      ((measurable_of_countable (fun a => g (pos m a))).comp (cell_meas m)).aestronglyMeasurable.indicator
        (region_meas m _)
    have hh (m : ℕ) : ∀ᵐ x ∂volume, ‖F m x‖ ≤ b x := Eventually.of_forall fun x => by
      by_cases hx : x ∈ region m (outer m)
      · unfold F b
        rw [indicator_of_mem hx, indicator_of_mem (region_patch m hx)]
        exact (hC (mem_image_of_mem _ (outer_patch m _ hx))).trans (le_max_left _ _)
      · unfold F
        rw [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun _ _ => le_max_right _ _) x
    have hl : ∀ᵐ x ∂volume, Tendsto (fun m => F m x) atTop (𝓝 (K'.indicator g x)) :=
      Eventually.of_forall fun x => by
        have hpl : Tendsto (fun m => pos m (cell m x)) atTop (𝓝 x) :=
          tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun m => pos_cell m x) inv_scale_zero)
        by_cases hx : x ∈ K'
        · rw [indicator_of_mem hx]
          apply ((hgc.tendsto x).comp hpl).congr'
          filter_upwards [region_stable x] with m hm
          dsimp only [F, Function.comp_apply]; rw [indicator_of_mem (hm.mpr hx)]
        · rw [indicator_of_notMem hx]
          apply tendsto_const_nhds.congr'
          filter_upwards [region_stable x] with m hm
          unfold F; rw [indicator_of_notMem (hm.not.mpr hx)]
    have he (m : ℕ) : (∫ x, F m x) = wt m * ∑ a ∈ outer m, g (pos m a) := by
      unfold F; rw [integral_indicator (region_meas m _)]
      exact region_sum m (outer m) (fun a => g (pos m a))
    simpa only [integral_indicator hK'comp.measurableSet, he] using
      tendsto_integral_of_dominated_convergence b hm hb hh hl
  have mass_limit : Tendsto (fun m => wt m * (outer m).card) atTop (𝓝 (volume.real K')) := by
    simpa only [setIntegral_const, smul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      using quadrature (fun _ => 1) continuous_const
  have density_ev (Q : ℕ) : ∀ᶠ m in atTop, Q * (outer m).card ≤ (Q + 1) * (sites m).card := by
    have ht : Tendsto (fun m => (Q : ℝ) * (wt m * (outer m).card)) atTop
        (𝓝 ((Q : ℝ) * volume.real K')) := mass_limit.const_mul (Q : ℝ)
    have hlt : (Q : ℝ) * volume.real K' < ((Q + 1 : ℕ) : ℝ) * volume.real K' := by
      push_cast; linarith
    filter_upwards [ht.eventually_lt_const hlt] with m hm
    have h2 : ((Q + 1 : ℕ) : ℝ) * volume.real K' ≤
        ((Q + 1 : ℕ) : ℝ) * (wt m * (sites m).card) :=
      mul_le_mul_of_nonneg_left (inner_mass m) (Nat.cast_nonneg _)
    have hwt : 0 < wt m := inv_pos.mpr (pow_pos (scale_pos m) d)
    have hdiv : (Q : ℝ) * (outer m).card ≤ ((Q + 1 : ℕ) : ℝ) * (sites m).card :=
      le_of_mul_le_mul_left (show wt m * ((Q : ℝ) * (outer m).card) ≤
        wt m * (((Q + 1 : ℕ) : ℝ) * (sites m).card) by linarith) hwt
    exact_mod_cast hdiv
  let slack (m : ℕ) : ℝ := (n : ℝ) * (wt m * (outer m).card + volume.real K') * (sc m)⁻¹
  have slack_zero : Tendsto slack atTop (𝓝 0) := by
    have h := (((mass_limit.add_const (volume.real K')).const_mul (n : ℝ)).mul inv_scale_zero)
    rw [mul_zero] at h; exact h
  have outer_limit {x : ℕ → Fin d → ℝ} {y : Fin d → ℝ} {φ : ℕ → ℕ}
      (hx : ∀ m, ∃ a ∈ outer (φ m), x m = pos (φ m) a)
      (hφ : Tendsto φ atTop atTop) (hy : Tendsto x atTop (𝓝 y)) : y ∈ K' := by
    have he := ((continuous_infDist_pt K').tendsto y).comp hy
    have ht := (inv_scale_zero.comp hφ).mul_const ((Nat.clog 2 (d + 1) : ℝ) + 2)
    rw [zero_mul] at ht
    have hl : infDist y K' ≤ 0 := le_of_tendsto_of_tendsto he ht (Eventually.of_forall fun m => by
      obtain ⟨a, ha, h⟩ := hx m
      obtain ⟨z, hz, hz'⟩ := outer_close (φ m) a ha
      change infDist (x m) K' ≤ _
      rw [h]; exact (infDist_le_dist_of_mem hz).trans hz')
    have hu := (mem_closure_iff_infDist_zero hK'ne).mpr (hl.antisymm infDist_nonneg)
    rwa [hK'comp.isClosed.closure_eq] at hu
  let μK : Measure (Fin d → ℝ) := (volume K')⁻¹ • volume.restrict K'
  have hμK_prob : IsProbabilityMeasure μK := by
    change IsProbabilityMeasure ((volume K')⁻¹ • volume.restrict K')
    rw [← hmap_u]
    have := body_prob hKs
    exact Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  let cK : Fin d → ℝ := ∫ y, y ∂μK
  have hcK : cK = e (∫ z, z ∂uniformOn Ks) := by
    unfold cK μK
    rw [← hmap_u, integral_map e.continuous.measurable.aemeasurable
      (show Continuous (fun x : Fin d → ℝ => x) from continuous_id).aestronglyMeasurable]
    exact e.toContinuousLinearMap.integral_comp_comm (body_int_cont hKs continuous_id)
  let ratPrice (q₀ : ℕ) (L : List ((Fin d → ℤ) × ℤ)) (y : Fin d → ℝ) : ℝ :=
    ((d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (y j) ^ 2) +
      (L.map fun t => |(∑ j : Fin d, ((t.1 j : ℝ) / (q₀ : ℝ)) * y j) - ((t.2 : ℝ) / (q₀ : ℝ) ^ 2)|).sum
  have ratPrice_cont (q₀ : ℕ) (L : List ((Fin d → ℤ) × ℤ)) : Continuous (ratPrice q₀ L) := by
    unfold ratPrice
    refine Continuous.add (by fun_prop) ?_
    induction L with
    | nil => exact continuous_const
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Continuous.add (by fun_prop) ih
  have ratPrice_tuple (q₀ : ℕ) (hq₀ : 0 < q₀) (L : List ((Fin d → ℤ) × ℤ)) :
      ∃ x : Fin n → Fin d → ℝ, (∀ i, x i ∈ K') ∧ (∑ i, x i) = (n : ℝ) • cK ∧
        ∑ i, ratPrice q₀ L (x i) ≤ (n : ℝ) * ∫ y, ratPrice q₀ L y ∂μK := by
    obtain ⟨Q, _, hQ⟩ := hg 1 Nat.one_pos
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (density_ev Q)
    let G := ratPrice q₀ L
    have hG : Continuous G := ratPrice_cont q₀ L
    let seq (k : ℕ) : ℕ := q₀ * (M₀ + k + 1) - 1
    have hseq_ge (k : ℕ) : M₀ ≤ seq k := by
      have h1 : 1 * (M₀ + k + 1) ≤ q₀ * (M₀ + k + 1) := Nat.mul_le_mul_right _ hq₀
      dsimp only [seq]; omega
    have hseq_top : Tendsto seq atTop atTop :=
      tendsto_atTop.mpr fun N => eventually_atTop.mpr ⟨N, fun k hk' => by
        have h1 : 1 * (M₀ + k + 1) ≤ q₀ * (M₀ + k + 1) := Nat.mul_le_mul_right _ hq₀
        dsimp only [seq]; omega⟩
    have hword (k : ℕ) :
        let m := seq k
        ∃ z : Fin n → Fin d → ℝ,
          (∀ i, ∃ a ∈ outer m, z i = pos m a) ∧
          volume.real K' * ∑ i, G (z i) ≤ (n : ℝ) * (wt m * ∑ a ∈ outer m, G (pos m a)) ∧
          ∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
            volume.real K' * ∑ i, ((R : ℝ) + (s : ℝ) * z i j) ≤
              (n : ℝ) * (wt m * ∑ a ∈ outer m, ((R : ℝ) + (s : ℝ) * pos m a j)) + slack m := by
      intro m
      let cuts : List ((Fin d → ℤ) × ℤ) :=
        L.map fun t => (fun j => ((M₀ + k : ℤ) + 1) * t.1 j, ((M₀ + k : ℤ) + 1) ^ 2 * t.2)
      obtain ⟨b, hb, hcoord, hf⟩ := hQ (sites m) (sites_ne m) (sites_rd m)
        (hM₀ m (hseq_ge k)) (((m : ℤ) + 1) * R) (hR m) cuts
      have hR_abs (a : Fin d → ℤ) (ha : a ∈ outer m) (j : Fin d) : |a j| ≤ ((m : ℤ) + 1) * R :=
        abs_le.mpr ⟨by linarith [(hR m a ha j).1, (hR m a ha j).2], (hR m a ha j).2⟩
      refine ⟨fun i => pos m (b i), fun i => ⟨b i, hb i, rfl⟩, ?_, ?_⟩
      · have hqm : 1 ≤ q₀ * (M₀ + k + 1) := Nat.mul_pos hq₀ (Nat.succ_pos _)
        have hsc : sc m = (q₀ : ℝ) * (((M₀ + k : ℕ) : ℝ) + 1) := by
          unfold sc m seq
          have hsub : q₀ * (M₀ + k + 1) - 1 + 1 = q₀ * (M₀ + k + 1) := Nat.sub_add_cancel hqm
          have hsub' : ((q₀ * (M₀ + k + 1) - 1 : ℕ) : ℝ) + 1 = ((q₀ * (M₀ + k + 1) : ℕ) : ℝ) := by
            exact_mod_cast hsub
          simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hsub'
        have hs := scale_pos m
        have hqr : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
        have hcut_sc (M : List ((Fin d → ℤ) × ℤ)) (a : Fin d → ℤ) :
            (((M.map fun t => (fun j => ((M₀ + k : ℤ) + 1) * t.1 j, ((M₀ + k : ℤ) + 1) ^ 2 * t.2)).map
              fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℝ) =
            sc m ^ 2 * (M.map fun t =>
              |(∑ j : Fin d, ((t.1 j : ℝ) / (q₀ : ℝ)) * pos m a j) - ((t.2 : ℝ) / (q₀ : ℝ) ^ 2)|).sum := by
          induction M with
          | nil => simp
          | cons hd tl ih =>
            rw [List.map_cons, List.map_cons, List.sum_cons, Int.cast_add, ih,
              List.map_cons, List.sum_cons, mul_add]
            simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow,
              Int.cast_add, Int.cast_natCast, Int.cast_one, pos, Pi.smul_apply, smul_eq_mul]
            have hfac :
                (∑ j : Fin d, (((M₀ : ℝ) + (k : ℝ)) + 1) * (hd.1 j : ℝ) * (a j : ℝ)) -
                  (((M₀ : ℝ) + (k : ℝ)) + 1) ^ 2 * (hd.2 : ℝ) =
                sc m ^ 2 * ((∑ j : Fin d, ((hd.1 j : ℝ) / (q₀ : ℝ)) * ((sc m)⁻¹ * (a j : ℝ))) -
                  ((hd.2 : ℝ) / (q₀ : ℝ) ^ 2)) := by
              rw [mul_sub, Finset.mul_sum]
              refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
              · rw [hsc, Nat.cast_add]; field_simp [hqr.ne', show (M₀ : ℝ) + (k : ℝ) + 1 ≠ 0 by positivity]
              · rw [hsc, Nat.cast_add]; field_simp [hqr.ne']
            rw [hfac, abs_mul, abs_of_pos (pow_pos hs 2)]
        have hrew (a : Fin d → ℤ) :
            ((((d : ℤ) * (((m : ℤ) + 1) * R) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) =
            sc m ^ 2 * G (pos m a) := by
          rw [Int.cast_add]
          change _ = sc m ^ 2 * ratPrice q₀ L (pos m a)
          unfold ratPrice
          rw [mul_add (sc m ^ 2)]
          refine congrArg₂ (· + ·) ?_ (hcut_sc L a)
          simp only [pos, Pi.smul_apply, smul_eq_mul]
          have hsum :
              (∑ j : Fin d, ((sc m)⁻¹ * (a j : ℝ)) ^ 2) =
              (sc m ^ 2)⁻¹ * ∑ j : Fin d, (a j : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, inv_pow]
          rw [hsum]
          push_cast [sc]
          have hne : ((m : ℝ) + 1) ≠ 0 := hs.ne'
          field_simp [hne]
        have hs2 : 0 < sc m ^ 2 := pow_pos hs 2
        have hfr : ((sites m).card : ℝ) *
            ∑ i, ((((d : ℤ) * (((m : ℤ) + 1) * R) ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum : ℤ) : ℝ) ≤
            (n : ℝ) * ∑ a ∈ outer m,
              ((((d : ℤ) * (((m : ℤ) + 1) * R) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℤ) : ℝ) := by
          exact_mod_cast hf
        simp only [hrew, ← Finset.mul_sum] at hfr
        have hdiv : ((sites m).card : ℝ) * ∑ i, G (pos m (b i)) ≤
            (n : ℝ) * ∑ a ∈ outer m, G (pos m a) :=
          le_of_mul_le_mul_left (show sc m ^ 2 * (((sites m).card : ℝ) * ∑ i, G (pos m (b i))) ≤
            sc m ^ 2 * ((n : ℝ) * ∑ a ∈ outer m, G (pos m a)) by linarith) hs2
        have hnn : 0 ≤ ∑ i, G (pos m (b i)) := Finset.sum_nonneg fun i _ => by
          have hE : 0 ≤ (d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (pos m (b i) j) ^ 2 := by
            have hle : ∑ j : Fin d, (pos m (b i) j) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hh : |(b i j : ℝ)| ≤ (((m : ℤ) + 1) * R : ℤ) := by exact_mod_cast hR_abs _ (hb i) j
              rw [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hh
              have hbnd : |pos m (b i) j| ≤ (R : ℝ) := by
                change |(sc m)⁻¹ * (b i j : ℝ)| ≤ (R : ℝ)
                rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs]
                exact hh
              rw [← sq_abs (pos m (b i) j)]
              exact pow_le_pow_left₀ (abs_nonneg _) hbnd 2
            simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using sub_nonneg.mpr hle
          have hL : 0 ≤ (L.map fun t => |(∑ j : Fin d, ((t.1 j : ℝ) / (q₀ : ℝ)) * pos m (b i) j) -
              ((t.2 : ℝ) / (q₀ : ℝ) ^ 2)|).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
          exact add_nonneg hE hL
        calc
          volume.real K' * ∑ i, G (pos m (b i))
            ≤ (wt m * (sites m).card) * ∑ i, G (pos m (b i)) :=
              mul_le_mul_of_nonneg_right (inner_mass m) hnn
          _ = wt m * (((sites m).card : ℝ) * ∑ i, G (pos m (b i))) := by ring
          _ ≤ wt m * ((n : ℝ) * ∑ a ∈ outer m, G (pos m a)) :=
              mul_le_mul_of_nonneg_left hdiv (inv_pos.mpr (pow_pos hs d)).le
          _ = (n : ℝ) * (wt m * ∑ a ∈ outer m, G (pos m a)) := by ring
      · intro j s hs
        have hst := scale_pos m
        let t := (sc m)⁻¹
        have ht : 0 < t := inv_pos.mpr hst
        have hcast (a : Fin d → ℤ) :
            (R : ℝ) + (s : ℝ) * pos m a j = t * ((((m : ℤ) + 1) * R + s * a j : ℤ) : ℝ) := by
          simp only [pos, Pi.smul_apply, smul_eq_mul, t, Int.cast_add, Int.cast_mul,
            Int.cast_natCast, Int.cast_one]
          rw [mul_add, ← mul_assoc (sc m)⁻¹ (sc m), inv_mul_cancel₀ hst.ne']
          unfold sc; ring
        have hnn : 0 ≤ ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) :=
          Finset.sum_nonneg fun i _ => by
            have hu := abs_le.mp (hR_abs _ (hb i) j)
            have hi : 0 ≤ ((m : ℤ) + 1) * R + s * b i j := by
              rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
            exact_mod_cast hi
        have he : ((sites m).card : ℝ) * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) ≤
            (n : ℝ) * ∑ a ∈ outer m, ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ) := by
          exact_mod_cast hcoord j s hs
        have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          show (R : ℝ) + (s : ℝ) * pos m (b i) j ≤
            t * ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + t by
            rw [hcast]; exact le_add_of_nonneg_right ht.le
        have hy := Finset.sum_le_sum (s := outer m) fun a _ =>
          show t * ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ) ≤
            ((R : ℝ) + (s : ℝ) * pos m a j) + t by
            rw [hcast, Int.cast_add, Int.cast_one, mul_add, mul_one]
        have hx' : ∑ i, ((R : ℝ) + (s : ℝ) * pos m (b i) j) ≤
            t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + (n : ℝ) * t := by
          calc
            ∑ i, ((R : ℝ) + (s : ℝ) * pos m (b i) j)
              ≤ ∑ i, (t * ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + t) := hx
            _ = t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + (n : ℝ) * t := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hy
        have hw : 0 ≤ wt m := (inv_pos.mpr (pow_pos hst d)).le
        calc
          volume.real K' * ∑ i, ((R : ℝ) + (s : ℝ) * pos m (b i) j)
            ≤ volume.real K' * (t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + n * t) :=
              mul_le_mul_of_nonneg_left hx' measureReal_nonneg
          _ = volume.real K' * (t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ)) + volume.real K' * (n * t) := by ring
          _ ≤ (wt m * (sites m).card) * (t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ)) + volume.real K' * (n * t) :=
              add_le_add (mul_le_mul_of_nonneg_right (inner_mass m) (mul_nonneg ht.le hnn)) le_rfl
          _ = (wt m * t) * (((sites m).card : ℝ) * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ)) + volume.real K' * (n * t) := by ring
          _ ≤ (wt m * t) * ((n : ℝ) * ∑ a ∈ outer m, ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ)) + volume.real K' * (n * t) :=
              add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hw ht.le)) le_rfl
          _ = ((n : ℝ) * wt m) * (t * ∑ a ∈ outer m, ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ)) + volume.real K' * (n * t) := by ring
          _ ≤ ((n : ℝ) * wt m) * ((∑ a ∈ outer m, ((R : ℝ) + (s : ℝ) * pos m a j)) + (outer m).card * t) + volume.real K' * (n * t) :=
              add_le_add (mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg n) hw)) le_rfl
          _ = (n : ℝ) * (wt m * ∑ a ∈ outer m, ((R : ℝ) + (s : ℝ) * pos m a j)) + slack m := by
              unfold slack t sc; ring
    choose z hz hl hcoord using hword
    have hmem (k : ℕ) (i : Fin n) : z k i ∈ patch := by
      obtain ⟨a, ha, hy⟩ := hz k i; rw [hy]; exact outer_patch _ a ha
    obtain ⟨x, _, φ, hφ, ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hpatch)).isSeqCompact (x := z) hmem
    have hψ : Tendsto (fun k => seq (φ k)) atTop atTop := hseq_top.comp hφ.tendsto_atTop
    refine ⟨x, fun i => outer_limit (fun k => hz (φ k) i) hψ (((continuous_apply i).tendsto x).comp ht), ?_, ?_⟩
    · funext j
      have hs (s : ℤ) (hs : s = 1 ∨ s = -1) :
          (n : ℝ) * R + (s : ℝ) * (∑ i, x i j) ≤ (n : ℝ) * ((R : ℝ) + (s : ℝ) * cK j) := by
        let af (y : Fin d → ℝ) : ℝ := (R : ℝ) + (s : ℝ) * y j
        have haf : Continuous af := by unfold af; fun_prop
        have hc' : Continuous (fun y : Fin n → Fin d → ℝ => ∑ i, af (y i)) :=
          continuous_finsetSum _ fun i _ => haf.comp (continuous_apply i)
        have hr := (((quadrature af haf).const_mul (n : ℝ)).add slack_zero).comp hψ
        rw [add_zero] at hr
        have hh : volume.real K' * ∑ i, af (x i) ≤ (n : ℝ) * ∫ y in K', af y :=
          le_of_tendsto_of_tendsto (((hc'.tendsto x).comp ht).const_mul (volume.real K')) hr
            (Eventually.of_forall fun k => hcoord (φ k) j s hs)
        have hdiv : ∑ i, af (x i) ≤ (n : ℝ) * ∫ y, af y ∂μK := by
          unfold μK
          rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
            mul_left_comm (n : ℝ), le_inv_mul_iff₀ hvol_pos]
          exact hh
        have hint_id : Integrable (fun y : Fin d → ℝ => y) μK := by
          have hi := (show Continuous (fun y : Fin d → ℝ => y) from continuous_id).continuousOn.integrableOn_compact
            (μ := μK) hK'comp
          have hsupp : ∀ᵐ y ∂μK, y ∈ K' :=
            (ae_restrict_mem hK'comp.measurableSet).filter_mono Measure.smul_absolutelyContinuous.ae_le
          rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hi
        let Lproj : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        have hia : (∫ y, af y ∂μK) = (R : ℝ) + (s : ℝ) * cK j := by
          change (∫ y, (R : ℝ) + (s : ℝ) * Lproj y ∂μK) = (R : ℝ) + (s : ℝ) * Lproj cK
          rw [integral_add (integrable_const _) ((Lproj.integrable_comp hint_id).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            Lproj.integral_comp_comm hint_id]
        rw [hia] at hdiv
        simpa only [af, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using hdiv
      have h₁ := hs 1 (Or.inl rfl)
      have h₂ := hs (-1) (Or.inr rfl)
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at h₁ h₂
      linarith only [h₁, h₂]
    · have hc' : Continuous (fun y : Fin n → Fin d → ℝ => ∑ i, G (y i)) :=
        continuous_finsetSum _ fun i _ => hG.comp (continuous_apply i)
      have hh : volume.real K' * ∑ i, G (x i) ≤ (n : ℝ) * ∫ y in K', G y :=
        le_of_tendsto_of_tendsto (((hc'.tendsto x).comp ht).const_mul (volume.real K'))
          (((quadrature G hG).const_mul (n : ℝ)).comp hψ)
          (Eventually.of_forall fun k => hl (φ k))
      unfold μK
      rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
        mul_left_comm (n : ℝ), le_inv_mul_iff₀ hvol_pos]
      exact hh
  -- Rational approximation for shifted cuts on K'
  let u (j : I) : Fin d → ℝ := fun k => (q j).1 (e.symm (Pi.single k 1))
  let t (j : I) : ℝ := (q j).2 + (q j).1 z₀
  let target (y : Fin d → ℝ) : ℝ :=
    ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (y k) ^ 2) +
      ∑ j : I, |(∑ k : Fin d, u j k * y k) - t j|
  have htarget_eq (x : EuclideanSpace ℝ (Fin d)) :
      target (e x) = (d : ℝ) * (R : ℝ) ^ 2 +
        ((∑ j : I, |(q j).1 x - ((q j).2 + (q j).1 z₀)|) - ‖x‖ ^ 2) := by
    have hnorm : ∑ k : Fin d, (e x k) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have hlin (j : I) : ∑ k : Fin d, u j k * e x k = (q j).1 x := by
      have hy : e x = ∑ k : Fin d, e x k • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        calc
          e x = ∑ k : Fin d, (Pi.single k (e x k) : Fin d → ℝ) := (Finset.univ_sum_single (e x)).symm
          _ = ∑ k : Fin d, e x k • (Pi.single k (1 : ℝ) : Fin d → ℝ) :=
            Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      have hmap := congrArg (fun z => (q j).1 (e.symm z)) hy
      rw [e.symm_apply_apply, map_sum, map_sum] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    unfold target
    rw [hnorm]
    simp only [hlin, t]
    ring
  let L (q₀ : ℕ) : List ((Fin d → ℤ) × ℤ) :=
    (Finset.univ : Finset I).toList.map fun j =>
      (fun k => ⌊((q₀ + 1 : ℕ) : ℝ) * u j k⌋, ⌊((q₀ + 1 : ℕ) : ℝ) ^ 2 * t j⌋)
  have hEq (q₀ : ℕ) (z : Fin d → ℝ) :
      ratPrice (q₀ + 1) (L q₀) z =
      ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) +
        ∑ j : I, |(∑ k : Fin d, ((⌊((q₀ + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((q₀ + 1 : ℕ) : ℝ)) * z k) -
          ((⌊((q₀ + 1 : ℕ) : ℝ) ^ 2 * t j⌋ : ℝ) / ((q₀ + 1 : ℕ) : ℝ) ^ 2)| := by
    unfold ratPrice L
    rw [List.map_map]
    congr 1
    change ((Finset.univ : Finset I).toList.map fun j =>
      |(∑ k : Fin d, ((⌊((q₀ + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((q₀ + 1 : ℕ) : ℝ)) * z k) -
        ((⌊((q₀ + 1 : ℕ) : ℝ) ^ 2 * t j⌋ : ℝ) / ((q₀ + 1 : ℕ) : ℝ) ^ 2)|).sum = _
    exact Finset.sum_map_toList _ _
  have htend {y : ℕ → Fin d → ℝ} {y₀ : Fin d → ℝ} {φ : ℕ → ℕ}
      (hφ : Tendsto φ atTop atTop) (hy : Tendsto y atTop (𝓝 y₀)) :
      Tendsto (fun m => ratPrice (φ m + 1) (L (φ m)) (y m)) atTop (𝓝 (target y₀)) := by
    simp only [hEq]
    refine Tendsto.add
      (((show Continuous (fun z : Fin d → ℝ => (d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) by fun_prop).tendsto y₀).comp hy)
      (tendsto_finsetSum Finset.univ fun j _ => Tendsto.abs (Tendsto.sub ?_
        ((int_floor_div_pow (t j) 2 (by decide)).comp hφ)))
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    have h1 : Tendsto (fun m => (⌊((φ m + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((φ m + 1 : ℕ) : ℝ))
        atTop (𝓝 (u j k)) :=
      ((int_floor_div_pow (u j k) 1 Nat.one_pos).comp hφ).congr fun m => by
        simp only [Function.comp_apply, pow_one]
    exact h1.mul (((continuous_apply k).tendsto y₀).comp hy)
  have hwords (q₀ : ℕ) := ratPrice_tuple (q₀ + 1) (Nat.succ_pos q₀) (L q₀)
  choose y hy hs hl using hwords
  obtain ⟨y₀, _, φ, hφ, ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hK'comp)).isSeqCompact (x := y) hy
  have hy₀_mem (i : Fin n) : y₀ i ∈ K' :=
    hK'comp.isClosed.mem_of_tendsto (((continuous_apply i).tendsto y₀).comp ht)
      (Eventually.of_forall fun m => hy (φ m) i)
  have hy₀_sum : ∑ i, y₀ i = (n : ℝ) • cK :=
    tendsto_nhds_unique (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto y₀).comp ht)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hs (φ m)).symm))
  have hint : Tendsto (fun m => ∫ z, ratPrice (φ m + 1) (L (φ m)) z ∂μK) atTop
      (𝓝 (∫ z, target z ∂μK)) := by
    let B : ℝ := ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) +
      ∑ j : I, ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1))
    have hsupp : ∀ᵐ z ∂μK, z ∈ K' :=
      (ae_restrict_mem hK'comp.measurableSet).filter_mono Measure.smul_absolutelyContinuous.ae_le
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (ratPrice_cont _ _).aestronglyMeasurable) (integrable_const B) ?_ ?_
    · intro m
      filter_upwards [hsupp] with z hz
      rw [hEq, Real.norm_eq_abs]
      have hsq : ∑ k : Fin d, (z k) ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by
        have hle : ∑ k : Fin d, (z k) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            rw [← sq_abs (z k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hK'bound z hz k) 2
        simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hle
      have hE : |(d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2| ≤
          (d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2 := by
        have h2 : 0 ≤ ∑ k : Fin d, (z k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        rw [abs_of_nonneg (sub_nonneg.mpr hsq)]; linarith
      refine (abs_add_le _ _).trans (add_le_add hE ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ (int_floor_div_pow_abs (t j) 2 (φ m)))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      have h1 : |(⌊((φ m + 1 : ℕ) : ℝ) * u j k⌋ : ℝ) / ((φ m + 1 : ℕ) : ℝ)| ≤ |u j k| + 1 := by
        simpa only [pow_one] using int_floor_div_pow_abs (u j k) 1 (φ m)
      exact mul_le_mul h1 (hK'bound z hz k) (abs_nonneg _) (by positivity)
    · exact Eventually.of_forall fun z => htend (y := fun _ => z) hφ.tendsto_atTop tendsto_const_nhds
  have hlim_lhs : Tendsto (fun m => ∑ i, ratPrice (φ m + 1) (L (φ m)) (y (φ m) i)) atTop
      (𝓝 (∑ i, target (y₀ i))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      htend hφ.tendsto_atTop (((continuous_apply i).tendsto y₀).comp ht)
  have hfinal : ∑ i, target (y₀ i) ≤ (n : ℝ) * ∫ z, target z ∂μK :=
    le_of_tendsto_of_tendsto hlim_lhs (hint.const_mul (n : ℝ)) (Eventually.of_forall fun m => hl (φ m))
  -- Pull back from K' to Ks, then shift back by -z₀ to K
  let yv : Fin n → EuclideanSpace ℝ (Fin d) := fun i => e.symm (y₀ i)
  have hyv_mem (i : Fin n) : yv i ∈ Ks := by
    obtain ⟨w, hw, he⟩ := hy₀_mem i
    dsimp only [yv]; rw [← he, e.symm_apply_apply]; exact hw
  have hyv_sum : ∑ i, yv i = n • ∫ z, z ∂uniformOn Ks := by
    dsimp only [yv]
    rw [← map_sum, hy₀_sum, hcK, map_smul, e.symm_apply_apply, Nat.cast_smul_eq_nsmul]
  let fs (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (∑ j : I, |(q j).1 w - ((q j).2 + (q j).1 z₀)|) - ‖w‖ ^ 2
  have hfs_cont : Continuous fs := by unfold fs; fun_prop
  have hfs_le : ∑ i, fs (yv i) ≤ (n : ℝ) * ∫ z, fs z ∂uniformOn Ks := by
    have htc : Continuous target := by unfold target; fun_prop
    rw [show μK = (uniformOn Ks).map e from hmap_u.symm,
      integral_map e.continuous.measurable.aemeasurable htc.aestronglyMeasurable] at hfinal
    have := body_prob hKs
    have hL : ∑ i, target (y₀ i) = (n : ℝ) * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ i, fs (yv i) := by
      have hi (i : Fin n) : target (y₀ i) = (d : ℝ) * (R : ℝ) ^ 2 + fs (yv i) := by
        simpa only [yv, e.apply_symm_apply] using htarget_eq (yv i)
      simp only [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hI : (∫ z, target (e z) ∂uniformOn Ks) =
        (d : ℝ) * (R : ℝ) ^ 2 + ∫ z, fs z ∂uniformOn Ks := by
      simp only [htarget_eq]
      rw [integral_add (integrable_const _) (body_int_cont hKs hfs_cont),
        integral_const, probReal_univ, one_smul]
    rw [hL, hI, mul_add] at hfinal
    linarith
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i => yv i - z₀
  have hcent : ∫ z, z ∂uniformOn Ks = z₀ + ∫ z, z ∂uniformOn K := by
    have := body_prob hK
    have hmap := integral_map (μ := uniformOn K) (φ := fun w : EuclideanSpace ℝ (Fin d) => z₀ + w)
      (f := fun z : EuclideanSpace ℝ (Fin d) => z)
      (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) => z₀ + w).measurable.aemeasurable
      aestronglyMeasurable_id
    have hidK : Integrable (fun w : EuclideanSpace ℝ (Fin d) => w) (uniformOn K) :=
      body_int_cont hK continuous_id
    rw [← translate_uniformOn hK z₀, hmap,
      integral_add (integrable_const z₀) hidK,
      integral_const, probReal_univ, one_smul]
  refine ⟨x, fun i => ?_, ?_, ?_⟩
  · obtain ⟨w, hw, he⟩ := hyv_mem i
    change yv i - z₀ ∈ K
    rw [← he, add_sub_cancel_left]
    exact hw
  · have : ∑ i, x i = (∑ i, yv i) - n • z₀ := by simp [x, Finset.sum_sub_distrib]
    rw [this, hyv_sum, hcent, nsmul_add, add_sub_cancel_left]
  · have hpt (w : EuclideanSpace ℝ (Fin d)) :
        f (w - z₀) = fs w + 2 * ⟪w, z₀⟫ - ‖z₀‖ ^ 2 := by
      have hcut (j : I) : |(q j).1 (w - z₀) - (q j).2| = |(q j).1 w - ((q j).2 + (q j).1 z₀)| := by
        rw [map_sub]; ring_nf
      unfold f fs
      simp only [hcut, norm_sub_sq_real]
      ring
    have hint_fs : (∫ z, f z ∂uniformOn K) =
        (∫ z, fs z ∂uniformOn Ks) + 2 * ⟪∫ z, z ∂uniformOn Ks, z₀⟫ - ‖z₀‖ ^ 2 := by
      have := body_prob hK
      have := body_prob hKs
      have h1 : (∫ z, f z ∂uniformOn K) = ∫ w, f (w - z₀) ∂uniformOn Ks := by
        rw [← translate_uniformOn hK z₀,
          integral_map (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) => z₀ + w).measurable.aemeasurable
            (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) => f (w - z₀)).aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp [add_sub_cancel_left])
      have hi2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) => 2 * ⟪w, z₀⟫) (uniformOn Ks) :=
        (((innerSL ℝ z₀).integrable_comp (body_int_cont hKs continuous_id)).const_mul 2).congr
          (Eventually.of_forall fun w => by simp [real_inner_comm])
      have hi1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) => fs w) (uniformOn Ks) :=
        body_int_cont hKs hfs_cont
      have hi12 : Integrable (fun w : EuclideanSpace ℝ (Fin d) => fs w + 2 * ⟪w, z₀⟫) (uniformOn Ks) :=
        hi1.add hi2
      rw [h1]
      simp only [hpt]
      rw [integral_sub hi12 (integrable_const _),
        integral_add hi1 hi2,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      congr 1; congr 1; congr 1
      have hi := (innerSL ℝ z₀).integral_comp_comm (body_int_cont hKs continuous_id)
      simp only [innerSL_apply_apply] at hi
      simpa [real_inner_comm] using hi
    have hsum_in : ∑ i, ⟪yv i, z₀⟫ = (n : ℝ) * ⟪∫ z, z ∂uniformOn Ks, z₀⟫ := by
      rw [← sum_inner, hyv_sum, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
    have hsum_f : ∑ i, f (x i) = (∑ i, fs (yv i)) + 2 * ∑ i, ⟪yv i, z₀⟫ - (n : ℝ) * ‖z₀‖ ^ 2 := by
      simp only [x, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_f, hsum_in, hint_fs]
    linarith

end Helpers

theorem main : H1 → H2 → OMA.R_finance_convex_body_complete_mixability_R2_H2_R1.H2 := by
  intro h1 h2 d hd S P hP _ I _ q _
  by_cases hhigh : 9000 ≤ d
  · exact high_dim_case hP (h1 d hhigh P hP) q
  · exact low_dim_case hP (h2 d hd (by omega)) q

end OMA.R_finance_convex_body_complete_mixability_R2_H2_R1_H2_R1
