import OMAStatements.S_mo_333048
import Mathlib

-- Credit: @Qwert-ly

section

open MeasureTheory Filter Set
open scoped Topology

private abbrev V := Fin 3 → ℝ

private noncomputable def Q : Set V := univ.pi fun _ => Icc (0 : ℝ) 1

private noncomputable def wrap (x : V) : V := fun i => Int.fract (x i)

-- The copies of the bump agree with the constant function near every seam.
private lemma periodize {v : V → ℂ} (hv : ContDiff ℝ 1 v)
    (hs : ∀ x, v x ≠ 1 → ∀ i, x i ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ContDiff ℝ 1 (v ∘ wrap) ∧ ∀ x ∈ Q, v ∘ wrap =ᶠ[𝓝 x] v := by
  have near : ∀ x ∈ Q, v ∘ wrap =ᶠ[𝓝 x] v := by
    intro x hx
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    change v (wrap y) = v y
    by_cases he : wrap y = y
    · rw [he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    change Int.fract (y i) ≠ y i at hi
    have h₁ : v y = 1 := by
      by_contra h
      have a := hs y h i
      exact hi (Int.fract_eq_self.mpr ⟨by linarith [a.1], by linarith [a.2]⟩)
    rw [h₁]
    by_contra h
    have a := hs (wrap y) h i
    change y i - (⌊y i⌋ : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) at a
    have b := hx i (mem_univ i)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have d := (norm_le_pi_norm (y - x) i).trans_lt hy
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at d
    have hf : |(⌊y i⌋ : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]
    have hz : ⌊y i⌋ = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hf)
    exact hi (by simp [Int.fract, hz])
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, near⟩
  let g : V → V := fun y => y - fun i => (⌊x i⌋ : ℝ)
  have hg : ContDiff ℝ 1 g := contDiff_id.sub contDiff_const
  have hx : g x ∈ Q := fun i _ => ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  apply (hv.comp hg).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(near (g x) hx).comp_tendsto (hg.continuous.tendsto x)] with y hy
  have hw : wrap (g y) = wrap y := by
    funext i
    exact Int.fract_sub_intCast (y i) ⌊x i⌋
  simpa only [Function.comp_apply, hw] using hy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333048.main) := by
  intro hmain
  obtain ⟨ε, hε, hu⟩ := hmain 3 (by norm_num) 1 one_pos
  obtain ⟨f, hs, hc, hd, hf, h0⟩ := exists_contDiff_tsupport_subset (n := 1)
    (Metric.ball_mem_nhds (0 : V) (by norm_num : (0 : ℝ) < 1))
  have hd1 : ContDiff ℝ 1 f := hd
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd1 (by simp)
  let r := min (1 / 4 : ℝ) (ε / (24 * (K : ℝ) ^ 2 + 8))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hrε : r * (24 * (K : ℝ) ^ 2 + 8) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 24 * (K : ℝ) ^ 2 + 8)).mp (min_le_right _ _)
  let c : V := fun _ => 1 / 2
  let T : V → V := fun x => r⁻¹ • (x - c)
  let v : V → ℂ := fun x => ((1 - f (T x) : ℝ) : ℂ)
  let B : Set V := Icc (fun _ => 1 / 2 - r) (fun _ => 1 / 2 + r)
  have hT : ContDiff ℝ 1 T := (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hv : ContDiff ℝ 1 v := Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub (hd1.comp hT))
  have supp (x : V) (hx : v x ≠ 1) : x ∈ B := by
    have hn : f (T x) ≠ 0 := fun h => hx (by simp [v, h])
    have h : T x ∈ Metric.ball (0 : V) 1 := hs (subset_tsupport f hn)
    rw [Metric.mem_ball, dist_zero_right, show T x = r⁻¹ • (x - c) from rfl,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_lt_one₀ hr] at h
    have hi (i : Fin 3) : |x i - 1 / 2| < r :=
      (norm_le_pi_norm (x - c) i).trans_lt h
    constructor <;> intro i <;> linarith [(abs_lt.mp (hi i)).1, (abs_lt.mp (hi i)).2]
  obtain ⟨hper, near⟩ := periodize hv (by
    intro x hx i
    have h := supp x hx
    constructor <;> linarith [h.1 i, h.2 i])
  let u := v ∘ wrap
  have hp (i : Fin 3) (x : V) : u (Function.update x i (x i + 1)) = u x := by
    change v (wrap (Function.update x i (x i + 1))) = v (wrap x)
    apply congrArg v
    funext j
    by_cases h : j = i <;> simp [wrap, h, Int.fract_add_one]
  have hBQ : B ⊆ Q := by
    intro x hx i _
    constructor <;> linarith [hx.1 i, hx.2 i]
  let E : V → ℝ := fun x =>
    (∑ i : Fin 3, ‖fderiv ℝ u x (Pi.single i (1 : ℝ))‖ ^ 2) +
      1 / 2 * (1 - ‖u x‖ ^ 2) ^ 2
  have hoff : ∀ x ∈ Q \ B, E x = 0 := by
    intro x hx
    have he : u =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      refine (near x hx.1).trans ?_
      have hB : IsClosed B := isClosed_Icc
      filter_upwards [hB.isOpen_compl.mem_nhds (show x ∈ Bᶜ from hx.2)] with y hy
      by_contra h
      exact hy (supp y h)
    simp [E, he.eq_of_nhds, he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
  -- Scaling costs one inverse radius in the Lipschitz bound.
  have bound (x : V) : ‖fderiv ℝ v x‖ ≤ (K : ℝ) / r := by
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards with y
    change ‖((1 - f (T y) : ℝ) : ℂ) - ((1 - f (T x) : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, sub_sub_sub_cancel_left, norm_sub_rev]
    have h := hK.dist_le_mul (T y) (T x)
    rw [dist_eq_norm, dist_eq_norm, show T y - T x = r⁻¹ • (y - x) by
      simp only [T, ← smul_sub, sub_sub_sub_cancel_right], norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le, ← mul_assoc, ← div_eq_mul_inv] at h
    exact h
  have hE (x : V) (hx : x ∈ B) : ‖E x‖ ≤ 3 * ((K : ℝ) / r) ^ 2 + 1 / 2 := by
    have he : u =ᶠ[𝓝 x] v := near x (hBQ hx)
    rw [Real.norm_of_nonneg (show 0 ≤ E x by unfold E; positivity)]
    unfold E
    rw [he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds]
    apply add_le_add
    · calc
        _ ≤ ∑ _i : Fin 3, ((K : ℝ) / r) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact ((fderiv ℝ v x).unit_le_opNorm (Pi.single i (1 : ℝ))
            (by simp [Pi.norm_single])).trans (bound x)
        _ = _ := by simp
    · have a : f (T x) ∈ Icc (0 : ℝ) 1 := hf ⟨T x, rfl⟩
      have b : ‖v x‖ ≤ 1 := by
        rw [show v x = ((1 - f (T x) : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [a.1, a.2]
      have d : ‖v x‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr b
      have e : (1 - ‖v x‖ ^ 2) ^ 2 ≤ 1 :=
        (sq_le_one_iff₀ (sub_nonneg.mpr d)).mpr (by linarith [sq_nonneg ‖v x‖])
      linarith
  have hvol : volume.real B = (2 * r) ^ 3 := by
    unfold B Measure.real
    have hab : (fun _ : Fin 3 => 1 / 2 - r) ≤ (fun _ => 1 / 2 + r) := by
      intro i
      linarith
    rw [Real.volume_Icc_pi_toReal hab]
    simp only [show 1 / 2 + r - (1 / 2 - r) = 2 * r by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have henergy : ∫ x in Q, E x < ε := by
    have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ hBQ hoff]
    calc
      _ ≤ ‖∫ x in B, E x‖ := le_abs_self _
      _ ≤ (3 * ((K : ℝ) / r) ^ 2 + 1 / 2) * volume.real B :=
        norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hE
      _ = 24 * (K : ℝ) ^ 2 * r + 4 * r ^ 3 := by rw [hvol]; field_simp; ring
      _ < ε := by nlinarith [mul_nonneg hr.le (show 0 ≤ 1 - r ^ 2 by nlinarith)]
  have hclose := hu u hp hper henergy c
  have hcQ : c ∈ Q := fun _ _ => ⟨by norm_num [c], by norm_num [c]⟩
  have hzero : u c = 0 := (near c hcQ).eq_of_nhds.trans (by simp [v, T, h0])
  rw [hzero] at hclose
  norm_num at hclose

end
