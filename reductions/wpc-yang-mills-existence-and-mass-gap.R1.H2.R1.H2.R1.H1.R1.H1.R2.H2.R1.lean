import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2
-- Credit: @vince-gonzalez

/-!
# The stress tensor's own gap controls every one-field gap

The target asks that the one-field gaps, one for each engineering dimension, stay bounded
below. This split uses the hypothesis in dimension 4 only, where the stress tensor lives.

Idea. The stress tensor generates translations of every field, so it couples to every pair of
excitations. If its own states have no energy in `(0, b)`, then moving a local field through a
distance `R` can be computed from the flux of the stress tensor through a plane halfway along,
at distance about `R / 2` from both insertions. Locality and the gap `b` make that flux decay
exponentially in `R`, at a rate that depends on `b` and not on the field. In the free field of
mass `m` the numbers are `b = 2 * m` and decay rate `m`.

H1 is this first stage: a gap in dimension 4 gives one spatial decay rate for the connected
two-point functions of all fields with compactly supported test functions.
H2 is the converse stage: a common spatial decay rate leaves no one-field states of low energy.

The paragraph above is motivation, not a proof, and both hypotheses are open here. What is
proved below is that they suffice; this includes the density of compactly supported functions
in Schwartz space (`compact_support_dense`), which removes the support condition at the end.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff
open scoped Topology InnerProductSpace

noncomputable section

/-- A gap for the fields of dimension 4 gives one exponential rate of spatial decay for the
connected two-point functions of all fields. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∃ k : ℕ, ∀ (v : T.Field 4) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ (l : T.labels.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.theory.fields.field l f T.theory.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.theory.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.theory.fields.vacuum.1 * inner ℂ T.theory.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|))

/-- One exponential rate of spatial decay for all fields leaves no low-energy one-field
states, for compactly supported test functions. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∃ c : ℝ, 0 < c ∧ ∀ (l : T.labels.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.theory.fields.field l f T.theory.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.theory.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.theory.fields.vacuum.1 * inner ℂ T.theory.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|))) →
    ∃ k : ℕ, ∀ (l : T.labels.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field l f T.theory.fields.vacuum).1 = 0

/-- Compactly supported Schwartz functions are sequentially dense. -/
lemma compact_support_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SchwartzMap E F) :
    ∃ u : ℕ → SchwartzMap E F, (∀ j, HasCompactSupport (u j : E → F)) ∧
      Tendsto u atTop (𝓝 f) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let r : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hr1 : ∀ j, r j ≤ 1 := fun j => inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith)
  let c : ℕ → E → ℝ := fun j x => χ (r j • x)
  have hcs : ∀ j, ContDiff ℝ ∞ (c j) := fun j =>
    χ.contDiff.comp (contDiff_const_smul (r j))
  have hcc : ∀ j, HasCompactSupport (c j) := fun j =>
    χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r j) (hr0 j).ne')
  have hM : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖iteratedFDeriv ℝ i (c j) x‖ ≤ M := by
    intro i
    have hc : Continuous (iteratedFDeriv ℝ i (χ : E → ℝ)) :=
      (χ.contDiff (n := ⊤)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := (χ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous hc
    refine ⟨M, (norm_nonneg _).trans (hM 0), fun j x => ?_⟩
    let L : E →L[ℝ] E := r j • ContinuousLinearMap.id ℝ E
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      change ‖r j • y‖ ≤ 1 * ‖y‖
      rw [norm_smul, Real.norm_of_nonneg (hr0 j).le]
      exact mul_le_mul_of_nonneg_right (hr1 j) (norm_nonneg y)
    have he : iteratedFDeriv ℝ i (c j) x =
        (iteratedFDeriv ℝ i (χ : E → ℝ) (L x)).compContinuousLinearMap fun _ => L :=
      L.iteratedFDeriv_comp_right (χ.contDiff (n := ⊤)) x (by exact_mod_cast le_top)
    rw [he]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc _ ≤ ‖iteratedFDeriv ℝ i (χ : E → ℝ) (L x)‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
      _ ≤ M := by
          rw [mul_one]
          exact hM _
  choose M hM0 hM using hM
  have hsm : ∀ j, ContDiff ℝ ∞ fun x => c j x • f x := fun j => (hcs j).smul (f.smooth ⊤)
  have hsc : ∀ j, HasCompactSupport fun x => c j x • f x := fun j => (hcc j).smul_right
  let u : ℕ → SchwartzMap E F := fun j => (hsc j).toSchwartzMap (hsm j)
  have hu : ∀ j x, u j x = c j x • f x := fun _ _ => rfl
  refine ⟨u, hsc, ((schwartz_withSeminorms ℝ E F).tendsto_nhds_atTop u f).2 ?_⟩
  rintro ⟨k, n⟩ ε hε
  let S : ℕ → ℝ := fun i => SchwartzMap.seminorm ℝ (k + 1) i f
  let K : ℝ := (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i * S (n - i)) + S n
  have hS : ∀ i, 0 ≤ S i := fun i => apply_nonneg _ _
  have hK : 0 ≤ K := add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i)) (hS _)) (hS n)
  have hbound : ∀ j, SchwartzMap.seminorm ℝ k n (u j - f) ≤ r j * K := by
    intro j
    refine SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg (hr0 j).le hK) fun x => ?_
    have hfun : (⇑(u j - f) : E → F) = (fun x => c j x • f x) - ⇑f := by
      ext y
      rfl
    rcases lt_or_ge ‖x‖ ((j : ℝ) + 1) with hx | hx
    · have hz : (⇑(u j - f) : E → F) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have h1 : c j y = 1 := by
          refine χ.one_of_mem_closedBall ?_
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hr0 j).le]
          change ((j : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
          rw [inv_mul_le_one₀ (by positivity)]
          exact le_of_lt hy
        rw [hfun]
        simp [h1]
      have h0 : iteratedFDeriv ℝ n (⇑(u j - f)) x = 0 := by
        rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
        exact congrFun iteratedFDeriv_fun_zero x
      rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (hr0 j).le hK
    · have hd : iteratedFDeriv ℝ n (⇑(u j - f)) x =
          iteratedFDeriv ℝ n (fun x => c j x • f x) x - iteratedFDeriv ℝ n f x := by
        rw [hfun]
        exact iteratedFDeriv_sub_apply
          ((hsm j).of_le (by exact_mod_cast le_top)).contDiffAt (f.smooth n).contDiffAt
      have h1 : ‖iteratedFDeriv ℝ n (fun x => c j x • f x) x‖ ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (n - i) f x‖ :=
        (norm_iteratedFDeriv_smul_le (hcs j) (f.smooth ⊤) x (by exact_mod_cast le_top)).trans
          (Finset.sum_le_sum fun i _ => by
            gcongr
            exact hM i j x)
      have h2 : ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖ ≤ K := by
        rw [hd]
        calc _ ≤ ‖x‖ ^ (k + 1) * ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i *
              ‖iteratedFDeriv ℝ (n - i) f x‖) + ‖iteratedFDeriv ℝ n f x‖) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
          _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i *
              (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖)) +
              ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n f x‖ := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          _ ≤ K := by
              refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
                (SchwartzMap.le_seminorm ℝ (k + 1) n f x)
              exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ (k + 1) (n - i) f x)
                (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
      have hrx : 1 ≤ r j * ‖x‖ := by
        change 1 ≤ ((j : ℝ) + 1)⁻¹ * ‖x‖
        rwa [← div_eq_inv_mul, one_le_div (by positivity)]
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖
          ≤ (r j * ‖x‖) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖) :=
            le_mul_of_one_le_left (by positivity) hrx
        _ = r j * (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖) := by ring
        _ ≤ r j * K := mul_le_mul_of_nonneg_left h2 (hr0 j).le
  have hlim : Tendsto (fun j => r j * K) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const K
    simpa [r] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun j hj => (hbound j).trans_lt (hN j hj)⟩

theorem main : H1 → H2 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 g C order T hn hg hreg hord hp hcurv hstress hdim
  obtain ⟨k, hk⟩ := h2 g C order T hn hg hreg hord hp hcurv hstress
    (h1 g C order T hn hg hreg hord hp hcurv hstress (hdim 4))
  refine ⟨k, fun d v f => ?_⟩
  obtain ⟨w, hw, hlim⟩ := compact_support_dense f
  let P := T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
  have hc : Continuous fun h : YangMills.TestFunction =>
      P (T.theory.fields.field (T.toLabel d v) h T.theory.fields.vacuum).1 :=
    P.continuous.comp
      (hp.reconstruction.wightman.w1.domain.tempered (T.toLabel d v) T.theory.fields.vacuum)
  have h0 : ∀ j, P (T.theory.fields.field (T.toLabel d v) (w j)
      T.theory.fields.vacuum).1 = 0 := fun j => hk (T.toLabel d v) (w j) (hw j)
  have ht := (hc.tendsto f).comp hlim
  refine tendsto_nhds_unique ht ?_
  simp only [Function.comp_def, h0]
  exact tendsto_const_nhds

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
