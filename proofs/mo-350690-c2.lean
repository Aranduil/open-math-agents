import OMAStatements.S_mo_350690_c2
import Mathlib

open Complex Metric Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-!
Proof outline.

1. The real power series of g at the origin is extended to a holomorphic function G of n complex
   variables (`complexify`), and a real critical point of g is a critical point of G
   (`crit_transfer`).
2. `crit_complex`: critical points of G near the origin lie on the zero level of G. The set
   W of points (x, t) with dG(x) = 0 and G(x) = t is a common zero set of holomorphic functions,
   and t is constant along every holomorphic disc in W (chain rule).
3. `elim`: for a common zero set W of holomorphic functions in (x, t) near the origin on which t
   is constant along every holomorphic disc, the points of W near the origin have t = 0.
   Induction on the number of x variables. One function of the family is divided by a power of
   t (`div_order`) until it does not vanish identically on t = 0; a direction v is chosen along
   which it has isolated zeros; W is projected along v. The projection is again a common zero
   set: its equations are the products over the roots s of the divided function of the values
   of the functions of the linear span (`root_family`, `span_avoid`); these products are
   holomorphic because the power sums over the roots are contour integrals (`roots_list`,
   `param_circle`, `prod_of_psums`). A holomorphic disc in the projection lifts over a smaller
   disc to a holomorphic disc in W (`lift_disc`): uncountably many points of the disc have a
   root of the same multiplicity m + 1, these accumulate, and near an accumulation point the
   root is the unique simple zero of the m-th derivative, hence holomorphic.
-/

namespace OMA.P_mo_350690_c2

section PartA

/-- Cauchy estimate in a normed space. -/
lemma cauchy_est {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {h : X → ℂ} {x : X} {r M : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ h (ball x r)) (hM : ∀ y ∈ ball x r, ‖h y‖ ≤ M) :
    ‖fderiv ℂ h x‖ ≤ 2 * M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set k : ℂ → ℂ := fun s => h (x + s • w) with hkdef
  have hmaps : ∀ s ∈ closedBall (0:ℂ) (r / (2 * ‖w‖)), x + s • w ∈ ball x r := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have : ‖s‖ ≤ r / (2 * ‖w‖) := by simpa using hs
    calc ‖s‖ * ‖w‖ ≤ r / (2 * ‖w‖) * ‖w‖ := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hkd : ∀ s ∈ closedBall (0:ℂ) (r / (2 * ‖w‖)), DifferentiableAt ℂ k s := by
    intro s hs
    have h1 : DifferentiableAt ℂ h (x + s • w) :=
      hd.differentiableAt (isOpen_ball.mem_nhds (hmaps s hs))
    exact h1.comp s (by fun_prop)
  have hk : fderiv ℂ h x w = deriv k 0 := by
    have h1 : HasFDerivAt h (fderiv ℂ h x) (x + (0:ℂ) • w) := by
      simpa using (hd.differentiableAt (ball_mem_nhds x hr)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℂ => x + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const w).const_add x
    exact (h1.comp_hasDerivAt 0 h2).deriv.symm
  rw [hk]
  have hρ : 0 < r / (2 * ‖w‖) := by positivity
  have hdc : DiffContOnCl ℂ k (ball 0 (r / (2 * ‖w‖))) :=
    DifferentiableOn.diffContOnCl_ball (U := closedBall 0 (r / (2 * ‖w‖)))
      (fun s hs => (hkd s hs).differentiableWithinAt) subset_rfl
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc (C := M)
    (fun z hz => hM _ (hmaps z (sphere_subset_closedBall hz)))
  calc ‖deriv k 0‖ ≤ M / (r / (2 * ‖w‖)) := this
    _ = 2 * M / r * ‖w‖ := by field_simp

/-- A circle integral of a holomorphic function of a parameter and the circle variable is
holomorphic in the parameter. -/
lemma param_circle {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {O : Set (P × ℂ)} (hO : IsOpen O) {ψ : P × ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ O)
    {Ω : Set P} {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hsub : Ω ×ˢ sphere c R ⊆ O) :
    DifferentiableOn ℂ (fun u => ∮ s in C(c, R), ψ (u, s)) Ω := by
  intro u₀ hu₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have : ProperSpace P := FiniteDimensional.proper ℂ P
  obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := u₀))
    (isCompact_sphere c R) hO (by
      rintro ⟨u, s⟩ ⟨hu, hs⟩; rw [mem_singleton_iff] at hu; subst hu; exact hsub ⟨hu₀, hs⟩)
  obtain ⟨ε', hε', hεU⟩ := Metric.isOpen_iff.1 hU u₀ (hsU rfl)
  set ε := ε' / 3 with hεdef
  have hε : 0 < ε := by positivity
  have hK : closedBall u₀ (2 * ε) ×ˢ sphere c R ⊆ O := fun p hp =>
    hUV ⟨hεU (lt_of_le_of_lt (mem_closedBall.1 hp.1) (by rw [hεdef]; linarith)), hsV hp.2⟩
  have hKc : IsCompact (closedBall u₀ (2 * ε) ×ˢ sphere c R) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere c R)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hψ.continuousOn.mono hK)
  have hmem : ∀ u ∈ closedBall u₀ (2 * ε), ∀ θ : ℝ, (u, circleMap c R θ) ∈ O := fun u hu θ =>
    hK ⟨hu, circleMap_mem_sphere c hR θ⟩
  have hda : ∀ u ∈ closedBall u₀ (2 * ε), ∀ θ : ℝ,
      DifferentiableAt ℂ (fun u => ψ (u, circleMap c R θ)) u := by
    intro u hu θ
    have h1 : DifferentiableAt ℂ ψ (u, circleMap c R θ) :=
      hψ.differentiableAt (hO.mem_nhds (hmem u hu θ))
    exact h1.comp u (by fun_prop)
  set F : P → ℝ → ℂ := fun u θ => deriv (circleMap c R) θ • ψ (u, circleMap c R θ) with hF
  set F' : P → ℝ → (P →L[ℂ] ℂ) := fun u θ =>
    deriv (circleMap c R) θ • fderiv ℂ (fun u => ψ (u, circleMap c R θ)) u with hF'
  have hcont : ∀ u ∈ closedBall u₀ (2 * ε), Continuous (F u) := by
    intro u hu
    have h1 : Continuous fun θ : ℝ => ψ (u, circleMap c R θ) :=
      hψ.continuousOn.comp_continuous (by fun_prop) (fun θ => hmem u hu θ)
    have h2 : Continuous (deriv (circleMap c R)) := by
      have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := by
        funext θ; simp
      rw [this]; fun_prop
    exact h2.smul h1
  have hDcont : Continuous fun θ : ℝ => fderiv ℂ (fun u => ψ (u, circleMap c R θ)) u₀ := by
    have huc := hKc.uniformContinuousOn_of_continuous (hψ.continuousOn.mono hK)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.continuous_iff]
    intro θ η hη
    obtain ⟨δ, hδ, hδ'⟩ := huc (η * ε / 4) (by positivity)
    have hcm : Continuous (circleMap c R) := continuous_circleMap c R
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuous_iff.1 hcm θ δ hδ
    refine ⟨δ₂, hδ₂, fun θ' hθ' => ?_⟩
    rw [dist_eq_norm, ← fderiv_sub (hda u₀ (mem_closedBall_self (by positivity)) θ')
      (hda u₀ (mem_closedBall_self (by positivity)) θ)]
    have hb : ball u₀ ε ⊆ closedBall u₀ (2 * ε) := fun y hy =>
      mem_closedBall.2 (le_trans (mem_ball.1 hy).le (by linarith))
    have := cauchy_est (h := (fun u => ψ (u, circleMap c R θ')) - fun u => ψ (u, circleMap c R θ))
      (x := u₀) (M := η * ε / 4) hε
      (fun y hy => ((hda y (hb hy) θ').sub (hda y (hb hy) θ)).differentiableWithinAt)
      (fun y hy => by
        have h1 := hδ' (y, circleMap c R θ') ⟨hb hy, circleMap_mem_sphere c hR θ'⟩
          (y, circleMap c R θ) ⟨hb hy, circleMap_mem_sphere c hR θ⟩
          (by rw [Prod.dist_eq]; simpa using hδ₂' θ' hθ')
        rw [dist_eq_norm] at h1
        exact h1.le)
    calc _ ≤ 2 * (η * ε / 4) / ε := this
      _ = η / 2 := by field_simp; ring
      _ < η := by linarith
  have key : HasFDerivAt (fun u => ∫ θ, F u θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))))
      (∫ θ, F' u₀ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi)))) u₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => |R| * (2 * M / ε))
      (ball_mem_nhds u₀ hε) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [ball_mem_nhds u₀ hε] with u hu
      exact (hcont u (mem_closedBall.2 (le_trans (mem_ball.1 hu).le (by linarith)))).aestronglyMeasurable
    · exact (hcont u₀ (mem_closedBall_self (by positivity))).integrableOn_Ioc
    · have h2 : Continuous (deriv (circleMap c R)) := by
        have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := by
          funext θ; simp
        rw [this]; fun_prop
      exact (h2.smul hDcont).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ u hu => ?_
      rw [hF']
      simp only
      rw [norm_smul]
      have h1 : ‖deriv (circleMap c R) θ‖ = |R| := by simp
      rw [h1]
      gcongr
      have hb : ball u (ε) ⊆ closedBall u₀ (2 * ε) := fun y hy =>
        mem_closedBall.2 (by
          have := dist_triangle y u u₀
          have := mem_ball.1 hy; have := mem_ball.1 hu; linarith)
      exact cauchy_est hε (fun y hy => (hda y (hb hy) θ).differentiableWithinAt)
        (fun y hy => hM _ ⟨hb hy, circleMap_mem_sphere c hR θ⟩)
    · exact integrable_const _
    · refine Filter.Eventually.of_forall fun θ u hu => ?_
      exact ((hda u (mem_closedBall.2 (le_trans (mem_ball.1 hu).le (by linarith))) θ).hasFDerivAt).const_smul (deriv (circleMap c R) θ)
  have heq : (fun u => ∮ s in C(c, R), ψ (u, s))
      = fun u => ∫ θ, F u θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))) := by
    funext u
    simp [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, hF]
  rw [heq]
  exact key.differentiableAt

end PartA

section PartB

lemma slice_diff {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {O : Set (P × ℂ)}
    (hO : IsOpen O) {F : P × ℂ → ℂ} (hF : DifferentiableOn ℂ F O) (u : P) :
    DifferentiableOn ℂ (fun z => F (u, z)) {z | (u, z) ∈ O} := by
  intro z hz
  exact ((hF.differentiableAt (hO.mem_nhds hz)).comp z (by fun_prop)).differentiableWithinAt

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

/-- The derivative in the last variable of a holomorphic function is holomorphic. -/
lemma deriv_snd_diff {O : Set (P × ℂ)} (hO : IsOpen O) {F : P × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F O) :
    DifferentiableOn ℂ (fun p : P × ℂ => deriv (fun z => F (p.1, z)) p.2) O := by
  rintro ⟨u₀, s₀⟩ hp
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hO _ hp
  set ρ := ρ' / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  have hin : ∀ u z, dist u u₀ < ρ → dist z s₀ < 3 * ρ → (u, z) ∈ O := fun u z hu hz =>
    hball (by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (by rw [hρdef] at hu; simp only; linarith) (by rw [hρdef] at hz; simp only; linarith))
  set O' : Set ((P × ℂ) × ℂ) := {q | (q.1.1, q.2) ∈ O ∧ q.2 ≠ q.1.2} with hO'def
  have hO' : IsOpen O' :=
    IsOpen.inter (hO.preimage (by fun_prop)) (isOpen_ne_fun (by fun_prop) (by fun_prop))
  set ψ : (P × ℂ) × ℂ → ℂ := fun q => ((q.2 - q.1.2) ^ 2)⁻¹ • F (q.1.1, q.2) with hψdef
  have hψ : DifferentiableOn ℂ ψ O' := by
    intro q hq
    have h1 : DifferentiableAt ℂ F (q.1.1, q.2) := hF.differentiableAt (hO.mem_nhds hq.1)
    have h2 : DifferentiableAt ℂ (fun q : (P × ℂ) × ℂ => F (q.1.1, q.2)) q :=
      h1.comp q (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun q : (P × ℂ) × ℂ => ((q.2 - q.1.2) ^ 2)⁻¹) q :=
      DifferentiableAt.inv (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.2 hq.2))
    exact (h3.smul h2).differentiableWithinAt
  have hΩ : IsOpen (ball u₀ ρ ×ˢ ball s₀ ρ : Set (P × ℂ)) := isOpen_ball.prod isOpen_ball
  have h0mem : ((u₀, s₀) : P × ℂ) ∈ ball u₀ ρ ×ˢ ball s₀ ρ := ⟨mem_ball_self hρ, mem_ball_self hρ⟩
  have key := param_circle hO' hψ (Ω := ball u₀ ρ ×ˢ ball s₀ ρ) (c := s₀) (R := 2 * ρ)
    (by positivity) (by
      rintro ⟨⟨u, s⟩, z⟩ ⟨⟨hu, hs⟩, hz⟩
      rw [mem_sphere] at hz
      rw [mem_ball] at hu hs
      refine ⟨hin u z hu (by rw [hz]; linarith), ?_⟩
      intro h
      have h' : z = s := h
      rw [h'] at hz; linarith)
  have hd := (key.differentiableAt (hΩ.mem_nhds h0mem)).const_smul ((2 * Real.pi * I : ℂ)⁻¹)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hΩ.mem_nhds h0mem] with p hp'
  have := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (U := ball s₀ (3 * ρ)) isOpen_ball (c := s₀) (w₀ := p.2) (R := 2 * ρ)
    (f := fun z => F (p.1, z)) (closedBall_subset_ball (by linarith))
    (fun z hz => ((hF.differentiableAt (hO.mem_nhds (hin p.1 z hp'.1 hz))).comp z
      (by fun_prop)).differentiableWithinAt) (ball_subset_ball (by linarith) hp'.2)
  rw [← this]
  rfl

lemma iter_deriv_snd_diff {O : Set (P × ℂ)} (hO : IsOpen O) {F : P × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F O) (n : ℕ) :
    DifferentiableOn ℂ (fun p : P × ℂ => iteratedDeriv n (fun z => F (p.1, z)) p.2) O := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    refine (deriv_snd_diff hO ih).congr fun p _ => ?_
    simp [iteratedDeriv_succ]

/-- Division by the last variable. -/
lemma div_t {Ω : Set P} (hΩ : IsOpen Ω) {r : ℝ} {F : P × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Ω ×ˢ ball 0 r)) (h0 : ∀ u ∈ Ω, F (u, 0) = 0) :
    DifferentiableOn ℂ (fun p : P × ℂ => dslope (fun z => F (p.1, z)) 0 p.2) (Ω ×ˢ ball 0 r) := by
  rintro ⟨u₀, t₀⟩ ⟨hu₀, ht₀⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hB : IsOpen (Ω ×ˢ ball (0:ℂ) r) := hΩ.prod isOpen_ball
  rw [mem_ball, dist_zero_right] at ht₀
  set ρ := (‖t₀‖ + r) / 2 with hρdef
  have hρ1 : ‖t₀‖ < ρ := by rw [hρdef]; linarith
  have hρ2 : ρ < r := by rw [hρdef]; linarith
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ1
  set O' : Set ((P × ℂ) × ℂ) := {q | (q.1.1, q.2) ∈ Ω ×ˢ ball (0:ℂ) r ∧ q.2 ≠ q.1.2 ∧ q.2 ≠ 0}
    with hO'def
  have hO' : IsOpen O' :=
    IsOpen.inter (hB.preimage (by fun_prop)) (IsOpen.inter (isOpen_ne_fun (by fun_prop)
      (by fun_prop)) (isOpen_ne_fun (by fun_prop) (by fun_prop)))
  set ψ : (P × ℂ) × ℂ → ℂ := fun q => (q.2 - q.1.2)⁻¹ • ((q.2)⁻¹ • F (q.1.1, q.2)) with hψdef
  have hψ : DifferentiableOn ℂ ψ O' := by
    intro q hq
    have h1 : DifferentiableAt ℂ F (q.1.1, q.2) := hF.differentiableAt (hB.mem_nhds hq.1)
    have h2 : DifferentiableAt ℂ (fun q : (P × ℂ) × ℂ => F (q.1.1, q.2)) q :=
      h1.comp q (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun q : (P × ℂ) × ℂ => (q.2 - q.1.2)⁻¹) q :=
      DifferentiableAt.inv (by fun_prop) (sub_ne_zero.2 hq.2.1)
    have h4 : DifferentiableAt ℂ (fun q : (P × ℂ) × ℂ => (q.2)⁻¹) q :=
      DifferentiableAt.inv (by fun_prop) hq.2.2
    exact (h3.smul (h4.smul h2)).differentiableWithinAt
  have hΩ' : IsOpen (Ω ×ˢ ball (0:ℂ) ρ : Set (P × ℂ)) := hΩ.prod isOpen_ball
  have h0mem : ((u₀, t₀) : P × ℂ) ∈ Ω ×ˢ ball (0:ℂ) ρ := ⟨hu₀, by simpa using hρ1⟩
  have key := param_circle hO' hψ (Ω := Ω ×ˢ ball (0:ℂ) ρ) (c := 0) (R := ρ) hρ.le (by
      rintro ⟨⟨u, s⟩, z⟩ ⟨⟨hu, hs⟩, hz⟩
      rw [mem_sphere, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right] at hs
      refine ⟨⟨hu, by simp only [mem_ball, dist_zero_right]; rw [hz]; exact hρ2⟩, ?_, ?_⟩
      · intro h; have h' : z = s := h; rw [h'] at hz; linarith
      · intro h; have h' : z = 0 := h; rw [h', norm_zero] at hz; linarith)
  have hd := (key.differentiableAt (hΩ'.mem_nhds h0mem)).const_smul ((2 * Real.pi * I : ℂ)⁻¹)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hΩ'.mem_nhds h0mem] with p hp'
  have hk : DifferentiableOn ℂ (fun z => F (p.1, z)) (ball 0 r) := fun z hz =>
    ((hF.differentiableAt (hB.mem_nhds (Set.mk_mem_prod hp'.1 hz))).comp z (by fun_prop)).differentiableWithinAt
  have hk' : DifferentiableOn ℂ (dslope (fun z => F (p.1, z)) 0) (closedBall 0 ρ) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (hρ.trans hρ2)))).2 hk).mono
      (closedBall_subset_ball hρ2)
  have h1 := hk'.circleIntegral_sub_inv_smul hp'.2
  have h2 : (∮ z in C(0, ρ), ψ (p, z))
      = ∮ z in C(0, ρ), (z - p.2)⁻¹ • dslope (fun z => F (p.1, z)) 0 z := by
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    have hz0 : z ≠ 0 := by
      intro h; rw [h, mem_sphere, dist_self] at hz; linarith
    simp only [hψdef]
    rw [dslope_of_ne _ hz0, slope_def_module, h0 _ hp'.1]
    simp
  simp only [Pi.smul_apply]
  rw [h2, h1, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]

end PartB

section PartC

lemma factor_pow {U : Set ℂ} (hU : IsOpen U) {σ : ℂ} (hσ : σ ∈ U) : ∀ (m : ℕ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f U → analyticOrderAt f σ = m →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g σ ≠ 0 ∧ ∀ z, f z = (z - σ) ^ m * g z := by
  intro m
  induction m with
  | zero =>
    intro f hf ho
    refine ⟨f, hf, ?_, fun z => by simp⟩
    have hfa : AnalyticAt ℂ f σ := hf.analyticAt (hU.mem_nhds hσ)
    rcases analyticOrderAt_eq_zero.1 (by simpa using ho) with h | h
    · exact absurd hfa h
    · exact h
  | succ m ih =>
    intro f hf ho
    have hfσ : f σ = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero; rw [ho]; simp
    have hd : DifferentiableOn ℂ (dslope f σ) U := (differentiableOn_dslope (hU.mem_nhds hσ)).2 hf
    have hmul : ∀ z, f z = (z - σ) * dslope f σ z := fun z => by
      have := sub_smul_dslope f σ z; rw [hfσ, sub_zero] at this; simpa using this.symm
    have ho1 : analyticOrderAt (dslope f σ) σ = m := by
      have hda : AnalyticAt ℂ (dslope f σ) σ := hd.analyticAt (hU.mem_nhds hσ)
      have h2 := analyticOrderAt_mul (f := (· - σ) ^ 1) (g := dslope f σ) (z₀ := σ)
        (by fun_prop) hda
      rw [analyticOrderAt_centeredMonomial] at h2
      have h3 : ((· - σ) ^ 1 * dslope f σ) = f := by funext z; simp [hmul z]
      rw [h3, ho] at h2
      by_cases htop : analyticOrderAt (dslope f σ) σ = ⊤
      · rw [htop] at h2; simp at h2
      · lift analyticOrderAt (dslope f σ) σ to ℕ using htop with k hk
        norm_cast at h2 ⊢
        omega
    obtain ⟨g, hg, hgσ, hfg⟩ := ih _ hd ho1
    exact ⟨g, hg, hgσ, fun z => by rw [hmul, hfg]; ring⟩

lemma sphere_pt {c : ℂ} {R : ℝ} (hR : 0 ≤ R) : c + (R : ℂ) ∈ sphere c R := by
  simp [abs_of_nonneg hR]

lemma zeros_finite {c : ℂ} {R R' : ℝ} (hR : 0 ≤ R) (hRR' : R < R') {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c R')) (hne : ∀ z ∈ sphere c R, f z ≠ 0) :
    {z | z ∈ ball c R ∧ f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    (isCompact_closedBall c R) (fun z hz => ball_subset_closedBall hz.1)
  have hfa : AnalyticOnNhd ℂ f (ball c R') := hf.analyticOnNhd isOpen_ball
  have h0 := hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball c R').isPreconnected (closedBall_subset_ball hRR' hx) (z₀ := x) (by
      rw [accPt_iff_frequently_nhdsNE] at hacc
      exact hacc.mono fun z hz => hz.2)
  exact hne _ (sphere_pt hR)
    (h0 (closedBall_subset_ball hRR' (sphere_subset_closedBall (sphere_pt hR))))

/-- The zeros in a disc, with multiplicity, and the residue formula. -/
lemma roots_list {c : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') : ∀ (n : ℕ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f (ball c R') → (∀ z ∈ sphere c R, f z ≠ 0) →
    {z | z ∈ ball c R ∧ f z = 0}.ncard = n →
    ∃ l : List ℂ, (∀ σ ∈ l, σ ∈ ball c R ∧ f σ = 0) ∧ (∀ z ∈ ball c R, f z = 0 → z ∈ l) ∧
      ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball c R') →
        (∮ z in C(c, R), φ z * (deriv f z / f z)) = (2 * Real.pi * I) * (l.map φ).sum := by
  intro n
  induction n with
  | zero =>
    intro f hf hne hcard
    have hfin := zeros_finite hR.le hRR' hf hne
    have hemp : {z | z ∈ ball c R ∧ f z = 0} = ∅ := (Set.ncard_eq_zero hfin).1 hcard
    refine ⟨[], by simp, fun z hz h0 => ?_, fun φ hφ => ?_⟩
    · have : z ∈ ({z | z ∈ ball c R ∧ f z = 0} : Set ℂ) := ⟨hz, h0⟩
      rw [hemp] at this; exact absurd this (Set.notMem_empty z)
    · simp only [List.map_nil, List.sum_nil, mul_zero]
      have hnz : ∀ z ∈ closedBall c R, f z ≠ 0 := by
        intro z hz h0
        rcases (mem_closedBall.1 hz).lt_or_eq with h | h
        · have : z ∈ ({z | z ∈ ball c R ∧ f z = 0} : Set ℂ) := ⟨h, h0⟩
          rw [hemp] at this; exact this
        · exact hne z h h0
      have hda : ∀ z ∈ closedBall c R,
          DifferentiableAt ℂ (fun z => φ z * (deriv f z / f z)) z := by
        intro z hz
        have hz' := closedBall_subset_ball hRR' hz
        have h1 := hφ.differentiableAt (isOpen_ball.mem_nhds hz')
        have h2 := hf.differentiableAt (isOpen_ball.mem_nhds hz')
        have h3 := (hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz')
        exact h1.mul (h3.div h2 (hnz z hz))
      exact circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
        (fun z hz => (hda z hz).continuousAt.continuousWithinAt)
        (fun z hz => hda z (ball_subset_closedBall hz.1))
  | succ n ih =>
    intro f hf hne hcard
    have hfin := zeros_finite hR.le hRR' hf hne
    have hnon : {z | z ∈ ball c R ∧ f z = 0}.Nonempty := by
      rw [← Set.ncard_pos hfin]; omega
    obtain ⟨σ, hσ, hfσ⟩ := hnon
    have hσ' : σ ∈ ball c R' := ball_subset_ball hRR'.le hσ
    have hot : analyticOrderAt f σ ≠ ⊤ := by
      intro h
      rw [analyticOrderAt_eq_top] at h
      have h0 := (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball c R').isPreconnected hσ' h
      exact hne _ (sphere_pt hR.le)
        (h0 (closedBall_subset_ball hRR' (sphere_subset_closedBall (sphere_pt hR.le))))
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hot
    obtain ⟨g, hg, hgσ, hfg⟩ := factor_pow isOpen_ball hσ' m f hf hm.symm
    have hm1 : m ≠ 0 := by
      rintro rfl
      rw [hfg σ] at hfσ; simp at hfσ; exact hgσ hfσ
    have hgne : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz h => hne z hz (by rw [hfg, h, mul_zero])
    have hZ : {z | z ∈ ball c R ∧ g z = 0} = {z | z ∈ ball c R ∧ f z = 0} \ {σ} := by
      ext z
      simp only [mem_setOf_eq, mem_diff, mem_singleton_iff]
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨⟨hz, by rw [hfg, h, mul_zero]⟩, fun h' => hgσ (h' ▸ h)⟩
      · rintro ⟨⟨hz, h⟩, hne'⟩
        rw [hfg] at h
        rcases mul_eq_zero.1 h with h | h
        · exact absurd (sub_eq_zero.1 ((pow_eq_zero_iff hm1).1 h)) hne'
        · exact ⟨hz, h⟩
    have hcard' : {z | z ∈ ball c R ∧ g z = 0}.ncard = n := by
      have hmem : σ ∈ ({z | z ∈ ball c R ∧ f z = 0} : Set ℂ) := ⟨hσ, hfσ⟩
      rw [hZ, Set.ncard_sdiff_singleton_of_mem hmem, hcard]; rfl
    obtain ⟨l, hl1, hl2, hl3⟩ := ih g hg hgne hcard'
    refine ⟨List.replicate m σ ++ l, ?_, ?_, ?_⟩
    · intro τ hτ
      rcases List.mem_append.1 hτ with h | h
      · rw [List.eq_of_mem_replicate h]; exact ⟨hσ, hfσ⟩
      · exact ⟨(hl1 τ h).1, by rw [hfg, (hl1 τ h).2, mul_zero]⟩
    · intro z hz h0
      by_cases hzσ : z = σ
      · exact List.mem_append_left _ (by rw [hzσ]; exact List.mem_replicate.2 ⟨hm1, rfl⟩)
      · refine List.mem_append_right _ (hl2 z hz ?_)
        rw [hfg] at h0
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd (sub_eq_zero.1 ((pow_eq_zero_iff hm1).1 h)) hzσ
        · exact h
    · intro φ hφ
      have hsub : sphere c R ⊆ ball c R' := fun z hz =>
        closedBall_subset_ball hRR' (sphere_subset_closedBall hz)
      have hzσ : ∀ z ∈ sphere c R, z - σ ≠ 0 := by
        intro z hz h; rw [sub_eq_zero] at h; rw [h, mem_sphere] at hz; rw [mem_ball] at hσ
        linarith
      have hsph : ∀ z ∈ sphere c R, φ z * (deriv f z / f z)
          = (m : ℂ) * ((z - σ)⁻¹ • φ z) + φ z * (deriv g z / g z) := by
        intro z hz
        have hgd := (hg.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
        have hd : HasDerivAt f (m * (z - σ) ^ (m - 1) * 1 * g z + (z - σ) ^ m * deriv g z) z := by
          have h1 : HasDerivAt (fun z => (z - σ) ^ m) (m * (z - σ) ^ (m - 1) * 1) z :=
            ((hasDerivAt_id z).sub_const σ).pow m
          exact (h1.mul hgd).congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)
        rw [hd.deriv, hfg z]
        have hgz := hgne z hz
        have := hzσ z hz
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1
        simp only [Nat.succ_sub_one, smul_eq_mul]
        rw [pow_succ]
        field_simp
      have hc1 : ContinuousOn (fun z => (z - σ)⁻¹ • φ z) (sphere c R) := fun z hz =>
        (((continuousAt_id.sub continuousAt_const).inv₀ (hzσ z hz)).smul
          (hφ.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).continuousAt).continuousWithinAt
      have hc2 : ContinuousOn (fun z => φ z * (deriv g z / g z)) (sphere c R) := fun z hz =>
        (((hφ.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).continuousAt).mul
          ((((hg.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds (hsub hz))).continuousAt).div
            (hg.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).continuousAt
            (hgne z hz))).continuousWithinAt
      have hI1 : (∮ z in C(c, R), ((m : ℂ) * ((z - σ)⁻¹ • φ z) + φ z * (deriv g z / g z)))
          = (∮ z in C(c, R), (m : ℂ) * ((z - σ)⁻¹ • φ z))
            + ∮ z in C(c, R), φ z * (deriv g z / g z) :=
        circleIntegral.integral_add
          ((continuousOn_const.mul hc1).circleIntegrable hR.le) (hc2.circleIntegrable hR.le)
      have hI2 : (∮ z in C(c, R), (m : ℂ) * ((z - σ)⁻¹ • φ z))
          = (m : ℂ) * ∮ z in C(c, R), (z - σ)⁻¹ • φ z :=
        circleIntegral.integral_const_mul _ _ _ _
      rw [circleIntegral.integral_congr hR.le hsph, hI1, hI2,
        (hφ.mono (closedBall_subset_ball hRR')).circleIntegral_sub_inv_smul hσ, hl3 φ hφ]
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        smul_eq_mul, nsmul_eq_mul]
      ring

end PartC

section PartD

/-- Newton: the product of `d` functions is holomorphic when all power sums are. -/
lemma prod_of_psums {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {Ω : Set X} (d : ℕ)
    (x : X → Fin d → ℂ) (h : ∀ k, DifferentiableOn ℂ (fun u => ∑ i, x u i ^ k) Ω) :
    DifferentiableOn ℂ (fun u => ∏ i, x u i) Ω := by
  have hp : ∀ k u, MvPolynomial.aeval (x u) (MvPolynomial.psum (Fin d) ℂ k) = ∑ i, x u i ^ k := by
    intro k u; simp [MvPolynomial.psum]
  have key : ∀ k, DifferentiableOn ℂ
      (fun u => MvPolynomial.aeval (x u) (MvPolynomial.esymm (Fin d) ℂ k)) Ω := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [MvPolynomial.esymm_zero]
      · have hN := MvPolynomial.mul_esymm_eq_sum (Fin d) ℂ k
        have hE : ∀ u, MvPolynomial.aeval (x u) (MvPolynomial.esymm (Fin d) ℂ k)
            = (k : ℂ)⁻¹ * ((-1) ^ (k + 1) *
              ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k, (-1) ^ a.1 *
                (MvPolynomial.aeval (x u) (MvPolynomial.esymm (Fin d) ℂ a.1) *
                  ∑ i, x u i ^ a.2)) := by
          intro u
          have h2 := congrArg (MvPolynomial.aeval (x u)) hN
          simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, hp] at h2
          have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
          rw [eq_inv_mul_iff_mul_eq₀ hk0, h2]
          simp only [mul_assoc]
        refine DifferentiableOn.congr ?_ (fun u _ => hE u)
        refine DifferentiableOn.const_mul (DifferentiableOn.const_mul
          (DifferentiableOn.fun_sum fun a ha => ?_) _) _
        have ha' : a.1 < k := (Finset.mem_filter.1 ha).2
        exact DifferentiableOn.const_mul ((ih a.1 ha').mul (h a.2)) _
  refine (key d).congr fun u _ => ?_
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
  have : Finset.powersetCard d (Finset.univ : Finset (Fin d)) = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin d))
    simpa using this
  rw [this, Finset.sum_singleton]

lemma sum_getD (φ : ℂ → ℂ) (c : ℂ) : ∀ l : List ℂ,
    ∑ i : Fin l.length, φ (l.getD i c) = (l.map φ).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [ih]

lemma nat_const {X : Type} [TopologicalSpace X] {Ω : Set X} (hΩ : IsPreconnected Ω)
    {N : X → ℂ} (hN : ContinuousOn N Ω) {k : X → ℕ} (hk : ∀ u ∈ Ω, N u = k u)
    {u v : X} (hu : u ∈ Ω) (hv : v ∈ Ω) : k u = k v := by
  have hre : ContinuousOn (fun u => (N u).re) Ω := Complex.continuous_re.comp_continuousOn hN
  have hr : ∀ w ∈ Ω, (N w).re = k w := fun w hw => by rw [hk w hw]; simp
  by_contra hne
  wlog hlt : k u < k v generalizing u v
  · exact this hv hu (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hmem : ((k u : ℝ) + 1 / 2) ∈ Icc ((N u).re) ((N v).re) := by
    rw [hr u hu, hr v hv]
    have : (k u : ℝ) + 1 ≤ k v := by exact_mod_cast hlt
    constructor <;> linarith
  obtain ⟨w, hw, hw2⟩ := hΩ.intermediate_value hu hv hre hmem
  simp only at hw2
  rw [hr w hw] at hw2
  have h3 : (2 * (k w : ℤ)) = 2 * (k u : ℤ) + 1 := by
    have : (2 * (k w : ℝ)) = 2 * (k u : ℝ) + 1 := by linarith
    exact_mod_cast this
  omega

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

/-- Roots of a holomorphic family in a disc: constant number, holomorphic symmetric functions. -/
lemma root_family {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {c : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R') {F : X × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Ω ×ˢ ball c R'))
    (hne : ∀ u ∈ Ω, ∀ z ∈ sphere c R, F (u, z) ≠ 0) :
    ∃ (d : ℕ) (ρ : X → Fin d → ℂ),
      (∀ u ∈ Ω, ∀ i, ρ u i ∈ ball c R ∧ F (u, ρ u i) = 0) ∧
      (∀ u ∈ Ω, ∀ z ∈ ball c R, F (u, z) = 0 → ∃ i, ρ u i = z) ∧
      (∀ u ∈ Ω, ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball c R') →
        (∮ z in C(c, R), φ z * (deriv (fun z => F (u, z)) z / F (u, z)))
          = (2 * Real.pi * I) * ∑ i, φ (ρ u i)) ∧
      ∀ Φ : X × ℂ → ℂ, DifferentiableOn ℂ Φ (Ω ×ˢ ball c R') →
        DifferentiableOn ℂ (fun u => ∏ i, Φ (u, ρ u i)) Ω := by
  have hB : IsOpen (Ω ×ˢ ball c R') := hΩ.prod isOpen_ball
  have hsl : ∀ u ∈ Ω, DifferentiableOn ℂ (fun z => F (u, z)) (ball c R') := fun u hu =>
    (slice_diff hB hF u).mono fun z hz => Set.mk_mem_prod hu hz
  have hL : ∀ u, ∃ l : List ℂ, u ∈ Ω → ((∀ σ ∈ l, σ ∈ ball c R ∧ F (u, σ) = 0) ∧
      (∀ z ∈ ball c R, F (u, z) = 0 → z ∈ l) ∧
      ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball c R') →
        (∮ z in C(c, R), φ z * (deriv (fun z => F (u, z)) z / F (u, z)))
          = (2 * Real.pi * I) * (l.map φ).sum) := by
    intro u
    by_cases hu : u ∈ Ω
    · obtain ⟨l, hl⟩ := roots_list hR hRR' _ (fun z => F (u, z)) (hsl u hu) (hne u hu) rfl
      exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun h => absurd h hu⟩
  choose L hLs using hL
  -- parametrized integrals
  set O : Set (X × ℂ) := (Ω ×ˢ ball c R') ∩ F ⁻¹' {0}ᶜ with hOdef
  have hO : IsOpen O := hF.continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton
  have hsubO : Ω ×ˢ sphere c R ⊆ O := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    exact ⟨Set.mk_mem_prod hu (closedBall_subset_ball hRR' (sphere_subset_closedBall hz)),
      hne u hu z hz⟩
  have hint : ∀ Φ : X × ℂ → ℂ, DifferentiableOn ℂ Φ (Ω ×ˢ ball c R') →
      DifferentiableOn ℂ (fun u => ∮ z in C(c, R),
        Φ (u, z) * (deriv (fun z => F (u, z)) z / F (u, z))) Ω := by
    intro Φ hΦ
    have hψ : DifferentiableOn ℂ (fun p : X × ℂ =>
        Φ p * (deriv (fun z => F (p.1, z)) p.2 / F p)) O := by
      intro p hp
      have hd1 : DifferentiableWithinAt ℂ
          (fun p : X × ℂ => deriv (fun z => F (p.1, z)) p.2) O p :=
        ((deriv_snd_diff hB hF) p hp.1).mono inter_subset_left
      have hd2 : DifferentiableWithinAt ℂ F O p := (hF p hp.1).mono inter_subset_left
      have hd3 : DifferentiableWithinAt ℂ Φ O p := (hΦ p hp.1).mono inter_subset_left
      have hd4 : DifferentiableWithinAt ℂ
          (fun p : X × ℂ => deriv (fun z => F (p.1, z)) p.2 / F p) O p := by
        simp only [div_eq_mul_inv]
        exact hd1.mul (hd2.inv hp.2)
      exact hd3.mul hd4
    exact param_circle hO hψ hR.le hsubO
  have hsum : ∀ u ∈ Ω, ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball c R') →
      (∮ z in C(c, R), φ z * (deriv (fun z => F (u, z)) z / F (u, z)))
        = (2 * Real.pi * I) * ∑ i : Fin (L u).length, φ ((L u).getD i c) := by
    intro u hu φ hφ
    rw [(hLs u hu).2.2 φ hφ, sum_getD]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := 
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hlen : ∀ u ∈ Ω, ∀ v ∈ Ω, (L u).length = (L v).length := by
    intro u hu v hv
    refine nat_const hΩc (k := fun u => (L u).length) (N := fun u => (2 * Real.pi * I)⁻¹ * ∮ z in C(c, R),
        (fun _ => (1:ℂ)) (u, z) * (deriv (fun z => F (u, z)) z / F (u, z)))
      ((hint _ (differentiableOn_const _)).continuousOn.const_mul _ |>.congr fun _ _ => rfl)
      (fun w hw => ?_) hu hv
    simp only
    rw [hsum w hw (fun _ => 1) (differentiableOn_const _)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rcases Ω.eq_empty_or_nonempty with he | ⟨u₀, hu₀⟩
  · refine ⟨0, fun _ _ => c, ?_, ?_, ?_, ?_⟩ <;> simp [he]
  refine ⟨(L u₀).length, fun u i => (L u).getD i c, ?_, ?_, ?_, ?_⟩
  · intro u hu i
    have hi : (i : ℕ) < (L u).length := by rw [hlen u hu u₀ hu₀]; exact i.2
    show (L u).getD (↑i) c ∈ ball c R ∧ F (u, (L u).getD (↑i) c) = 0
    rw [List.getD_eq_getElem _ _ hi]
    exact (hLs u hu).1 _ (List.getElem_mem hi)
  · intro u hu z hz h0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hLs u hu).2.1 z hz h0)
    refine ⟨⟨i, by rw [← hlen u hu u₀ hu₀]; exact hi⟩, ?_⟩
    exact List.getD_eq_getElem _ _ hi
  · intro u hu φ hφ
    rw [hsum u hu φ hφ]
    congr 1
    exact Fintype.sum_equiv (finCongr (hlen u hu u₀ hu₀)) _ _ (fun i => rfl)
  · intro Φ hΦ
    refine prod_of_psums _ (fun u i => Φ (u, (L u).getD i c)) (fun k => ?_)
    have h1 := (hint (fun p => Φ p ^ k) (hΦ.pow k)).const_mul (2 * Real.pi * I)⁻¹
    refine h1.congr fun u hu => ?_
    have hφ : DifferentiableOn ℂ (fun z => Φ (u, z) ^ k) (ball c R') :=
      ((slice_diff hB hΦ u).mono fun z hz => Set.mk_mem_prod hu hz).pow k
    rw [hsum u hu _ hφ, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    exact Fintype.sum_equiv (finCongr (hlen u hu u₀ hu₀).symm) _ _ (fun i => rfl)

end PartD

section PartE

/-- Finitely many points, each with a function of the span not vanishing there: one function
of the span vanishes at none of them. -/
lemma span_avoid {Y : Type} (G : Submodule ℂ (Y → ℂ)) (s : Finset Y) :
    (∀ q ∈ s, ∃ Φ ∈ G, Φ q ≠ 0) → ∃ Φ ∈ G, ∀ q ∈ s, Φ q ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, G.zero_mem, by simp⟩
  | insert b s hb ih =>
    intro h
    obtain ⟨Φ, hΦ, hΦs⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    obtain ⟨Ψ, hΨ, hΨb⟩ := h b (Finset.mem_insert_self b s)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
      ((insert b s).image fun q => -Φ q / Ψ q)
    refine ⟨Φ + a • Ψ, G.add_mem hΦ (G.smul_mem a hΨ), fun q hq h0 => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hΨq : Ψ q ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact hΨb hz
      · exact hΦs q hq' h0
    apply ha
    rw [Finset.mem_image]
    refine ⟨q, hq, ?_⟩
    field_simp
    linear_combination -h0

lemma order_dslope {f : ℂ → ℂ} {σ : ℂ} (hf : AnalyticAt ℂ f σ) (hd : AnalyticAt ℂ (dslope f σ) σ)
    {m : ℕ} (ho : analyticOrderAt f σ = (m + 1 : ℕ)) : analyticOrderAt (dslope f σ) σ = m := by
  have hfσ : f σ = 0 := by
    apply apply_eq_zero_of_analyticOrderAt_ne_zero; rw [ho]; simp
  have hmul : ∀ z, f z = (z - σ) * dslope f σ z := fun z => by
    have := sub_smul_dslope f σ z; rw [hfσ, sub_zero] at this; simpa using this.symm
  have h2 := analyticOrderAt_mul (f := (· - σ) ^ 1) (g := dslope f σ) (z₀ := σ)
    (by fun_prop) hd
  rw [analyticOrderAt_centeredMonomial] at h2
  have h3 : ((· - σ) ^ 1 * dslope f σ) = f := by funext z; simp [hmul z]
  rw [h3, ho] at h2
  by_cases htop : analyticOrderAt (dslope f σ) σ = ⊤
  · rw [htop] at h2; simp at h2
  · lift analyticOrderAt (dslope f σ) σ to ℕ using htop with k hk
    norm_cast at h2 ⊢
    omega

/-- Divide by the largest possible power of the last variable. -/
lemma div_order {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {Ω : Set P} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r) : ∀ (m : ℕ) (F : P × ℂ → ℂ),
    DifferentiableOn ℂ F (Ω ×ˢ ball 0 r) →
    (∃ y ∈ Ω, analyticOrderAt (fun t => F (y, t)) 0 = m) →
    ∃ F₁ : P × ℂ → ℂ, DifferentiableOn ℂ F₁ (Ω ×ˢ ball 0 r) ∧
      (∀ p ∈ Ω ×ˢ ball (0:ℂ) r, p.2 ≠ 0 → (F p = 0 ↔ F₁ p = 0)) ∧ ∃ y ∈ Ω, F₁ (y, 0) ≠ 0 := by
  have hB : IsOpen (Ω ×ˢ ball (0:ℂ) r) := hΩ.prod isOpen_ball
  intro m
  induction m with
  | zero =>
    rintro F hF ⟨y, hy, ho⟩
    refine ⟨F, hF, fun _ _ _ => Iff.rfl, y, hy, ?_⟩
    have ha : AnalyticAt ℂ (fun t => F (y, t)) 0 :=
      ((slice_diff hB hF y).mono (fun z hz => Set.mk_mem_prod hy hz)).analyticAt
        (ball_mem_nhds _ hr)
    rcases analyticOrderAt_eq_zero.1 (by simpa using ho) with h | h
    · exact absurd ha h
    · exact h
  | succ m ih =>
    rintro F hF ⟨y, hy, ho⟩
    by_cases hex : ∃ y' ∈ Ω, F (y', 0) ≠ 0
    · exact ⟨F, hF, fun _ _ _ => Iff.rfl, hex⟩
    · push Not at hex
      have hG := div_t hΩ hF hex
      have hsl : ∀ u ∈ Ω, DifferentiableOn ℂ (fun t => F (u, t)) (ball 0 r) := fun u hu =>
        (slice_diff hB hF u).mono (fun z hz => Set.mk_mem_prod hu hz)
      have hsl' : ∀ u ∈ Ω, DifferentiableOn ℂ (dslope (fun t => F (u, t)) 0) (ball 0 r) :=
        fun u hu => (differentiableOn_dslope (ball_mem_nhds _ hr)).2 (hsl u hu)
      obtain ⟨F₁, hF₁, heq, hy₁⟩ := ih _ hG ⟨y, hy, by
        exact order_dslope ((hsl y hy).analyticAt (ball_mem_nhds _ hr))
          ((hsl' y hy).analyticAt (ball_mem_nhds _ hr)) (by exact_mod_cast ho)⟩
      refine ⟨F₁, hF₁, fun p hp hp2 => ?_, hy₁⟩
      rw [← heq p hp hp2]
      have := sub_smul_dslope (fun t => F (p.1, t)) 0 p.2
      simp only [sub_zero, smul_eq_mul, hex p.1 hp.1] at this
      rw [show F p = F (p.1, p.2) from rfl, ← this]
      simp [hp2]

lemma one_root {c : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c R')) (h0 : f c = 0) (hd : deriv f c ≠ 0)
    (hne : ∀ z ∈ closedBall c R, z ≠ c → f z ≠ 0) :
    (∮ z in C(c, R), (fun _ => (1:ℂ)) z * (deriv f z / f z)) = 2 * Real.pi * I := by
  have hc' : c ∈ ball c R' := mem_ball_self (hR.trans hRR')
  have ho := (hf.analyticAt (isOpen_ball.mem_nhds hc')).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    h0 hd
  obtain ⟨g, hg, hgc, hfg⟩ := factor_pow isOpen_ball hc' 1 f hf (by simpa using ho)
  have hgne : ∀ z ∈ closedBall c R, g z ≠ 0 := by
    intro z hz hz0
    by_cases hzc : z = c
    · exact hgc (hzc ▸ hz0)
    · exact hne z hz hzc (by rw [hfg, hz0, mul_zero])
  have hsub : sphere c R ⊆ ball c R' := fun z hz =>
    closedBall_subset_ball hRR' (sphere_subset_closedBall hz)
  have hzc : ∀ z ∈ sphere c R, z - c ≠ 0 := by
    intro z hz h; rw [sub_eq_zero] at h; rw [h, mem_sphere, dist_self] at hz; linarith
  have hsph : ∀ z ∈ sphere c R, (fun _ => (1:ℂ)) z * (deriv f z / f z)
      = (z - c)⁻¹ + (fun _ => (1:ℂ)) z * (deriv g z / g z) := by
    intro z hz
    have hgd := (hg.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have hd : HasDerivAt f (1 * g z + (z - c) * deriv g z) z := by
      have h1 : HasDerivAt (fun z => (z - c)) 1 z := (hasDerivAt_id z).sub_const c
      exact (h1.mul hgd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        rw [hfg w]; simp)
    rw [hd.deriv, hfg z]
    have hgz := hgne z (sphere_subset_closedBall hz)
    have := hzc z hz
    field_simp
  have hzero : {z | z ∈ ball c R ∧ g z = 0}.ncard = 0 := by
    have : {z | z ∈ ball c R ∧ g z = 0} = ∅ := by
      ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hz => hgne z (ball_subset_closedBall hz)
    rw [this, Set.ncard_empty]
  obtain ⟨l, hl1, -, hl3⟩ := roots_list hR hRR' 0 g hg
    (fun z hz => hgne z (sphere_subset_closedBall hz)) hzero
  have hlnil : l = [] := by
    rcases l with _ | ⟨a, l⟩
    · rfl
    · exact absurd (hl1 a (by simp)).2 (hgne a (ball_subset_closedBall (hl1 a (by simp)).1))
  have hc1 : ContinuousOn (fun z => (z - c)⁻¹) (sphere c R) := fun z hz =>
    ((continuousAt_id.sub continuousAt_const).inv₀ (hzc z hz)).continuousWithinAt
  have hc2 : ContinuousOn (fun z => (fun _ => (1:ℂ)) z * (deriv g z / g z)) (sphere c R) :=
    fun z hz => (continuousAt_const.mul
      ((((hg.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hsub hz))).continuousAt).div
        (hg.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).continuousAt
        (hgne z (sphere_subset_closedBall hz)))).continuousWithinAt
  have hI1 : (∮ z in C(c, R), ((z - c)⁻¹ + (fun _ => (1:ℂ)) z * (deriv g z / g z)))
      = (∮ z in C(c, R), (z - c)⁻¹) + ∮ z in C(c, R), (fun _ => (1:ℂ)) z * (deriv g z / g z) :=
    circleIntegral.integral_add (hc1.circleIntegrable hR.le) (hc2.circleIntegrable hR.le)
  rw [circleIntegral.integral_congr hR.le hsph, hI1,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR),
    hl3 _ (differentiableOn_const _), hlnil]
  simp

lemma tube {P : Type} [NormedAddCommGroup P] {N : Set (P × ℂ)} (hN : IsOpen N) (u₀ : P) (c : ℂ)
    (R : ℝ) (h : ∀ z ∈ sphere c R, (u₀, z) ∈ N) :
    ∃ η > 0, ∀ u ∈ ball u₀ η, ∀ z ∈ sphere c R, (u, z) ∈ N := by
  obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := u₀))
    (isCompact_sphere c R) hN (by rintro ⟨u, z⟩ ⟨hu, hz⟩; obtain rfl : u = u₀ := hu; exact h z hz)
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 hU u₀ (hsU rfl)
  exact ⟨η, hη, fun u hu z hz => hUV (Set.mk_mem_prod (hb hu) (hsV hz))⟩

/-- An uncountable set in a second countable space contains one of its accumulation points. -/
lemma condensation {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] {S : Set Y}
    (hS : ¬ S.Countable) : ∃ q ∈ S, ∃ᶠ y in 𝓝[≠] q, y ∈ S := by
  by_contra hcon
  push Not at hcon
  apply hS
  have hf : ∀ x ∈ S, ({x} : Set Y) ∈ 𝓝[S] x := by
    intro x hx
    have h1 := hcon x hx
    rw [eventually_nhdsWithin_iff] at h1
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [h1] with y hy hyS
    by_contra hne
    exact hy hne hyS
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hf
  refine htc.mono fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  rw [mem_singleton_iff.1 hxy]; exact hy

lemma simple_zero_of_order {f : ℂ → ℂ} {σ : ℂ} (hf : AnalyticAt ℂ f σ) {m : ℕ}
    (ho : analyticOrderAt f σ = (m + 1 : ℕ)) :
    iteratedDeriv m f σ = 0 ∧ deriv (iteratedDeriv m f) σ ≠ 0 := by
  have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := m + 1) hf).1 ho.ge
  refine ⟨h1 m (by omega), fun h => ?_⟩
  have h2 : ((m + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt f σ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact h1 i h'
    · rw [iteratedDeriv_succ]; exact h
  rw [ho] at h2
  norm_cast at h2
  omega

end PartE

section PartF

/-- A disc in the projected set lifts, over a smaller disc, to a disc in the original set. -/
lemma lift_disc {Y X : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {B : Set Y} (hB : IsOpen B) (G : Submodule ℂ (Y → ℂ))
    (hG : ∀ Φ ∈ G, DifferentiableOn ℂ Φ B) {Ω : Set X} {ι : X × ℂ → Y}
    (hι : Differentiable ℂ ι) (hιB : ∀ u ∈ Ω, ∀ s ∈ ball (0:ℂ) 1, ι (u, s) ∈ B)
    {F₁ : Y → ℂ} (hF₁ : F₁ ∈ G) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hne : ∀ u ∈ Ω, ∀ z ∈ sphere (0:ℂ) δ, F₁ (ι (u, z)) ≠ 0)
    {d : ℕ} {ρ : X → Fin d → ℂ} (hρ : ∀ u ∈ Ω, ∀ i, ρ u i ∈ ball (0:ℂ) δ)
    {c₀ : ℂ} {r : ℝ} (hr : 0 < r) {γ : ℂ → X} (hγ : DifferentiableOn ℂ γ (ball c₀ r))
    (hγW : ∀ ξ ∈ ball c₀ r, γ ξ ∈ Ω ∧ ∀ Φ ∈ G, ∏ i, Φ (ι (γ ξ, ρ (γ ξ) i)) = 0) :
    ∃ l₀ ∈ ball c₀ r, ∃ r₂ > 0, ball l₀ r₂ ⊆ ball c₀ r ∧ ∃ b : ℂ → ℂ,
      DifferentiableOn ℂ b (ball l₀ r₂) ∧
      ∀ ξ ∈ ball l₀ r₂, b ξ ∈ ball (0:ℂ) 1 ∧ ∀ Φ ∈ G, Φ (ι (γ ξ, b ξ)) = 0 := by
  classical
  have hδsub : ball (0:ℂ) δ ⊆ ball 0 1 := ball_subset_ball hδ1.le
  -- step 1: a root at which the whole span vanishes
  have h1 : ∀ l, ∃ s, l ∈ ball c₀ r → (s ∈ ball (0:ℂ) δ ∧ ∀ Φ ∈ G, Φ (ι (γ l, s)) = 0) := by
    intro l
    by_cases hl : l ∈ ball c₀ r
    · by_contra hcon
      push Not at hcon
      obtain ⟨Φ, hΦ, hΦne⟩ := span_avoid G (Finset.univ.image fun i => ι (γ l, ρ (γ l) i)) (by
        intro q hq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
        exact (hcon (ρ (γ l) i)).2 (hρ _ (hγW l hl).1 i))
      exact (Finset.prod_ne_zero_iff.2 fun i _ => hΦne _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i))) ((hγW l hl).2 Φ hΦ)
    · exact ⟨0, fun h => absurd h hl⟩
  choose σ hσ using h1
  set D := ball c₀ r with hD
  set O₁ : Set (ℂ × ℂ) := D ×ˢ ball (0:ℂ) 1 with hO₁def
  have hO₁ : IsOpen O₁ := isOpen_ball.prod isOpen_ball
  set g : ℂ × ℂ → Y := fun p => ι (γ p.1, p.2) with hgdef
  have hg : DifferentiableOn ℂ g O₁ := by
    refine hι.comp_differentiableOn ?_
    exact (hγ.comp differentiableOn_fst (fun p hp => hp.1)).prodMk differentiableOn_snd
  have hgB : ∀ p ∈ O₁, g p ∈ B := fun p hp => hιB _ (hγW p.1 hp.1).1 _ hp.2
  set f : ℂ × ℂ → ℂ := fun p => F₁ (g p) with hfdef
  have hf : DifferentiableOn ℂ f O₁ := (hG F₁ hF₁).comp hg hgB
  have hfsl : ∀ l ∈ D, DifferentiableOn ℂ (fun s => f (l, s)) (ball 0 1) := fun l hl =>
    (slice_diff hO₁ hf l).mono fun z hz => Set.mk_mem_prod hl hz
  set ord : ℂ → ℕ∞ := fun l => analyticOrderAt (fun s => f (l, s)) (σ l) with horddef
  set S : ℕ∞ → Set (ℂ × ℂ) := fun o => {q | q.1 ∈ D ∧ q.2 = σ q.1 ∧ ord q.1 = o} with hSdef
  have hunc : ∃ o, ¬ (S o).Countable := by
    by_contra hcon
    push Not at hcon
    have hDc : D.Countable := by
      refine ((countable_iUnion hcon).image Prod.fst).mono fun l hl => ?_
      exact ⟨(l, σ l), mem_iUnion.2 ⟨ord l, hl, rfl, rfl⟩, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := (hDc.dense_compl ℂ).inter_open_nonempty D isOpen_ball
      ⟨c₀, mem_ball_self hr⟩
    exact hx2 hx1
  obtain ⟨o, ho⟩ := hunc
  obtain ⟨⟨l₀, σ₀⟩, ⟨hl₀, hσ₀, hord₀⟩, hfreq⟩ := condensation ho
  simp only at hl₀ hσ₀ hord₀
  have hσ₀b : σ₀ ∈ ball (0:ℂ) δ := hσ₀ ▸ (hσ l₀ hl₀).1
  have ha₀ : AnalyticAt ℂ (fun s => f (l₀, s)) σ₀ :=
    (hfsl l₀ hl₀).analyticAt (isOpen_ball.mem_nhds (hδsub hσ₀b))
  have hotop : o ≠ ⊤ := by
    intro h
    rw [← hord₀, horddef] at h
    simp only at h
    rw [← hσ₀, analyticOrderAt_eq_top] at h
    have h0 := ((hfsl l₀ hl₀).analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (hδsub hσ₀b) h
    have hmem : ((δ:ℝ):ℂ) ∈ sphere (0:ℂ) δ := 
      mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_real, Real.norm_of_nonneg hδ.le])
    have hmem2 : ((δ:ℝ):ℂ) ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]; exact hδ1)
    exact hne _ (hγW l₀ hl₀).1 _ hmem (h0 hmem2)
  have hozero : o ≠ 0 := by
    rw [← hord₀, horddef]
    simp only
    rw [← hσ₀, analyticOrderAt_ne_zero]
    exact ⟨ha₀, hσ₀ ▸ (hσ l₀ hl₀).2 F₁ hF₁⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hotop
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl; exact hozero (by simpa using hk.symm))
  set e : ℂ × ℂ → ℂ := fun p => iteratedDeriv m (fun z => f (p.1, z)) p.2 with hedef
  have he : DifferentiableOn ℂ e O₁ := iter_deriv_snd_diff hO₁ hf m
  have heS : ∀ q ∈ S o, e q = 0 := by
    rintro ⟨l, s⟩ ⟨hl, hs, hol⟩
    simp only at hl hs hol
    have ha : AnalyticAt ℂ (fun s => f (l, s)) (σ l) :=
      (hfsl l hl).analyticAt (isOpen_ball.mem_nhds (hδsub (hσ l hl).1))
    have := (simple_zero_of_order ha (by rw [← hk] at hol; exact hol)).1
    rw [hedef]; simp only; rw [hs]; exact this
  have he₀ := simple_zero_of_order ha₀ (by
    have := hord₀; rw [horddef] at this; simp only at this; rw [← hσ₀, ← hk] at this; exact this)
  have hesl : DifferentiableOn ℂ (fun s => e (l₀, s)) (ball 0 1) :=
    (slice_diff hO₁ he l₀).mono fun z hz => Set.mk_mem_prod hl₀ hz
  have hea : AnalyticAt ℂ (fun s => e (l₀, s)) σ₀ :=
    hesl.analyticAt (isOpen_ball.mem_nhds (hδsub hσ₀b))
  have hiso : ∀ᶠ z in 𝓝[≠] σ₀, e (l₀, z) ≠ 0 := by
    rcases hea.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply he₀.2
      have : (fun s => e (l₀, s)) =ᶠ[𝓝 σ₀] fun _ => 0 := h
      have h2 := this.deriv_eq
      rw [deriv_const] at h2
      exact h2
    · exact h
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
    (hiso.and (isOpen_ball.mem_nhds (hδsub hσ₀b)))
  have hR2 : 0 < ε / 2 := by positivity
  have hRR : ε / 2 < ε := by linarith
  have hεsub : ball σ₀ ε ⊆ ball (0:ℂ) 1 := fun z hz => (hεb z hz).2
  have hone := one_root hR2 hRR (hesl.mono hεsub) he₀.1 he₀.2 (fun z hz hzne =>
    (hεb z (closedBall_subset_ball hRR hz)).1 hzne)
  set N₂ : Set (ℂ × ℂ) := O₁ ∩ e ⁻¹' {0}ᶜ with hN₂def
  have hN₂ : IsOpen N₂ := he.continuousOn.isOpen_inter_preimage hO₁ isOpen_compl_singleton
  obtain ⟨r₂, hr₂, htube⟩ := tube hN₂ l₀ σ₀ (ε / 2) (fun z hz => by
    have hzb : z ∈ ball σ₀ ε := closedBall_subset_ball hRR (sphere_subset_closedBall hz)
    refine ⟨Set.mk_mem_prod hl₀ (hεsub hzb), (hεb z hzb).1 ?_⟩
    intro h
    rw [mem_singleton_iff.1 h, mem_sphere, dist_self] at hz
    linarith)
  have hsubD : ball l₀ r₂ ⊆ D := fun u hu => (htube u hu _ (sphere_pt hR2.le)).1.1
  have heΩ : DifferentiableOn ℂ e (ball l₀ r₂ ×ˢ ball σ₀ ε) :=
    he.mono fun p hp => Set.mk_mem_prod (hsubD hp.1) (hεsub hp.2)
  obtain ⟨d₂, ρ₂, hρ1, hρ2, hρ3, hρ4⟩ := root_family isOpen_ball
    (convex_ball l₀ r₂).isPreconnected hR2 hRR heΩ (fun u hu z hz => (htube u hu z hz).2)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hd₂ : d₂ = 1 := by
    have h3 := (hρ3 l₀ (mem_ball_self hr₂) (fun _ => 1) (differentiableOn_const _)).symm.trans hone
    have : (d₂ : ℂ) = 1 := by
      apply mul_left_cancel₀ hpi
      simpa using h3
    exact_mod_cast this
  subst hd₂
  set b : ℂ → ℂ := fun l => ρ₂ l 0 with hbdef
  have hb : DifferentiableOn ℂ b (ball l₀ r₂) :=
    (hρ4 (fun p => p.2) differentiableOn_snd).congr fun u _ => by simp [hbdef]
  have hbuniq : ∀ u ∈ ball l₀ r₂, ∀ z ∈ ball σ₀ (ε / 2), e (u, z) = 0 → b u = z := by
    intro u hu z hz h0
    obtain ⟨i, hi⟩ := hρ2 u hu z hz h0
    rw [← hi, hbdef]; simp only; congr 1; exact (Subsingleton.elim _ _)
  have hb1 : ∀ ξ ∈ ball l₀ r₂, b ξ ∈ ball (0:ℂ) 1 := fun ξ hξ =>
    hεsub (ball_subset_ball hRR.le (hρ1 ξ hξ 0).1)
  have hgb : DifferentiableOn ℂ (fun l => g (l, b l)) (ball l₀ r₂) :=
    hg.comp (differentiableOn_id.prodMk hb) fun l hl => Set.mk_mem_prod (hsubD hl) (hb1 l hl)
  refine ⟨l₀, hl₀, r₂, hr₂, hsubD, b, hb, fun ξ hξ => ⟨hb1 ξ hξ, fun Φ hΦ => ?_⟩⟩
  have hχ : DifferentiableOn ℂ (fun l => Φ (g (l, b l))) (ball l₀ r₂) :=
    (hG Φ hΦ).comp hgb fun l hl => hgB _ (Set.mk_mem_prod (hsubD hl) (hb1 l hl))
  have hfr : ∃ᶠ l in 𝓝[≠] l₀, (fun l => Φ (g (l, b l))) l = 0 := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    have hT : (V ∩ ball l₀ r₂) ×ˢ ball σ₀ (ε / 2) ∈ 𝓝 ((l₀, σ₀) : ℂ × ℂ) :=
      prod_mem_nhds (inter_mem hV (ball_mem_nhds _ hr₂)) (ball_mem_nhds _ hR2)
    obtain ⟨⟨l, s⟩, ⟨hqS, hqT⟩, hqne⟩ := ((hfreq.and_eventually
      (mem_nhdsWithin_of_mem_nhds hT)).and_eventually self_mem_nhdsWithin).exists
    have hlne : l ≠ l₀ := by
      rintro rfl
      apply hqne
      have : s = σ l := hqS.2.1
      rw [mem_singleton_iff, this, hσ₀]
    refine ⟨l, hVU ⟨hqT.1.1, hlne⟩, ?_⟩
    have hbl : b l = s := hbuniq l hqT.1.2 s hqT.2 (heS _ hqS)
    have hs : s = σ l := hqS.2.1
    simp only
    rw [hbl, hs]
    exact (hσ l hqS.1).2 Φ hΦ
  exact (hχ.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball l₀ r₂).isPreconnected (mem_ball_self hr₂) hfr hξ

end PartF

section PartG

/-- Elimination: a common zero set on which the last coordinate is constant along every
holomorphic disc lies, near the origin, in the hyperplane where the last coordinate is zero. -/
theorem elim : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
    ∀ (U : Set (E × ℂ)) (𝓕 : Set (E × ℂ → ℂ)), IsOpen U → ((0:E), (0:ℂ)) ∈ U →
    (∀ F ∈ 𝓕, DifferentiableOn ℂ F U) →
    (∀ (c : ℂ) (r : ℝ) (γ : ℂ → E × ℂ), 0 < r → DifferentiableOn ℂ γ (ball c r) →
      (∀ ξ ∈ ball c r, γ ξ ∈ U ∧ ∀ F ∈ 𝓕, F (γ ξ) = 0) →
      ∀ ξ ∈ ball c r, (γ ξ).2 = (γ c).2) →
    ∃ ε > 0, ∀ w ∈ U, (∀ F ∈ 𝓕, F w = 0) → ‖w‖ < ε → w.2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hn U 𝓕 hU h0 hdiff hc
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hU _ h0
  have hBU : ball (0:E) r₀ ×ˢ ball (0:ℂ) r₀ ⊆ U := by rw [ball_prod_same]; exact hball
  set B : Set (E × ℂ) := ball (0:E) r₀ ×ˢ ball (0:ℂ) r₀ with hBdef
  have hB : IsOpen B := isOpen_ball.prod isOpen_ball
  have h0B : ((0:E), (0:ℂ)) ∈ B := Set.mk_mem_prod (mem_ball_self hr₀) (mem_ball_self hr₀)
  by_cases hA : ∀ F ∈ 𝓕, ∀ w ∈ B, F w = 0
  · exfalso
    have hmem : (((r₀ / 2 : ℝ)) : ℂ) ∈ ball (0:ℂ) r₀ := mem_ball_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    have h2 := hc 0 r₀ (fun ξ => ((0:E), ξ)) hr₀
      ((differentiable_const _).prodMk differentiable_id).differentiableOn
      (fun ξ hξ => ⟨hBU (Set.mk_mem_prod (mem_ball_self hr₀) hξ), fun F hF =>
        hA F hF _ (Set.mk_mem_prod (mem_ball_self hr₀) hξ)⟩) _ hmem
    have h2' : (((r₀ / 2 : ℝ)) : ℂ) = 0 := h2
    have h3 : r₀ / 2 = 0 := by exact_mod_cast h2'
    linarith
  push Not at hA
  obtain ⟨F₀, hF₀, ⟨y₀, t₀⟩, hw₀, hne₀⟩ := hA
  have hF₀B : DifferentiableOn ℂ F₀ B := (hdiff F₀ hF₀).mono hBU
  have sl : DifferentiableOn ℂ (fun t => F₀ (y₀, t)) (ball 0 r₀) :=
    (slice_diff hB hF₀B y₀).mono (fun z hz => Set.mk_mem_prod hw₀.1 hz)
  have hot : analyticOrderAt (fun t => F₀ (y₀, t)) 0 ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    exact hne₀ ((sl.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 r₀).isPreconnected (mem_ball_self hr₀) h hw₀.2)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hot
  obtain ⟨F₁, hF₁, heq, y₁, hy₁, hy₁ne⟩ :=
    div_order isOpen_ball hr₀ m F₀ hF₀B ⟨y₀, hw₀.1, hm.symm⟩
  suffices hs : ∃ ε > 0, ∀ w ∈ B, (∀ F ∈ 𝓕, F w = 0) → F₁ w = 0 → ‖w‖ < ε → w.2 = 0 by
    obtain ⟨ε, hε, h⟩ := hs
    refine ⟨min ε r₀, lt_min hε hr₀, fun w hwU hw hlt => ?_⟩
    by_contra hw2
    have hwB : w ∈ B := by
      have : w ∈ ball ((0:E), (0:ℂ)) r₀ := by
        rw [mem_ball, dist_eq_norm, show ((0:E), (0:ℂ)) = 0 from rfl, sub_zero]
        exact hlt.trans_le (min_le_right _ _)
      rw [← ball_prod_same] at this
      exact this
    exact hw2 (h w hwB hw ((heq w hwB hw2).1 (hw F₀ hF₀)) (hlt.trans_le (min_le_left _ _)))
  by_cases h00 : F₁ ((0:E), (0:ℂ)) ≠ 0
  · have hcont : ContinuousAt F₁ ((0:E), (0:ℂ)) :=
      (hF₁.differentiableAt (hB.mem_nhds h0B)).continuousAt
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne h00)
    exact ⟨ε, hε, fun w _ _ hF1 hlt => absurd hF1 (h (by
      rw [dist_eq_norm, show ((0:E), (0:ℂ)) = 0 from rfl, sub_zero]; exact hlt))⟩
  push Not at h00
  have hv : y₁ ≠ 0 := by rintro rfl; exact hy₁ne h00
  set v : E := y₁ with hvdef
  have hvn : ‖v‖ < r₀ := mem_ball_zero_iff.1 hy₁
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hR₁ : 1 < r₀ / ‖v‖ := (one_lt_div hvpos).2 hvn
  have hh : DifferentiableOn ℂ (fun s : ℂ => F₁ (s • v, (0:ℂ))) (ball 0 (r₀ / ‖v‖)) := by
    refine hF₁.comp (((differentiable_id.smul_const v).prodMk
      (differentiable_const (0:ℂ))).differentiableOn) fun s hs => ?_
    refine Set.mk_mem_prod (mem_ball_zero_iff.2 ?_) (mem_ball_self hr₀)
    simp only [norm_smul]
    exact (lt_div_iff₀ hvpos).1 (mem_ball_zero_iff.1 hs)
  have hiso : ∀ᶠ s in 𝓝[≠] (0:ℂ), F₁ (s • v, (0:ℂ)) ≠ 0 := by
    rcases (hh.analyticAt (ball_mem_nhds 0 (by linarith))).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · exfalso
      have h1 := (hh.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 _).isPreconnected (mem_ball_self (by linarith)) h
        (mem_ball_zero_iff.2 (by simpa using hR₁) : (1:ℂ) ∈ ball (0:ℂ) (r₀ / ‖v‖))
      simp only [one_smul, Pi.zero_apply] at h1
      exact hy₁ne h1
    · exact h
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ := Metric.eventually_nhds_iff.1 hiso
  set δ : ℝ := min δ₀ 1 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have := min_le_right δ₀ 1; rw [hδdef]; linarith
  have hδδ₀ : δ < δ₀ := by
    have := min_le_left δ₀ 1; have := lt_min hδ₀ one_pos; rw [hδdef]; linarith
  have hδne : ∀ s ∈ sphere (0:ℂ) δ, F₁ (s • v, (0:ℂ)) ≠ 0 := by
    intro s hs
    refine hδ₀b (by rw [mem_sphere.1 hs]; exact hδδ₀) ?_
    rintro rfl
    rw [mem_sphere, dist_self] at hs
    linarith
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.2 hv)
  set ℓ : E →L[ℂ] ℂ := ((‖v‖ : ℂ)⁻¹) • g with hℓdef
  have hℓv : ℓ v = 1 := by
    rw [hℓdef, ContinuousLinearMap.smul_apply, hg, smul_eq_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast hvpos.ne')
  set E' : Submodule ℂ E := LinearMap.ker (ℓ : E →ₗ[ℂ] ℂ) with hE'def
  have hlt : Module.finrank ℂ E' < n := by
    have h1 : Module.finrank ℂ (LinearMap.range (ℓ : E →ₗ[ℂ] ℂ)) + Module.finrank ℂ E'
        = Module.finrank ℂ E := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℂ] ℂ)
    have h2 : LinearMap.range (ℓ : E →ₗ[ℂ] ℂ) = ⊤ :=
      LinearMap.range_eq_top.2 fun z => ⟨z • v, by simp [hℓv]⟩
    rw [h2, finrank_top, Module.finrank_self, hn] at h1
    omega
  set ι : (E' × ℂ) × ℂ → E × ℂ := fun p => (E'.subtypeL p.1.1 + p.2 • v, p.1.2) with hιdef
  have hι : Differentiable ℂ ι := by
    rw [hιdef]; fun_prop
  set N : Set ((E' × ℂ) × ℂ) := ι ⁻¹' (B ∩ F₁ ⁻¹' {0}ᶜ) with hNdef
  have hN : IsOpen N :=
    (hF₁.continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton).preimage hι.continuous
  obtain ⟨η₁, hη₁, htube⟩ := tube hN (0 : E' × ℂ) 0 δ (fun z hz => by
    have hι0 : ι ((0 : E' × ℂ), z) = (z • v, (0:ℂ)) := by simp [hιdef]
    show ι ((0 : E' × ℂ), z) ∈ B ∩ F₁ ⁻¹' {0}ᶜ
    rw [hι0]
    refine ⟨Set.mk_mem_prod (mem_ball_zero_iff.2 ?_) (mem_ball_self hr₀), hδne z hz⟩
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hz]
    nlinarith)
  set η : ℝ := min η₁ (r₀ - ‖v‖) with hηdef
  have hη : 0 < η := lt_min hη₁ (by linarith)
  have hηr : η ≤ r₀ - ‖v‖ := min_le_right _ _
  set Ω : Set (E' × ℂ) := ball 0 η with hΩdef
  have hιB : ∀ u ∈ Ω, ∀ s ∈ ball (0:ℂ) 1, ι (u, s) ∈ B := by
    intro u hu s hs
    have hu' : ‖u‖ < η := mem_ball_zero_iff.1 hu
    have hs' : ‖s‖ < 1 := mem_ball_zero_iff.1 hs
    refine Set.mk_mem_prod (mem_ball_zero_iff.2 ?_) (mem_ball_zero_iff.2 ?_)
    · have h1 : ‖(u.1 : E)‖ ≤ ‖u‖ := norm_fst_le u
      have h2 : ‖s • v‖ ≤ ‖v‖ := by
        rw [norm_smul]; nlinarith [norm_nonneg v]
      calc ‖(ι (u, s)).1‖ ≤ ‖(u.1 : E)‖ + ‖s • v‖ := norm_add_le _ _
        _ < r₀ := by linarith
    · have h1 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
      show ‖u.2‖ < r₀
      linarith
  have hFt : DifferentiableOn ℂ (fun p => F₁ (ι p)) (Ω ×ˢ ball (0:ℂ) 1) :=
    hF₁.comp hι.differentiableOn fun p hp => hιB p.1 hp.1 p.2 hp.2
  have hFtne : ∀ u ∈ Ω, ∀ z ∈ sphere (0:ℂ) δ, F₁ (ι (u, z)) ≠ 0 := fun u hu z hz =>
    (htube u (ball_subset_ball (min_le_left _ _) hu) z hz).2
  obtain ⟨d, ρ, hρ1, hρ2, -, hρ4⟩ := root_family isOpen_ball (convex_ball _ _).isPreconnected
    hδ hδ1 hFt hFtne
  set G : Submodule ℂ (E × ℂ → ℂ) := Submodule.span ℂ (𝓕 ∪ {F₁}) with hGdef
  have hF₁G : F₁ ∈ G := Submodule.subset_span (Or.inr rfl)
  have hGd : ∀ Φ ∈ G, DifferentiableOn ℂ Φ B := by
    intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (hdiff x hx).mono hBU
      · rw [mem_singleton_iff.1 hx]; exact hF₁
    | zero => exact differentiableOn_const (0:ℂ)
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => exact hx.const_smul a
  have hGz : ∀ w ∈ B, (∀ F ∈ 𝓕, F w = 0) → F₁ w = 0 → ∀ Φ ∈ G, Φ w = 0 := by
    intro w _ hw hw1 Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hw x hx
      · rw [mem_singleton_iff.1 hx]; exact hw1
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  set 𝓕' : Set (E' × ℂ → ℂ) := {f | ∃ Φ ∈ G, f = fun u => ∏ i, Φ (ι (u, ρ u i))} with h𝓕'def
  obtain ⟨ε', hε', hIH⟩ := ih _ hlt E' rfl Ω 𝓕' isOpen_ball (mem_ball_self hη)
    (by
      rintro f ⟨Φ, hΦ, rfl⟩
      exact hρ4 (fun p => Φ (ι p)) ((hGd Φ hΦ).comp hι.differentiableOn
        fun p hp => hιB p.1 hp.1 p.2 hp.2))
    (by
      intro c₀ r γ' hr hγ' hγ'W ξ hξ
      obtain ⟨l₀, hl₀, r₂, hr₂, hsub, b, hb, hbΦ⟩ := lift_disc hB G hGd hι hιB hF₁G hδ hδ1 hFtne
        (fun u hu i => (hρ1 u hu i).1) hr hγ'
        (fun ξ hξ => ⟨(hγ'W ξ hξ).1, fun Φ hΦ => (hγ'W ξ hξ).2 _ ⟨Φ, hΦ, rfl⟩⟩)
      have key := hc l₀ r₂ (fun ξ => ι (γ' ξ, b ξ)) hr₂
        (hι.comp_differentiableOn ((hγ'.mono hsub).prodMk hb))
        (fun ξ hξ => ⟨hBU (hιB _ (hγ'W ξ (hsub hξ)).1 _ (hbΦ ξ hξ).1), fun F hF =>
          (hbΦ ξ hξ).2 F (Submodule.subset_span (Or.inl hF))⟩)
      have hτ : DifferentiableOn ℂ (fun ξ => (γ' ξ).2 - (γ' l₀).2) (ball c₀ r) :=
        hγ'.snd.sub_const _
      have hz := (hτ.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball c₀ r).isPreconnected hl₀ (by
          filter_upwards [ball_mem_nhds l₀ hr₂] with ξ hξ
          have := key ξ hξ
          simp only [hιdef] at this
          simp [this])
      have h1 := hz hξ
      have h2 := hz (mem_ball_self hr)
      simp only [Pi.zero_apply] at h1 h2
      rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2])
  set L : ℝ := ‖ℓ‖ with hLdef
  have hL : 0 ≤ L := norm_nonneg _
  have hden : 0 < 1 + L * ‖v‖ := by positivity
  have hme : 0 < min η ε' := lt_min hη hε'
  refine ⟨min (min η ε' / (1 + L * ‖v‖)) (δ / (L + 1)), lt_min (by positivity) (by positivity), ?_⟩
  rintro ⟨x, t⟩ hwB hw hF1 hlt
  by_contra ht
  have hx : ‖x‖ ≤ ‖(x, t)‖ := norm_fst_le (x, t)
  have ht' : ‖t‖ ≤ ‖(x, t)‖ := norm_snd_le (x, t)
  have hlt1 : ‖(x, t)‖ < min η ε' / (1 + L * ‖v‖) := hlt.trans_le (min_le_left _ _)
  have hlt2 : ‖(x, t)‖ < δ / (L + 1) := hlt.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hden] at hlt1
  rw [lt_div_iff₀ (by positivity)] at hlt2
  set s : ℂ := ℓ x with hsdef
  have hsle : ‖s‖ ≤ L * ‖x‖ := ℓ.le_opNorm x
  have hsδ : ‖s‖ < δ := by nlinarith [norm_nonneg x, norm_nonneg (x, t)]
  have hy'mem : x - s • v ∈ E' := by
    rw [hE'def, LinearMap.mem_ker]
    simp [hℓv, hsdef]
  set u : E' × ℂ := (⟨x - s • v, hy'mem⟩, t) with hudef
  have hy'n : ‖x - s • v‖ < min η ε' := by
    have h1 : ‖x - s • v‖ ≤ ‖x‖ + ‖s‖ * ‖v‖ := by
      rw [← norm_smul]; exact norm_sub_le _ _
    nlinarith [norm_nonneg x, norm_nonneg (x, t), norm_nonneg v, norm_nonneg s,
      mul_nonneg hL (norm_nonneg v)]
  have htn : ‖t‖ < min η ε' := by
    nlinarith [norm_nonneg (x, t), mul_nonneg hL (norm_nonneg v)]
  have hun : ‖u‖ < min η ε' := by
    rw [hudef, Prod.norm_mk]
    exact max_lt hy'n htn
  have huΩ : u ∈ Ω := mem_ball_zero_iff.2 (hun.trans_le (min_le_left _ _))
  have hιu : ι (u, s) = (x, t) := by
    simp [hιdef, hudef]
  have hroot : F₁ (ι (u, s)) = 0 := by rw [hιu]; exact hF1
  obtain ⟨i, hi⟩ := hρ2 u huΩ s (mem_ball_zero_iff.2 hsδ) hroot
  have := hIH u huΩ (by
    rintro f ⟨Φ, hΦ, rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [hi, hιu]; exact hGz _ hwB hw hF1 Φ hΦ)) (hun.trans_le (min_le_right _ _))
  exact ht this

end PartG

section PartH

/-- The complex statement: near `0`, critical points of a holomorphic function lie on its
zero level. -/
theorem crit_complex (n : ℕ) (G : (Fin n → ℂ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (ball 0 R)) (h0 : G 0 = 0) :
    ∃ ε > 0, ∀ x, ‖x‖ < ε → fderiv ℂ G x = 0 → G x = 0 := by
  set U : Set ((Fin n → ℂ) × ℂ) := ball (0 : Fin n → ℂ) R ×ˢ univ with hUdef
  set 𝓕 : Set ((Fin n → ℂ) × ℂ → ℂ) :=
    {F | F = (fun w => G w.1 - w.2) ∨ ∃ v, F = fun w => fderiv ℂ G w.1 v} with h𝓕def
  have hGd : DifferentiableOn ℂ G (ball 0 R) := hG.differentiableOn
  have hGd' : DifferentiableOn ℂ (fderiv ℂ G) (ball 0 R) := hG.fderiv.differentiableOn
  obtain ⟨ε, hε, h⟩ := elim _ (Fin n → ℂ) rfl U 𝓕 (isOpen_ball.prod isOpen_univ)
    (Set.mk_mem_prod (mem_ball_self hR) trivial)
    (by
      rintro F (rfl | ⟨v, rfl⟩)
      · exact (hGd.comp differentiableOn_fst (fun w hw => hw.1)).sub differentiableOn_snd
      · exact (hGd'.comp differentiableOn_fst (fun w hw => hw.1)).clm_apply
          (differentiableOn_const v))
    (by
      intro c r γ hr hγ hγW ξ hξ
      have ht : DifferentiableOn ℂ (fun ξ => (γ ξ).2) (ball c r) := hγ.snd
      have hx : DifferentiableOn ℂ (fun ξ => (γ ξ).1) (ball c r) := hγ.fst
      have htG : ∀ ξ ∈ ball c r, (γ ξ).2 = G (γ ξ).1 := fun ξ hξ =>
        (sub_eq_zero.1 ((hγW ξ hξ).2 _ (Or.inl rfl))).symm
      have hfd : ∀ ξ ∈ ball c r, fderiv ℂ G (γ ξ).1 = 0 := fun ξ hξ => by
        ext v
        exact (hγW ξ hξ).2 _ (Or.inr ⟨v, rfl⟩)
      refine IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball c r).isPreconnected ht
        (fun ξ hξ => ?_) hξ (mem_ball_self hr)
      have h1 : HasDerivAt (fun ξ => G (γ ξ).1) (fderiv ℂ G (γ ξ).1 (deriv (fun ξ => (γ ξ).1) ξ)) ξ :=
        ((hGd.differentiableAt (isOpen_ball.mem_nhds (hγW ξ hξ).1.1)).hasFDerivAt).comp_hasDerivAt ξ
          (hx.differentiableAt (isOpen_ball.mem_nhds hξ)).hasDerivAt
      rw [hfd ξ hξ] at h1
      have h2 : (fun ξ => (γ ξ).2) =ᶠ[𝓝 ξ] fun ξ => G (γ ξ).1 := by
        filter_upwards [isOpen_ball.mem_nhds hξ] with z hz using htG z hz
      simpa using (h1.congr_of_eventuallyEq h2).deriv)
  have hcont : ContinuousAt G 0 := (hGd.differentiableAt (ball_mem_nhds 0 hR)).continuousAt
  have hev : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), ‖G x‖ < ε := by
    have := hcont.norm
    rw [ContinuousAt, h0, norm_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨ε₁, hε₁, hε₁b⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (min ε ε₁) R, lt_min (lt_min hε hε₁) hR, fun x hx hfd => ?_⟩
  have hx1 : ‖x‖ < ε := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ < ε₁ := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : ‖x‖ < R := hx.trans_le (min_le_right _ _)
  have := h (x, G x) (Set.mk_mem_prod (mem_ball_zero_iff.2 hx3) trivial)
    (by
      rintro F (rfl | ⟨v, rfl⟩)
      · simp
      · simp [hfd])
    (by
      rw [Prod.norm_mk]
      exact max_lt hx1 (hε₁b (by rw [dist_zero_right]; exact hx2)))
  exact this

end PartH

section PartI

lemma mem_eball_of_norm_lt {V : Type} [SeminormedAddCommGroup V] {z : V} {r : ℝ≥0} {ρ : ℝ≥0∞}
    (h : ‖z‖ < r) (hr : (r : ℝ≥0∞) ≤ ρ) : z ∈ Metric.eball (0 : V) ρ := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  refine lt_of_lt_of_le ?_ hr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg z) h)).2 h

/-- A real power series in `n` variables extends to a holomorphic function near `0`. -/
lemma complexify (n : ℕ) (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
    (hp : 0 < p.radius) :
    ∃ (G : (Fin n → ℂ) → ℂ) (R : ℝ), 0 < R ∧ AnalyticOnNhd ℂ G (ball 0 R) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        G (fun i => ((x i : ℝ) : ℂ)) = ((∑' k, p k fun _ => x : ℝ) : ℂ) := by
  classical
  set c : ∀ k, (Fin k → Fin n) → ℝ := fun k j => p k fun i => EuclideanSpace.single (j i) (1:ℝ)
    with hcdef
  set q : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ := fun k =>
    ∑ j : Fin k → Fin n, ((c k j : ℝ) : ℂ) •
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
        (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (j i)) with hqdef
  have hval : ∀ k (m : Fin k → Fin n → ℂ),
      q k m = ∑ j : Fin k → Fin n, ((c k j : ℝ) : ℂ) * ∏ i, m i (j i) := by
    intro k m
    simp [hqdef]
  have hc : ∀ k j, |c k j| ≤ ‖p k‖ := by
    intro k j
    have := (p k).le_opNorm fun i => EuclideanSpace.single (j i) (1:ℝ)
    simpa [hcdef] using this
  have hnorm : ∀ k, ‖q k‖ ≤ (n : ℝ) ^ k * ‖p k‖ := by
    intro k
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    rw [hval]
    calc ‖∑ j : Fin k → Fin n, ((c k j : ℝ) : ℂ) * ∏ i, m i (j i)‖
        ≤ ∑ j : Fin k → Fin n, ‖((c k j : ℝ) : ℂ) * ∏ i, m i (j i)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin k → Fin n, ‖p k‖ * ∏ i, ‖m i‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
          exact mul_le_mul (hc k j) (Finset.prod_le_prod (fun i _ => norm_nonneg _)
            fun i _ => norm_le_pi_norm (m i) (j i)) (by positivity) (norm_nonneg _)
      _ = (n : ℝ) ^ k * ‖p k‖ * ∏ i, ‖m i‖ := by
          simp [Finset.sum_const, mul_assoc]
  obtain ⟨r₁, hr₁pos, hr₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  obtain ⟨C, hC, hCb⟩ := p.norm_mul_pow_le_of_lt_radius hr₁
  have hr₁pos' : 0 < r₁ := by exact_mod_cast hr₁pos
  set r₂ : ℝ≥0 := r₁ / (n + 1) with hr₂def
  have hr₂pos : 0 < r₂ := by positivity
  have hqr : (r₂ : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound C fun k => ?_
    have h1 : (n : ℝ) * (r₂ : ℝ) ≤ r₁ := by
      rw [hr₂def]; push_cast
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith [r₁.coe_nonneg]
    calc ‖q k‖ * (r₂ : ℝ) ^ k ≤ (n : ℝ) ^ k * ‖p k‖ * (r₂ : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hnorm k) (by positivity)
      _ = ‖p k‖ * ((n : ℝ) * r₂) ^ k := by rw [mul_pow]; ring
      _ ≤ ‖p k‖ * (r₁ : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) (norm_nonneg _)
      _ ≤ C := hCb k
  have hqpos : 0 < q.radius := lt_of_lt_of_le (by exact_mod_cast hr₂pos) hqr
  refine ⟨q.sum, r₂, by exact_mod_cast hr₂pos, fun z hz =>
    (q.hasFPowerSeriesOnBall hqpos).analyticOnNhd z
      (mem_eball_of_norm_lt (mem_ball_zero_iff.1 hz) hqr), fun x => ?_⟩
  rw [Complex.ofReal_tsum, FormalMultilinearSeries.sum]
  congr 1
  funext k
  rw [hval]
  have hx : x = ∑ j, x j • EuclideanSpace.single j (1:ℝ) := by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
    simpa using this.symm
  have h1 : (p k fun _ => x) = p k (fun _ : Fin k => ∑ j, x j • EuclideanSpace.single j (1:ℝ)) := by
    congr 1; funext _; exact hx
  rw [h1, ContinuousMultilinearMap.map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [hcdef, mul_comm]

/-- A real critical point is a critical point of the holomorphic extension. -/
lemma crit_transfer (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (G : (Fin n → ℂ) → ℂ) {r₁ : ℝ}
    (hgG : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < r₁ → G (fun i => ((y i : ℝ) : ℂ)) = (g y : ℂ))
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < r₁) (hg : DifferentiableAt ℝ g x)
    (hG : DifferentiableAt ℂ G (fun i => ((x i : ℝ) : ℂ))) (hgrad : gradient g x = 0) :
    fderiv ℂ G (fun i => ((x i : ℝ) : ℂ)) = 0 := by
  classical
  set A := fderiv ℂ G (fun i => ((x i : ℝ) : ℂ)) with hAdef
  have hA : HasFDerivAt G A (fun i => ((x i : ℝ) : ℂ)) := hG.hasFDerivAt
  have hgx : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
    have := hg.hasGradientAt
    rw [hgrad, hasGradientAt_iff_hasFDerivAt, map_zero] at this
    exact this
  have hsingle : ∀ j, A (Pi.single j 1) = 0 := by
    intro j
    set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1:ℝ) with hedef
    set cv : ℝ → (Fin n → ℂ) := fun s => (fun i => ((x i : ℝ) : ℂ)) + (s : ℂ) • Pi.single j (1:ℂ)
      with hcvdef
    have hcv : ∀ s : ℝ, cv s = fun i => (((x + s • e) i : ℝ) : ℂ) := by
      intro s
      funext i
      by_cases h : i = j <;> simp [hcvdef, hedef, h]
    have hcd : HasDerivAt cv (Pi.single j 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).ofReal_comp
      have h2 := h1.smul_const (Pi.single j (1:ℂ) : Fin n → ℂ)
      have h3 : HasDerivAt cv ((1:ℂ) • Pi.single j (1:ℂ)) 0 :=
        h2.const_add (fun i => ((x i : ℝ) : ℂ))
      rwa [one_smul] at h3
    have hcv0 : cv 0 = fun i => ((x i : ℝ) : ℂ) := by simp [hcvdef]
    have hGc : HasDerivAt (G ∘ cv) (A (Pi.single j 1)) 0 :=
      ((hcv0 ▸ hA : HasFDerivAt G A (cv 0)).restrictScalars ℝ).comp_hasDerivAt 0 hcd
    have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
    have hgl : HasDerivAt (g ∘ fun s : ℝ => x + s • e) ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by simpa using hgx) hl
    have hof : HasDerivAt (fun s : ℝ => ((g (x + s • e) : ℝ) : ℂ)) ((0:ℝ) : ℂ) 0 := by
      simpa using hgl.ofReal_comp
    have hcont : ContinuousAt (fun s : ℝ => ‖x + s • e‖) 0 := by fun_prop
    have hev : ∀ᶠ s : ℝ in 𝓝 0, ‖x + s • e‖ < r₁ :=
      hcont.eventually (gt_mem_nhds (by simpa using hx))
    have hev2 : (G ∘ cv) =ᶠ[𝓝 0] fun s : ℝ => ((g (x + s • e) : ℝ) : ℂ) := by
      filter_upwards [hev] with s hs
      rw [Function.comp_apply, hcv s]
      exact hgG _ hs
    have := hGc.unique (hof.congr_of_eventuallyEq hev2)
    simpa using this
  have hlin : (A : (Fin n → ℂ) →ₗ[ℂ] ℂ) = 0 := by
    refine LinearMap.pi_ext fun i a => ?_
    have : (Pi.single i a : Fin n → ℂ) = a • Pi.single i (1:ℂ) := by
      ext k; by_cases h : k = i <;> simp [h]
    rw [this]
    simp [hsingle i]
  ext z
  have := congrArg (fun L : (Fin n → ℂ) →ₗ[ℂ] ℂ => L z) hlin
  simpa using this

theorem real_crit (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : AnalyticAt ℝ g 0)
    (h0 : g 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < r → gradient g x = 0 → g x = 0 := by
  obtain ⟨p, rp, hp⟩ := hg
  obtain ⟨r₁, hr₁pos, hr₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr₁pos' : (0:ℝ) < r₁ := by exact_mod_cast hr₁pos
  obtain ⟨G, R, hR, hGan, hGval⟩ := complexify n p (lt_of_lt_of_le hp.r_pos hp.r_le)
  have hgG : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < r₁ →
      G (fun i => ((y i : ℝ) : ℂ)) = (g y : ℂ) := by
    intro y hy
    rw [hGval]
    congr 1
    have := (hp.hasSum (mem_eball_of_norm_lt hy hr₁.le)).tsum_eq
    simpa using this
  have hG0 : G 0 = 0 := by
    have := hgG 0 (by simpa using hr₁pos')
    have h00 : (fun i => (((0 : EuclideanSpace ℝ (Fin n)) i : ℝ) : ℂ)) = (0 : Fin n → ℂ) := by
      funext i; simp
    rw [h0, h00] at this
    simpa using this
  obtain ⟨ε, hε, hcrit⟩ := crit_complex n G hR hGan hG0
  refine ⟨min (min ε R) r₁, lt_min (lt_min hε hR) hr₁pos', fun x hx hgrad => ?_⟩
  have hx1 : ‖x‖ < ε := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ < R := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : ‖x‖ < r₁ := hx.trans_le (min_le_right _ _)
  have hcx : ‖(fun i => ((x i : ℝ) : ℂ) : Fin n → ℂ)‖ ≤ ‖x‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le x i
  have hgd : DifferentiableAt ℝ g x :=
    (hp.analyticOnNhd x (mem_eball_of_norm_lt hx3 hr₁.le)).differentiableAt
  have hGd : DifferentiableAt ℂ G (fun i => ((x i : ℝ) : ℂ)) :=
    (hGan _ (mem_ball_zero_iff.2 (lt_of_le_of_lt hcx hx2))).differentiableAt
  have hfd := crit_transfer n g G hgG x hx3 hgd hGd hgrad
  have := hcrit _ (lt_of_le_of_lt hcx hx1) hfd
  rw [hgG x hx3] at this
  exact_mod_cast this

end PartI

end OMA.P_mo_350690_c2

theorem OMA.solution : type_of% @OMA.S_mo_350690_c2.main :=
  fun n g hg h0 _ => OMA.P_mo_350690_c2.real_crit n g hg h0
