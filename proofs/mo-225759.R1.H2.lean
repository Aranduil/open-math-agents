import OMAReductions.R_mo_225759_R1
import Mathlib

-- Credit: @jmillertasirio
/- A nonempty affine line arrangement has a loop on which one defining
linear equation winds once. A continuous logarithm on the whole complement
would be impossible, whereas it exists on a copy of the affine plane. -/

open OMA.S_mo_225759 Complex Filter
open scoped Topology Manifold ContDiff

private lemma noClosedLift (g : ℝ → ℂ) (hg : Continuous g)
    (h : ∀ t : ℝ, exp (g t) = exp (g 0) * exp (t * I)) (he : g (2 * Real.pi) = g 0) :
    False := by
  have eq : g = fun t : ℝ => g 0 + t * I := by
    refine isCoveringMap_exp.eq_of_comp_eq hg (by fun_prop) ?_ 0 (by simp)
    funext t
    apply Subtype.ext
    change exp (g t) = exp (g 0 + t * I)
    rw [exp_add, h]
  have hzero := congrFun eq (2 * Real.pi)
  rw [he] at hzero
  have hne : ((↑(2 * Real.pi : ℝ)) : ℂ) * I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  exact hne (add_left_cancel (show g 0 + ↑(2 * Real.pi : ℝ) * I = g 0 + 0 by
    rw [add_zero]; exact hzero.symm))

private lemma transverse {T : Finset (AffineSubspace ℂ (ℂ × ℂ))}
    (a : ℂ × ℂ) (b : complement T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 → z • (b.val - a) + a ∈ complement T := by
  let p (z : ℂ) := z • (b.val - a) + a
  have hp : Continuous p := by unfold p; fun_prop
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ L ∈ T, a ∉ L → p z ∉ L := by
    rw [Filter.eventually_all_finset]
    intro L _
    by_cases ha : a ∈ L
    · exact Eventually.of_forall fun _ hn => (hn ha).elim
    have hc := L.isClosed_direction_iff.mp (Submodule.closed_of_finiteDimensional _)
    have h0 : p 0 ∈ (L : Set (ℂ × ℂ))ᶜ := by simpa [p] using ha
    exact (hp.continuousAt.eventually (hc.isOpen_compl.eventually_mem h0)).mono
      fun _ h _ => h
  obtain ⟨ε, he, hn⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ε, he, ?_⟩
  intro z hz hne hmem
  obtain ⟨L, hL, hy⟩ := Set.mem_iUnion₂.mp hmem
  have ha : a ∈ L := by
    by_contra h
    exact hn (show z ∈ Metric.ball 0 ε by simpa using hz) L hL h hy
  have hd := (AffineSubspace.vsub_right_mem_direction_iff_mem ha _).mpr hy
  change z • (b.val - a) + a - a ∈ L.direction at hd
  rw [add_sub_cancel_right, L.direction.smul_mem_iff hne] at hd
  exact b.property (Set.mem_iUnion₂.mpr ⟨L, hL,
    (AffineSubspace.vsub_right_mem_direction_iff_mem ha _).mp hd⟩)

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_mo_225759_R1.H2 := by
  intro S T hS _ lines hhome
  obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
  by_cases ht : T.Nonempty
  · exfalso
    obtain ⟨L, hL⟩ := ht
    have dim : Module.finrank ℂ L.direction = 1 := lines L hL
    have hdim : Module.finrank ℂ (ℂ × ℂ) = 2 := by simp [Module.finrank_prod]
    obtain ⟨a, ha⟩ := L.nonempty_iff_ne_bot.mpr (by
      intro h
      rw [h, AffineSubspace.direction_bot, finrank_bot] at dim
      omega)
    have hlt : L.direction < ⊤ := lt_top_iff_ne_top.mpr (by
      intro h; rw [h, finrank_top, hdim] at dim; omega)
    obtain ⟨f, hf, hker⟩ := L.direction.exists_le_ker_of_lt_top hlt
    have hker' : L.direction = f.ker := Submodule.eq_of_le_of_finrank_le hker (by
      have := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hf)
      omega)
    obtain ⟨e⟩ := hhome
    let incl : ℂ × ℂ → complement ∅ := fun x => ⟨x, by simp [complement]⟩
    have ci : Continuous incl := continuous_id.subtype_mk _
    let u : C(ℂ × ℂ, ℂ) := ⟨fun x => f ((e (incl x)).val - a),
      f.continuous_of_finiteDimensional.comp
        ((continuous_subtype_val.comp (e.continuous.comp ci)).sub continuous_const)⟩
    have hzero (x) : u x ≠ 0 := by
      intro hx
      have hdir : (e (incl x)).val - a ∈ L.direction := by
        rw [hker']; exact LinearMap.mem_ker.mpr hx
      exact (e (incl x)).property (Set.mem_iUnion₂.mpr
        ⟨L, hL, (AffineSubspace.vsub_right_mem_direction_iff_mem ha _).mp hdir⟩)
    obtain ⟨F, ⟨_, hF⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      u (exp_log (hzero 0)) hzero
    let G : complement T → ℂ := fun x => F (e.symm x).val
    have hG : Continuous G :=
      F.continuous.comp (continuous_subtype_val.comp e.symm.continuous)
    have lift (x : complement T) : exp (G x) = f (x.val - a) := by
      have he : incl (e.symm x).val = e.symm x := rfl
      change exp (F (e.symm x).val) = _
      rw [show exp (F (e.symm x).val) = f ((e (incl (e.symm x).val)).val - a)
        from congrFun hF _, he, e.apply_symm_apply]
    let b := e (incl 0)
    obtain ⟨ε, hε, hb⟩ := transverse a b
    let z (t : ℝ) : ℂ := ↑(ε / 2) * exp (t * I)
    have loop (t : ℝ) : z t • (b.val - a) + a ∈ complement T := by
      apply hb
      · simp [z, norm_exp_ofReal_mul_I, abs_of_pos hε]
        <;> linarith
      · exact mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) (exp_ne_zero _)
    let γ (t : ℝ) : complement T := ⟨_, loop t⟩
    have cγ : Continuous γ := by
      unfold γ
      apply Continuous.subtype_mk
      unfold z
      fun_prop
    refine noClosedLift (G ∘ γ) (hG.comp cγ) ?_ ?_
    · intro t
      simp only [Function.comp_apply, lift, γ, add_sub_cancel_right, map_smul, smul_eq_mul]
      simp [z]
      <;> ring
    · apply congrArg G
      apply Subtype.ext
      simp [γ, z, exp_two_pi_mul_I]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht
    exact ⟨Diffeomorph.refl _ _ _⟩
