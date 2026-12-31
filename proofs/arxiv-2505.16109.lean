import OMAStatements.S_arxiv_2505_16109
import Mathlib

/-! Same strategy as the previous proof: a bound at almost every point, simultaneous for all coefficients by density, then Hahn-Banach at each point and
integration. `Q` is the deterministic part, for fixed numbers `t i`: the map `∑ a i • x i ↦ ∑ a i * t i` is a functional on the span of the `x i`
(`range_dualMap_eq_dualAnnihilator_ker`), of norm at most `H`, and it is extended to `X`. The two passages from the open unit ball to all vectors are one limit, `L`. -/

open OMA.S_arxiv_2505_16109 MeasureTheory Set Topology Real

theorem L {a b c : ℝ} (h : ∀ s > b, a ≤ c * s) : a ≤ c * b :=
  ge_of_tendsto ((continuous_const_mul c).continuousWithinAt (s := Ioi b)) (eventually_mem_nhdsWithin.mono h)

theorem J {s : ℝ} (h : 0 < s) : ‖(s : ℂ)⁻¹‖ = s⁻¹ := by simp [h.le]

theorem Q {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ} (q : 0 < p) {n : ℕ} (x : Fin n → X) (t : Fin n → ℂ) {H : ℝ} (o : 0 ≤ H)
    (B : ∀ a : Fin n → ℂ, ‖∑ i, a i • x i‖ < 1 → ‖∑ i, a i * t i‖ ≤ H) : (∑ i, ‖t i‖ ^ p) ^ p⁻¹ ≤ weakLpNorm p x * H := by
  let S := Fintype.linearCombination ℂ x
  let τ := Fintype.linearCombination ℂ t
  have D a : ‖τ a‖ ≤ H * ‖S a‖ := L fun s i ↦ by
    have j := (norm_nonneg _).trans_lt i
    have : ‖S ((s : ℂ)⁻¹ • a)‖ < 1 → ‖τ ((s : ℂ)⁻¹ • a)‖ ≤ H := B _
    simp only [map_smul, norm_smul, J j, ← div_eq_inv_mul, div_lt_one j, div_le_iff₀ j] at this
    exact this i
  have ⟨f, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker S).ge ((Submodule.mem_dualAnnihilator τ).2 fun a i ↦ by simpa [show S a = 0 from i] using D a)
  have E a : f (S a) = τ a := e ▸ rfl
  have ⟨G, u, v⟩ := exists_extension_norm_eq S.range ((f.domRestrict S.range).mkContinuous H (by rintro ⟨_, a, rfl⟩; simpa [E] using D a))
  have g i : G (x i) = t i := by
    simpa [S, τ] using (u ⟨_, Pi.single i 1, rfl⟩).trans (E _)
  refine L fun s i ↦ ?_
  have j := o.trans_lt i
  have : _ ≤ weakLpNorm p x := le_csSup ⟨(∑ i, ‖x i‖ ^ p) ^ (1 / p), ?_⟩ ⟨(s : ℂ)⁻¹ • G, ?_, rfl⟩
  · simp only [ContinuousLinearMap.smul_apply, g, norm_smul, J j, mul_rpow (inv_nonneg.2 j.le) (norm_nonneg _), ← Finset.mul_sum] at this
    rwa [mul_rpow (by positivity) (by positivity), one_div, rpow_rpow_inv (by positivity) q.ne', ← div_eq_inv_mul, div_le_iff₀ j] at this
  · rintro _ ⟨φ, k, rfl⟩
    gcongr with i
    exact by simpa using φ.le_of_opNorm_le k.le (x i)
  · rw [norm_smul, J j, ← div_eq_inv_mul, div_lt_one j]
    exact (v.trans_le (LinearMap.mkContinuous_norm_le _ o _)).trans_lt i

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16109.main := by
  intro X _ _ _ Ω _ m p F T h a b c
  have q : 0 < p := one_pos.trans_le (by simpa using F.out)
  refine ⟨ENNReal.toReal_nonneg, fun n x ↦ ?_⟩
  have K : ∀ᵐ ω ∂m, ∀ a : Fin n → ℂ, ‖∑ i, a i • x i‖ < 1 → ‖∑ i, a i * T (x i) ω‖ ≤ h ω := by
    have ⟨D, d, e⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℂ)
    refine ((ae_ball_iff d).2 fun a _ ↦ Filter.eventually_imp_distrib_left.2 fun (k : ‖∑ i, a i • x i‖ < 1) ↦ (?_ : ∀ᵐ ω ∂m, ‖∑ i, a i * T (x i) ω‖ ≤ h ω)).mono fun ω i a k ↦ ?_
    · filter_upwards [c _ k, Lp.coeFn_fun_finsetSum .univ fun i ↦ a i • T (x i), ae_all_iff.2 fun i ↦ Lp.coeFn_smul (a i) (T (x i))] with ω u v w
      simp_all
    exact closure_minimal (s := {a : Fin n → ℂ | ‖∑ i, a i • x i‖ < 1} ∩ D) (t := {a : Fin n → ℂ | ‖∑ i, a i * T (x i) ω‖ ≤ h ω}) (fun a l ↦ i a l.2 l.1) (isClosed_le (by fun_prop) (by fun_prop)) (e.open_subset_closure_inter (isOpen_lt (by fun_prop) (by fun_prop)) k)
  have N {E} [NormedAddCommGroup E] {f : Ω → E} (i : MemLp f (.ofReal p) m) : Integrable (fun ω ↦ ‖f ω‖ ^ p) m ∧ (eLpNorm f (.ofReal p) m).toReal ^ p = ∫ ω, ‖f ω‖ ^ p ∂m := by
    have z : ENNReal.ofReal p ≠ 0 := by simpa
    have t := ENNReal.toReal_ofReal q.le
    rw [i.eLpNorm_eq_integral_rpow_norm z (by simp), ENNReal.toReal_ofReal (by positivity), t, rpow_inv_rpow (by positivity) q.ne']
    exact ⟨by simpa [t] using i.integrable_norm_rpow z (by simp), rfl⟩
  have W : 0 ≤ weakLpNorm p x := sSup_nonneg (by rintro _ ⟨φ, _, rfl⟩; positivity)
  have M i := N (Lp.memLp (T (x i)))
  rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) q, mul_rpow (by positivity) W, (N b).2, ← integral_mul_const]
  simp_rw [Lp.norm_def, M]
  rw [← integral_finset_sum _ fun i _ ↦ (M i).1]
  refine integral_mono_ae (integrable_finset_sum _ fun i _ ↦ (M i).1) ((N b).1.mul_const _) ?_
  filter_upwards [K, a] with ω k o
  have := Q q x _ o k
  rwa [rpow_inv_le_iff_of_pos (by positivity) (by positivity) q, mul_comm, mul_rpow o W, ← norm_of_nonneg o] at this
