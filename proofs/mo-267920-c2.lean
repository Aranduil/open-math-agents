import OMAStatements.S_mo_267920_c2
import Mathlib

/-! Same idea as the previous proof: a curve that crosses, near one point, the image of every bounded sequence, so that finitely many evaluations
always agree on two points `z` and `z⁻¹`. New here: the manifold is the circle, where a continuous injective map is an embedding by compactness;
the curve is a Tietze extension with values in `ℕ → [0, 1]`; the common kernel comes from infinitely many vectors in a finite-dimensional space
being linearly dependent; and one term, `max (y|y|) ‖W y‖`, separates `z` from `z⁻¹` when `W y = 0`. -/

open Set Function unitInterval Topology Filter Real

abbrev G := lp (fun _ : ℕ ↦ ℝ) 2

noncomputable def φ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2

noncomputable def T (u : ℕ → I) : G →L[ℝ] ℝ := ∑' k, ((1 / 2) ^ k * (2 * u k - 1) : ℝ) • φ k

theorem A (u : ℕ → I) k : ‖((1 / 2) ^ k * (2 * u k - 1) : ℝ) • φ k‖ ≤ (1 / 2) ^ k := by
  have a : ‖φ k‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ (lp.norm_apply_le_norm two_ne_zero x k).trans (by simp [φ])
  have b : |2 * (u k : ℝ) - 1| ≤ 1 := by grind [(u k).2.1, (u k).2.2]
  rw [norm_smul, norm_mul, norm_eq_abs (2 * _ - 1)]
  grw [a, b]
  simp

theorem V u (g : G) : T u g = ∑' k, (1 / 2) ^ k * (2 * u k - 1) * g k :=
  ((ContinuousLinearMap.apply ℝ ℝ g).map_tsum (summable_geometric_two.of_norm_bounded (A u))).trans (by simp; rfl)

theorem K : ∃ g : C(ℝ, ℕ → I), ∀ u, ∃ r, ∀ k : ℕ, g (r + k * (2 * π)) = u := by
  have ⟨g, h⟩ := ContinuousMap.exists_restrict_eq isClosed_cantorSet ⟨_, cantorToHilbert_continuous.comp cantorSetHomeomorphNatToBool.continuous⟩
  refine ⟨g.comp ⟨_, continuous_sin⟩, fun u ↦ ?_⟩
  have ⟨x, y⟩ := (cantorToHilbert_surjective.comp cantorSetHomeomorphNatToBool.surjective) u
  have := cantorSet_subset_unitInterval x.2
  exact ⟨arcsin x, fun k ↦ by simpa [sin_arcsin (by grind) this.2] using .trans congr($h x) y⟩

theorem L {n} (g : Fin n → G) : ∃ u, T u ≠ 0 ∧ ∀ j, T u (g j) = 0 := by
  have ⟨c, h, a⟩ := not_linearIndependent_iff_finsupp.1 (Module.Finite.not_linearIndependent_of_infinite (R := ℝ) fun k j ↦ (1 / 2) ^ k * g j k)
  have ⟨i, b⟩ := Finsupp.ne_iff.1 a
  have ⟨M, m, m'⟩ := (c.finite_range.image abs).bddAbove.exists_ge 1
  have m := one_pos.trans_le m
  let u k : I := ⟨(1 + c k / M) / 2, by
    have := m' _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [← div_le_one m, ← abs_of_pos m, ← abs_div, abs_le] at this
    constructor <;> grind⟩
  have v k : 2 * (u k : ℝ) - 1 = c k / M := by grind
  refine ⟨u, fun h ↦ ?_, fun j ↦ ?_⟩
  · have := V u (lp.single 2 i 1)
    rw [h, tsum_eq_single i (by simp +contextual [Pi.single_apply])] at this
    simp_all [m.ne']
  · rw [V, tsum_eq_sum (s := c.support) (by simp +contextual [v])]
    have := congr(M⁻¹ * $h j)
    simp [Finsupp.sum, Finset.mul_sum] at this
    simp only [v, ← this]
    congr with k
    simp
    ring

noncomputable def W (y : ℝ) := y • T (K.choose |y|⁻¹)

theorem m y : W (-y) = -W y := by ext; simp [W]

noncomputable def i (z : Circle) : ℝ × ℝ × G →L[ℝ] ℝ := (z : ℂ).re • .fst ℝ _ _ + max ((z : ℂ).im * |(z : ℂ).im|) ‖W (z : ℂ).im‖ • (.fst ℝ _ _ ∘L .snd ℝ _ _) + W (z : ℂ).im ∘L .snd ℝ _ _ ∘L .snd ℝ _ _

theorem D : IsEmbedding i := by
  have c : Continuous W := continuous_iff_continuousAt.2 fun y ↦ by
    unfold W
    by_cases h : y = 0
    · have := tendsto_id.zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨2, fun y : ℝ ↦ tsum_of_norm_bounded hasSum_geometric_two (A (K.choose |y|⁻¹))⟩ : IsBoundedUnder (· ≤ ·) (𝓝 0) (norm ∘ fun y : ℝ ↦ T (K.choose |y|⁻¹)))
      simpa [h, ContinuousAt] using this
    · have : ContinuousAt (fun x : ℝ ↦ |x|⁻¹) y := by fun_prop (disch := simpa)
      have : Continuous T := continuous_tsum (fun k ↦ by fun_prop) summable_geometric_two fun k u ↦ A u k
      fun_prop
  refine (Continuous.isClosedEmbedding (by unfold i; fun_prop) fun z w h ↦ ?_).isEmbedding
  have h1 := congr($h (1, 0))
  have h2 := congr($h (0, 1, 0))
  have h3 g := congr($h (0, 0, g))
  simp [i] at h1 h2 h3
  have r (z : Circle) := (Complex.normSq_apply _).symm.trans z.normSq_coe
  refine Circle.ext (Complex.ext h1 ?_)
  by_contra q
  have k : (w : ℂ).im = -(z : ℂ).im := by grind [r z, r w]
  simp only [k, m] at h2 h3
  have u : W (z : ℂ).im = 0 := by
    ext g
    simpa [self_eq_neg] using h3 g
  simp [u] at h2
  grind

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267920_c2.main) := by
  intro H
  have ⟨U, o, O, n, f, E⟩ := H ℝ 1 Circle _ i D 1
  have ⟨u, v, w⟩ := L fun j ↦ (f j).2.2
  have ⟨r, R⟩ := K.choose_spec u
  have l : Tendsto (fun k : ℕ ↦ (r + k * (2 * π))⁻¹) .atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const two_pi_pos))
  have q : Tendsto (fun t ↦ Circle.exp (arcsin t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (by fun_prop : Continuous fun t ↦ Circle.exp (arcsin t)).continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
  have a := o.mem_nhds O
  have ⟨k, k1, k2, k3⟩ := (((q.comp l).eventually a).and (((q.comp l).inv.eventually (p := (· ∈ U)) (by simpa using a)).and (l.eventually (Ioo_mem_nhdsGT (lt_min one_pos (norm_pos_iff.2 v)))))).exists
  have Q : W (r + k * (2 * π))⁻¹ = (r + k * (2 * π))⁻¹ • T u := by
    rw [W, abs_of_pos k3.1, inv_inv, R]
  simp only [comp_apply] at k1 k2
  generalize (r + k * (2 * π))⁻¹ = t at *
  have S : (Circle.exp (arcsin t) : ℂ).im = t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_arcsin] <;> grind
  generalize Circle.exp (arcsin t) = z at *
  have N : t * |t| ≤ ‖t • T u‖ := by
    rw [norm_smul, norm_eq_abs, mul_comm]
    gcongr
    grind
  have := @E.injective ⟨_, k1⟩ ⟨_, k2⟩ (funext fun j ↦ by
    simp [i, Circle.coe_inv_eq_conj, S, m, Q, w]
    rw [max_eq_right N, max_eq_right (by nlinarith [k3.1, abs_of_pos k3.1])]
    simp)
  have := congr(($this : ℂ).im)
  simp [Circle.coe_inv_eq_conj, S] at this
  grind
