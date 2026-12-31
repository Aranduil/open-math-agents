import OMAStatements.S_ctln_proper_sources_die
import Mathlib

/-! Adapted for OMA from the public Lean proof in IsaacZhangg/neuro-conjectures
(CTLNProperSources.lean); see also the independent public proof in TRBF/kogaion.

The argument is that of the previous proof: for the source `u` and one out-neighbour `w`, `log u - w / u + ε t` is nonincreasing once the total activity `T`
is at least `θ / (1 + δ)`, so `u` tends to 0. What is new: one lemma `M` (if `c g + g' ≥ 0`, then `exp (c t) g` is monotone) gives positivity, the bound on `w`,
the lower bound on `T` and the monotone quantity; and `Z` writes each weighted sum exactly as `(1 + δ) (x i - T) + (ε + δ) r i`, with `r i` the activity entering `i`. -/

open OMA.S_ctln_proper_sources_die Set Filter Topology Real Finset

theorem M {g g' : ℝ → ℝ} {a t : ℝ} (c : ℝ) (o : 0 ≤ a) (h : ∀ t ≥ a, HasDerivWithinAt g (g' t) (Ici 0) t) (i : ∀ t ≥ a, 0 ≤ c * g t + g' t) (j : a ≤ t) : exp (c * a) * g a ≤ exp (c * t) * g t := by
  have h t j := ((hasDerivAt_id t).const_mul c).exp.hasDerivWithinAt.mul (h t j)
  have k t (l : t ∈ interior (Ici a)) := (h t (interior_subset l)).hasDerivAt (Ici_mem_nhds (o.trans_lt (by simpa using l)))
  refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun t l ↦ (h t l).continuousWithinAt.mono (Ici_subset_Ici.2 o)) (fun t l ↦ (k t l).differentiableAt.differentiableWithinAt)
    (fun t l ↦ ?_) self_mem_Ici j j
  rw [(k t l).deriv]
  refine (mul_nonneg (exp_pos (c * t)).le (i t (interior_subset l))).trans_eq ?_
  simp only [id]
  ring

theorem OMA.solution : type_of% @OMA.S_ctln_proper_sources_die.main := by
  intro n G _ ε δ θ d e e' o s ⟨a, k, ks, sk⟩ x x0 h
  have e1 : ε < 1 := e'.trans ((div_lt_one (by linarith)).2 (by linarith))
  have D i t (ht : 0 ≤ t) : HasDerivWithinAt (fun t ↦ x t i) (field G ε δ θ (x t) i) (Ici 0) t := hasDerivWithinAt_pi.1 (h t ht) i
  have N i {a t} (ha : 0 ≤ a) := M (t := t) 1 ha (fun t j ↦ D i t (ha.trans j)) (by simp [field])
  have p i t (ht : 0 ≤ t) : 0 ≤ x t i :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (exp_pos _).le (x0 i)).trans (N i le_rfl ht)) (exp_pos _)
  let T t := ∑ i, x t i
  let r i t := ∑ j, if i ≠ j ∧ G j i then x t j else 0
  have r0 i t (ht : 0 ≤ t) : 0 ≤ r i t := sum_nonneg fun j _ ↦ by split_ifs <;> simp [p j t ht]
  have Z i t : ∑ j, weight G ε δ i j * x t j = (1 + δ) * (x t i - T t) + (ε + δ) * r i t := by
    simp only [T, r, mul_sub, mul_sum]
    rw [← Fintype.sum_ite_eq i fun j ↦ (1 + δ) * x t j, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold weight
    grind
  simp only [field, Z] at D
  have B t (ht : 0 ≤ t) : x t k ≤ θ + x 0 k := by
    have := M 1 le_rfl (fun t j ↦ (D k t j).const_sub θ) (fun t j ↦ by
      have := Z k t ▸ sum_nonpos fun l _ ↦ mul_nonpos_of_nonpos_of_nonneg (by unfold weight; split_ifs <;> linarith) (p l t j)
      have := max_le o.le (add_le_of_nonpos_left this)
      linarith) ht
    simp at this
    nlinarith [one_le_exp ht, x0 k]
  have C : ∀ᶠ t in atTop, θ ≤ (1 + δ) * T t := by
    have hn : (1 : ℝ) ≤ n := mod_cast s.pos
    obtain ⟨c, hc⟩ : ∃ c, c = (1 + δ) * n - δ := ⟨_, rfl⟩
    have c0 : 0 < c := by nlinarith
    filter_upwards [eventually_ge_atTop 0, (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop c0)).eventually_gt_atTop (n * (1 + δ) / δ)] with t t0 a
    have := M c le_rfl (fun t j ↦ ((HasDerivWithinAt.fun_sum fun i _ ↦ D i t j).const_mul c).sub_const (n * θ)) (fun t j ↦ by
      have : n * θ - c * T t ≤ ∑ i, (-x t i + max 0 ((1 + δ) * (x t i - T t) + (ε + δ) * r i t + θ)) := by
        trans ∑ i, (-x t i + ((1 + δ) * (x t i - T t) + θ))
        · simp [sum_add_distrib, ← mul_sum, T, hc]; linarith
        gcongr with i
        exact le_max_of_le_right (by nlinarith [r0 i t j])
      rw [← mul_add]
      exact mul_nonneg c0.le (by simp only [T] at *; linarith)) t0
    have b : 0 ≤ T 0 := sum_nonneg fun i _ ↦ x0 i
    rw [div_lt_iff₀ d] at a
    simp at this a
    refine le_of_mul_le_mul_left ?_ (mul_pos (exp_pos (c * t)) c0)
    linear_combination (1 + δ) * this + θ * a + (1 + δ) * c * b + exp (c * t) * θ * hc
  by_cases z : ∀ t ≥ 0, x t s = 0
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (z t ht).symm)
  push Not at z
  have ⟨b, b0, z⟩ := z
  have ⟨c, l⟩ := eventually_atTop.1 (C.and (eventually_ge_atTop b))
  have P t (ht : c ≤ t) : 0 < x t s :=
    pos_of_mul_pos_right ((mul_pos (exp_pos _) ((p s b b0).lt_of_ne' z)).trans_le (N s b0 (l t ht).2)) (exp_pos _).le
  have c0 : 0 ≤ c := b0.trans (l c le_rfl).2
  have V t (ht : c ≤ t) := M 0 c0 (fun t j ↦ have q := D s t (c0.trans j); have z := (P t j).ne'; (((q.log z).sub ((D k t (c0.trans j)).div q z)).add ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt).neg) (fun t j ↦ by
      have a := P t j
      have b := p k t (c0.trans j)
      have y : x t s ≤ r k t := by
        simpa [ks, sk] using single_le_sum (f := fun j ↦ if k ≠ j ∧ G j k then x t j else 0) (fun j _ ↦ by split_ifs <;> simp [p j t (c0.trans ‹_›)]) (mem_univ s)
      rw [show r s t = 0 by simp [r, *]]
      have ⟨m, m'⟩ := max_le_iff.1 (le_refl (max 0 ((1 + δ) * (x t k - T t) + (ε + δ) * r k t + θ)))
      have : max 0 ((1 + δ) * (x t s - T t) + (ε + δ) * 0 + θ) * (x t s + x t k) ≤ (max 0 ((1 + δ) * (x t k - T t) + (ε + δ) * r k t + θ) + (1 - ε) * x t s) * x t s := by
        rw [max_mul_of_nonneg _ _ (by linarith)]
        exact max_le (by nlinarith [m, mul_pos a a]) (by nlinarith [mul_nonneg b (sub_nonneg.2 (l t j).1), mul_nonneg a.le (sub_nonneg.2 m'), mul_nonneg (mul_pos (add_pos e d) a).le (sub_nonneg.2 y)])
      refine (div_nonneg (sub_nonneg.2 this) (sq_nonneg (x t s))).trans_eq ?_
      field_simp
      ring) ht
  refine tendsto_order.2 ⟨fun a ha ↦ (eventually_ge_atTop c).mono fun t ht ↦ ha.trans (P t ht), fun η hη ↦ ?_⟩
  filter_upwards [eventually_ge_atTop c, eventually_gt_atTop ((log (x c s) - x c k / x c s + ε * c + (θ + x 0 k) / η - log η) / ε)] with t a b
  by_contra! f
  rw [div_lt_iff₀ e] at b
  have := V t a
  have := log_le_log hη f
  have := div_le_div₀ (by linarith [x0 k]) (B t (c0.trans a)) hη f
  simp at *
  linarith
