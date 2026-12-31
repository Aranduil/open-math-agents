import OMAStatements.S_mo_394858_c2

namespace OMA.P_mo_394858_c2

/-- The forms `q` and `q a_i - p_i`. -/
noncomputable def forms {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  Fin.cons (Pi.single 0 1) fun i => Pi.single 0 (a i : ℂ) - Pi.single i.succ 1

lemma forms_indep {n : ℕ} (a : Fin n → ℝ) : LinearIndependent ℂ (forms a) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hs (j : Fin n) : g j.succ = 0 := by
    simpa [forms, Fin.sum_univ_succ, Pi.single_apply] using congrFun hg j.succ
  exact Fin.cases (by simpa [forms, Fin.sum_univ_succ, hs] using congrFun hg 0) hs

lemma forms_alg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, IsAlgebraic ℚ (a i)) (i j : Fin (n + 1)) :
    IsAlgebraic ℚ (forms a i j) := by
  have h (k) (x : ℂ) (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ ((Pi.single k x : Fin (n + 1) → ℂ) j) := by
    by_cases hk : j = k <;> simp [hk, hx, isAlgebraic_zero]
  exact Fin.cases (h _ _ isAlgebraic_one)
    (fun i => (h _ _ (ha i).algebraMap).sub (h _ _ isAlgebraic_one)) i

/-- On a proper rational subspace, `q` is bounded. -/
lemma bound_of_subspace {n : ℕ} (a : Fin n → ℝ)
    (hind : LinearIndependent ℚ (Fin.cons 1 a : Fin (n + 1) → ℝ))
    (T : Submodule ℚ (Fin (n + 1) → ℚ)) (hT : T ≠ ⊤) :
    ∃ B : ℝ, ∀ x : Fin (n + 1) → ℤ, (∀ i : Fin n, |x 0 * a i - x i.succ| ≤ 1) →
      (fun j => (x j : ℚ)) ∈ T → (x 0 : ℝ) ≤ B := by
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top T hT.lt_top
  obtain ⟨c, rfl⟩ := (dotProductEquiv ℚ (Fin (n + 1))).surjective f
  have hθ : (c 0 : ℝ) + ∑ i : Fin n, c i.succ * a i ≠ 0 := fun h => by
    have hz := Fintype.linearIndependent_iff.1 hind c
      (by simpa [Fin.sum_univ_succ, Rat.smul_def] using h)
    exact hf0 (by rw [show c = 0 from funext hz, map_zero])
  refine ⟨(∑ i : Fin n, |(c i.succ : ℝ)|) / |(c 0 : ℝ) + ∑ i : Fin n, c i.succ * a i|,
    fun x hp hmem => ?_⟩
  have h1 : (c 0 : ℝ) * x 0 + ∑ i : Fin n, (c i.succ : ℝ) * x i.succ = 0 := by
    have := hf hmem
    simp [dotProduct, Fin.sum_univ_succ] at this
    exact_mod_cast this
  rw [le_div_iff₀ (abs_pos.2 hθ)]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans ?_
  rw [← abs_mul, show (x 0 : ℝ) * (c 0 + ∑ i : Fin n, c i.succ * a i)
      = ∑ i : Fin n, c i.succ * (x 0 * a i - x i.succ) by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (_ : ℝ) (x 0 : ℝ), ← Finset.mul_sum]
    linear_combination h1]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hp i)

end OMA.P_mo_394858_c2

open OMA.P_mo_394858_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_394858_c2.main := by
  intro hS n hn a halg hind ε hε
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨S, hSf, hStop, hSx⟩ :=
    hS (n + 1) (by omega) (forms a) (forms_indep a) (forms_alg a halg) (n * ε / 2) (by positivity)
  choose! b hb using fun T (hT : T ∈ S) => bound_of_subspace a hind T (hStop T hT)
  obtain ⟨M, hM⟩ := (hSf.image b).bddAbove
  refine ((isCompact_closedBall (0 : Fin (n + 1) → ℤ)
    ((‖a‖ + 1) * max M (‖a‖ + 1))).finite_of_discrete.image
      fun x i => (x i.succ : ℚ) / x 0).subset ?_
  rintro r ⟨q, p, hq, hr, h⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  have key i : |q * a i - p i| ≤ (q : ℝ) ^ (-(1 / (n : ℝ) + ε)) := by
    rw [show -(1 / (n : ℝ) + ε) = 1 - (1 + 1 / n + ε) by ring, Real.rpow_sub hq0, Real.rpow_one,
      le_div_iff₀ (by positivity), show (q : ℝ) * a i - p i = q * (a i - p i / q) by field_simp,
      abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_of_le_one_right hq0.le ((le_div_iff₀ (by positivity)).1 (h i))
  have key1 i : |q * a i - p i| ≤ 1 :=
    (key i).trans (Real.rpow_le_one_of_one_le_of_nonpos hq1 (neg_nonpos.2 (by positivity)))
  set x : Fin (n + 1) → ℤ := Fin.cons (q : ℤ) p
  have hxn : ‖x‖ ≤ (‖a‖ + 1) * q := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.cases ?_ fun i => ?_)
    · simp [x]; nlinarith [norm_nonneg a]
    · have h1 := norm_le_norm_add_norm_sub (q * a i) (p i)
      have h2 := mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) hq0.le
      have h3 : ‖q * a i - p i‖ ≤ 1 := key1 i
      rw [norm_mul, Real.norm_natCast] at h1
      exact h1.trans (by linarith)
  have hqB : (q : ℝ) ≤ max M (‖a‖ + 1) := by
    by_contra! hc
    rw [max_lt_iff] at hc
    have hxpos : 0 < ‖x‖ := hq0.trans_le (by simpa [x] using norm_le_pi_norm x 0)
    have hlt : ‖∏ i, ∑ j, forms a i j * (x j : ℂ)‖ < ‖x‖ ^ (-(n * ε / 2)) := by
      rw [show ∏ i, ∑ j, forms a i j * (x j : ℂ) = ((q * ∏ i, (q * a i - p i) : ℝ) : ℂ) by
          simp [Fin.prod_univ_succ, forms, Pi.single_apply, sub_mul, x, mul_comm],
        Complex.norm_real, norm_mul, norm_prod, Real.norm_natCast]
      calc _ ≤ (q : ℝ) * ((q : ℝ) ^ (-(1 / (n : ℝ) + ε))) ^ n := by
            gcongr
            simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
              fun i _ => key i
        _ = ((q : ℝ) ^ 2) ^ (-(n * ε / 2)) := by
            rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast_mul hq0.le, mul_comm (q : ℝ),
              ← Real.rpow_add_one hq0.ne']
            congr 1; push_cast; field_simp; ring
        _ < _ := Real.rpow_lt_rpow_of_neg hxpos (by nlinarith [hc.2]) (neg_neg_of_pos (by positivity))
    obtain ⟨T, hT, hxT⟩ := hSx x (norm_pos_iff.1 hxpos) hlt
    have h1 := hb T hT x (by simpa [x] using key1) hxT
    simp [x] at h1
    linarith [hM (Set.mem_image_of_mem b hT)]
  exact ⟨x, mem_closedBall_zero_iff.2 (hxn.trans (by gcongr)), funext fun i => by simp [x, hr]⟩
