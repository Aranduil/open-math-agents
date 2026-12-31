import OMAStatements.S_arxiv_2209_12142_c2
import Mathlib
namespace OMA.P_arxiv_2209_12142_c2
open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator
open OMA.S_arxiv_2209_12142_c2

private noncomputable def g : Game 1 where
  graph := ⊤
  regulatorAdjacent := fun i => (Fin.succ_ne_zero i).symm
  input := ![1, 0]
  running := 0
  terminal := 0
  runningSymm := fun _ => Matrix.isSymm_zero
  terminalSymm := fun _ => Matrix.isSymm_zero
  horizon := 1
  horizonPos := one_pos

private lemma hor : g.horizon = 1 := rfl

private lemma term0 (i : Fin 1) : g.terminalExtended i = 0 := by
  ext v w
  refine Fin.cases rfl (fun j => ?_) v
  refine Fin.cases rfl (fun k => rfl) w

private lemma cost_eq (i : Fin 1) (a : ℝ → Fin 1 → ℝ) (x : ℝ → State 1) :
    g.cost i a x = (∫ t in (0 : ℝ)..1, (a t i) ^ 2) / 2 := by
  have h : g.running i = 0 := rfl
  have h1 : g.horizon = 1 := rfl
  simp [Game.cost, term0, h, h1]

private lemma solve (c d : ℝ) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
    ∃ x : ℝ → ℝ, x 0 = c ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt x (x t + d * u t) (Icc 0 1) t := by
  set U : ℝ → ℝ := IccExtend (zero_le_one' ℝ) ((Icc (0 : ℝ) 1).domRestrict u) with hU
  have hUc : Continuous U := (continuousOn_iff_continuous_domRestrict.1 hu).Icc_extend'
  have hUe : ∀ t ∈ Icc (0 : ℝ) 1, U t = u t := fun t ht => by
    rw [hU, IccExtend_of_mem _ _ ht]; rfl
  have hc : Continuous fun s => Real.exp (-s) * (d * U s) := by fun_prop
  refine ⟨fun t => Real.exp t * (c + ∫ s in (0 : ℝ)..t, Real.exp (-s) * (d * U s)), by simp,
    fun t ht => ?_⟩
  have h1 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := (Real.hasDerivAt_exp t).mul (h1.const_add c)
  refine (h2.congr_deriv ?_).hasDerivWithinAt
  rw [← hUe t ht]
  have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (d * U t) * this

private lemma nash_zero (u : ℝ → ℝ) (x : ℝ → State 1) (h : g.dynamics u (fun _ _ => 0) x) :
    g.nash u (fun _ _ => 0) x := by
  refine ⟨fun i => continuousOn_const, h, fun i b y _ _ _ _ => ?_⟩
  rw [cost_eq, cost_eq]
  have : 0 ≤ ∫ t in (0 : ℝ)..1, (b t i) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, zero_div]
  linarith

private lemma dyn_exists (initial : State 1) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
    ∃ x : ℝ → State 1, x 0 = initial ∧ g.dynamics u (fun _ _ => 0) x := by
  choose x h0 h1 using fun v => solve (initial v) (g.input v) u hu
  refine ⟨fun t v => x v t, funext h0, fun t ht v => ?_⟩
  rw [hor] at ht ⊢
  simpa using h1 v t ht

private lemma assump : g.assumptionOne := by
  refine ⟨fun i => ⟨fun _ => 0, (term0 i).symm, fun t _ => ⟨Matrix.isSymm_zero, fun v w => ?_⟩⟩,
    fun initial u hu => ?_⟩
  · have h : g.running i = 0 := rfl
    simpa [h] using hasDerivWithinAt_const t (Icc 0 g.horizon) (0 : ℝ)
  · obtain ⟨x, h0, h⟩ := dyn_exists initial u hu
    exact ⟨_, x, h0, nash_zero u x h⟩

private lemma not_ctrl : ¬ g.controllable := by
  intro h
  obtain ⟨u, a, x, hu, h0, h1, hc, hd, hn⟩ := h 0 ![0, 1]
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, a t 0 = 0 := by
    obtain ⟨y, hy0, hy⟩ := dyn_exists 0 u hu
    have h2 := hn 0 (fun _ _ => 0) y (fun _ => continuousOn_const)
      (fun t j hj => absurd (Subsingleton.elim j 0) hj) (hy0.trans h0.symm) hy
    rw [cost_eq, cost_eq] at h2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, zero_div] at h2
    intro t ht
    by_contra hne
    have := intervalIntegral.integral_pos one_pos (f := fun t => (a t 0) ^ 2) ((hc 0).pow 2)
      (fun t _ => sq_nonneg _) ⟨t, ht, by positivity⟩
    linarith
  have hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => x s 1) (x t 1) (Icc 0 1) t := by
    intro t ht
    have h3 := hd t ht 1
    have hi : g.input 1 = 0 := rfl
    rw [hor] at h3
    simpa [ha t ht, hi] using h3
  have hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => Real.exp (-s) * x s 1) 0 (Icc 0 1) t := by
    intro t ht
    have e : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_neg t).exp
    refine (e.hasDerivWithinAt.mul (hx t ht)).congr_deriv ?_
    ring
  have hk := constant_of_has_deriv_right_zero (fun t ht => (hz t ht).continuousWithinAt)
    (fun t ht => ((hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))) 1 (by simp)
  have h4 : x 1 1 = 1 := by
    have := congrFun h1 1; exact this
  have h5 : x 0 1 = 0 := by rw [h0]; rfl
  rw [h4, h5] at hk
  simp at hk

private lemma exp_mul_eig {m k : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (N : Matrix m k ℝ) (c : ℝ) (h : A * N = c • N) :
    NormedSpace.exp A * N = Real.exp c • N := by
  have hp : ∀ n : ℕ, A ^ n * N = c ^ n • N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, h, Matrix.mul_smul, ih, smul_smul, pow_succ,
        mul_comm]
  ext v j
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  let φ : Matrix m m ℝ →+ ℝ :=
    { toFun := fun X => (X * N) v j, map_zero' := by simp, map_add' := by simp [Matrix.add_mul] }
  have hφ : Continuous φ := by
    change Continuous fun X : Matrix m m ℝ => ∑ i, X v i * N i j
    exact continuous_finsetSum _ fun i _ =>
      (continuous_id.matrix_elem v i).mul continuous_const
  have h2 := h1.map φ hφ
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).mul_right (N v j)
  rw [← Real.exp_eq_exp_ℝ] at h3
  refine h2.unique ?_
  have h4 : (φ ∘ fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n)) =
      fun n : ℕ => ((n.factorial : ℝ)⁻¹ • c ^ n) * N v j := by
    funext n
    change (((n.factorial : ℝ)⁻¹ • A ^ n) * N) v j = _
    rw [Matrix.smul_mul, hp]
    simp [mul_assoc]
  rw [h4]
  exact h3

private lemma bd (v : Vertex 1) :
    g.boundary v 0 = Real.exp (-1) * (1 : Matrix (Vertex 1) (Vertex 1) ℝ) v 1 := by
  set N : Matrix (AugmentedIndex 1) (Fin 1) ℝ :=
    Matrix.of fun (k : AugmentedIndex 1) (p : Fin 1) =>
      (Fin.cases ((1 : Matrix (Vertex 1) (Vertex 1) ℝ) k.2 p.succ)
        (fun i => -g.terminalExtended i k.2 p.succ) k.1 : ℝ) with hN
  have n0 : ∀ v p, N (0, v) p = (1 : Matrix (Vertex 1) (Vertex 1) ℝ) v p.succ := fun _ _ => rfl
  have n1 : ∀ v p, N (1, v) p = 0 := fun v p => by
    change -g.terminalExtended 0 v p.succ = 0
    rw [term0]; simp
  have m0 : ∀ v w, g.augmented (0, v) (0, w) = (1 : Matrix (Vertex 1) (Vertex 1) ℝ) v w :=
    fun _ _ => rfl
  have m1 : ∀ v w, g.augmented (1, v) (0, w) = 0 := fun _ _ => rfl
  have hE : ((-g.horizon) • g.augmented) * N = (-1 : ℝ) • N := by
    have : g.augmented * N = N := by
      ext ⟨i, v⟩ p
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [n1, mul_zero, Finset.sum_const_zero, add_zero]
      fin_cases i
      · change ∑ w, g.augmented (0, v) (0, w) * N (0, w) p = N (0, v) p
        simp only [m0, n0]
        rw [← Matrix.mul_apply, Matrix.one_mul]
      · change ∑ w, g.augmented (1, v) (0, w) * N (0, w) p = N (1, v) p
        simp [m1, n1]
    rw [Matrix.smul_mul, this]; rfl
  change (NormedSpace.exp ((-g.horizon) • g.augmented) * N) (0, v) 0 = _
  rw [exp_mul_eig _ _ _ hE, Matrix.smul_apply, n0]
  rfl

private lemma not_obs : ¬ g.obstruction := by
  rintro ⟨p, _, v, w, hvw, _, h⟩
  have h1 := congrFun h 0
  rw [bd, bd] at h1
  have h2 := mul_left_cancel₀ (Real.exp_pos _).ne' h1
  fin_cases v <;> fin_cases w <;> simp_all [Matrix.one_apply]

theorem main : ¬ (type_of% @OMA.S_arxiv_2209_12142_c2.main) := fun h =>
  not_obs (h 1 g one_pos (fun h => by simpa [g] using congrFun h 0) assump not_ctrl)

end OMA.P_arxiv_2209_12142_c2
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_12142_c2.main) := OMA.P_arxiv_2209_12142_c2.main
