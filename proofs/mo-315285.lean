import OMAStatements.S_mo_315285

namespace OMA.Helper
open OMA.S_mo_315285 Filter Set
open scoped Topology

lemma s_bounds : 0 < stable ∧ stable < 1 / 2 ∧ stable ^ 2 - 3 * stable + 1 = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold stable
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma u_bounds : 1 < unstable ∧ unstable ^ 2 - 3 * unstable + 1 = 0 ∧ unstable - stable = Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold unstable stable
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma key (a : ℝ) (ha : |a| < 1/2) : ‖(a : UnitAddCircle)‖ = |a| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := a) one_ne_zero).2 (by rw [abs_one]; linarith)

lemma proj_sub (x y : V) : project x - project y = project (x - y) := by
  simp [project]

lemma norm_proj (v : V) (h : ‖v‖ < 1 / 2) : ‖project v‖ = ‖v‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs] at h ⊢
  simp only [project]
  rw [key v.1.1 (by linarith [le_max_left |v.1.1| |v.1.2|, le_max_left (max |v.1.1| |v.1.2|) (max |v.2.1| |v.2.2|)]),
    key v.1.2 (by linarith [le_max_right |v.1.1| |v.1.2|, le_max_left (max |v.1.1| |v.1.2|) (max |v.2.1| |v.2.2|)]),
    key v.2.1 (by linarith [le_max_left |v.2.1| |v.2.2|, le_max_right (max |v.1.1| |v.1.2|) (max |v.2.1| |v.2.2|)]),
    key v.2.2 (by linarith [le_max_right |v.2.1| |v.2.2|, le_max_right (max |v.1.1| |v.1.2|) (max |v.2.1| |v.2.2|)])]

lemma dist_proj (x y : V) (h : dist x y < 1 / 2) : dist (project x) (project y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, proj_sub, norm_proj _ (by rwa [← dist_eq_norm])]

lemma cat_eig (r t : ℝ) (hr : r ^ 2 - 3 * r + 1 = 0) : cat (eigenline r t) = eigenline r (r * t) := by
  simp only [cat, eigenline, Prod.mk.injEq]
  constructor
  · ring
  · linear_combination (-t) * hr

lemma iter_weak (t : ℝ) (n : ℕ) :
    (dynamics^[n]) ((0, eigenline stable t) : V) = (0, eigenline stable (stable ^ n * t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [dynamics, cat_eig _ _ s_bounds.2.2]
    simp [cat]
    congr 1; ring

lemma conj_eq : ∀ x : V, dynamics (eigencoords x) =
      eigencoords ((stable ^ 2 * x.1.1, stable * x.1.2),
        (unstable ^ 2 * x.2.1, unstable * x.2.2)) := by
  intro x
  have hs := s_bounds.2.2
  have hu := u_bounds.2.1
  have cl : ∀ a b, cat (a + b : ℝ × ℝ) = cat a + cat b := by
    intro a b; simp only [cat, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    rw [Prod.mk.injEq]; constructor <;> ring
  simp only [dynamics, eigencoords, cl, cat_eig _ _ hs, cat_eig _ _ hu]
  simp only [sq, mul_assoc]

lemma norm_weak (a : ℝ) : ‖((0, eigenline stable a) : V)‖ = |a| := by
  obtain ⟨h1, h2, -⟩ := s_bounds
  have : |stable - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  simp only [Prod.norm_def, eigenline, Real.norm_eq_abs, abs_mul, norm_zero]
  have : |stable - 1| * |a| ≤ |a| := by nlinarith [abs_nonneg a]
  rw [max_eq_left this, max_eq_right (abs_nonneg a)]

lemma bij : Function.Bijective eigencoords := by
  have hd : unstable - stable ≠ 0 := by
    rw [u_bounds.2.2]; positivity
  let g : V → V := fun y =>
    ((y.1.1 - (y.1.2 - (stable - 1) * y.1.1) / (unstable - stable),
      y.2.1 - (y.2.2 - (stable - 1) * y.2.1) / (unstable - stable)),
     ((y.1.2 - (stable - 1) * y.1.1) / (unstable - stable),
      (y.2.2 - (stable - 1) * y.2.1) / (unstable - stable)))
  rw [Function.bijective_iff_has_inverse]
  refine ⟨g, ?_, ?_⟩
  · intro x
    simp only [g, eigencoords, eigenline, Prod.fst_add, Prod.snd_add]
    ext <;> simp <;> field_simp <;> ring
  · intro y
    simp only [g, eigencoords, eigenline, Prod.mk_add_mk]
    ext <;> simp <;> field_simp <;> ring

lemma hcomm : ∀ x : V, project (dynamics x) = dynamics (project x) := by
  intro x; simp [project, dynamics, cat]

lemma no_r : ¬ ∃ r : Torus → ℝ, Measurable r ∧ (∀ p, 0 < r p) ∧
      {q | dist q 0 < r 0 ∧ hasNegativeRate q} ⊆ strongLeaf := by
  rintro ⟨r, -, hr, hsub⟩
  obtain ⟨hs0, hs1, -⟩ := s_bounds
  set t := min (r 0 / 2) (1/4) with ht
  have ht0 : 0 < t := lt_min (by linarith [hr 0]) (by norm_num)
  have ht1 : t < r 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hr 0])
  have ht2 : t ≤ 1/4 := min_le_right _ _
  have hp0 : project 0 = 0 := by simp [project]
  have hfix : dynamics (0 : Torus) = 0 := by simp [dynamics, cat]
  have hd : ∀ n : ℕ, dist ((dynamics^[n]) (project (0, eigenline stable t)))
      ((dynamics^[n]) (0 : Torus)) = stable ^ n * t := by
    intro n
    have hpos : 0 < stable ^ n * t := by positivity
    have hle : stable ^ n * t ≤ t := by
      have : stable ^ n ≤ 1 := pow_le_one₀ hs0.le (by linarith)
      nlinarith
    rw [Function.iterate_fixed hfix, ← (Function.Semiconj.iterate_right hcomm n) _, iter_weak,
      ← hp0, dist_proj, dist_zero_right, norm_weak, abs_of_pos hpos]
    rw [dist_zero_right, norm_weak, abs_of_pos hpos]; linarith
  have hmem : project (0, eigenline stable t) ∈
      {q | dist q 0 < r 0 ∧ hasNegativeRate q} := by
    refine ⟨?_, Or.inr ⟨Real.log stable, Real.log_neg hs0 (by linarith), ?_⟩⟩
    · have := hd 0
      simp only [Function.iterate_zero, id, pow_zero, one_mul] at this
      rw [this]; exact ht1
    · simp only [hd]
      have h2 : Tendsto (fun n : ℕ => Real.log stable + Real.log t / n) atTop
          (𝓝 (Real.log stable)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log t))
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [Real.log_mul (by positivity) ht0.ne', Real.log_pow]
      field_simp
  obtain ⟨τ, hτ⟩ := hsub hmem
  have := congrArg (fun p : Torus => ‖p.2.1‖) hτ
  simp only [project, eigenline, Prod.fst_zero] at this
  rw [key t (by rw [abs_of_pos ht0]; linarith)] at this
  simp at this
  linarith [abs_of_pos ht0]
end OMA.Helper

open OMA.S_mo_315285 in
theorem OMA.solution : type_of% @OMA.S_mo_315285.main := by
  refine ⟨isCompact_univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, OMA.Helper.hcomm, ?_, OMA.Helper.bij,
    OMA.Helper.conj_eq, ?_, OMA.Helper.no_r⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    induction c using QuotientAddGroup.induction_on
    induction d using QuotientAddGroup.induction_on
    exact ⟨((_, _), (_, _)), rfl⟩
  · have h : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
    exact (h.prodMap h).prodMap (h.prodMap h)
  · exact OMA.Helper.dist_proj
  · intro x y h z
    have : project (y - x) = 0 := by rw [← OMA.Helper.proj_sub, h, sub_self]
    have e : project (z + (y - x)) = project z + project (y - x) := by simp [project]
    rw [e, this, add_zero]
  · unfold dynamics cat
    fun_prop
  · unfold inverse invCat
    fun_prop
  · intro x
    simp only [inverse, dynamics, invCat, cat]
    ext <;> simp
  · intro x
    simp only [inverse, dynamics, invCat, cat]
    ext <;> simp
  · intro x; simp [project, inverse, invCat]
  · obtain ⟨h0, h1, -⟩ := OMA.Helper.s_bounds
    obtain ⟨h2, -, -⟩ := OMA.Helper.u_bounds
    refine ⟨by positivity, by nlinarith, by linarith, h2, by nlinarith⟩
