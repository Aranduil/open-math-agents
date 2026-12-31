import OMAStatements.S_mo_332456

/-
Disproof of mo-332456 (continuity of the argmin map). The instance is n = 2, m = 1,
g x = (x 0 - 1)^2 + (x 1)^2, A p = [-p^2, 1], b p = 1, box [0,1]^2.
The constraint -p^2 x0 + x1 = 1 with x1 <= 1 and x0 >= 0 forces x1 = 1 and p^2 x0 = 0:
the feasible set is the single point (0,1) for p <> 0 and the segment [0,1] x {1} for p = 0,
where the minimiser of g is (1,1). So the argmin map jumps at p = 0.
-/

-- Source: https://mathoverflow.net/questions/332456
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/77c18525a9709b885d046ae5429f7a2ff5dcd7fd/proofs/mo-332456.lean
open OMA.S_mo_332456 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332456.main) := by
  intro claim
  let g0 (x : Fin 2 → ℝ) := (x 0 - 1) ^ 2 + (x 1) ^ 2
  let A0 (p : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![-p ^ 2, 1]
  let s0 (p : ℝ) : Fin 2 → ℝ := if p = 0 then ![1, 1] else ![0, 1]
  have strict : StrictConvexOn ℝ Set.univ g0 := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hne : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      by_contra! h
      apply hxy
      exact funext (Fin.forall_fin_two.2 (by
        constructor <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]))
    have key : a • g0 x + (1 - a) • g0 y - g0 (a • x + (1 - a) • y) =
        a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      simp only [g0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    apply sub_pos.mp
    rw [key]
    exact mul_pos (mul_pos ha hb) hne
  have rank (p : ℝ) : (A0 p).rank = 1 := by
    have hsurj : Function.Surjective (A0 p).mulVecLin := by
      intro v
      refine ⟨![0, v 0], ?_⟩
      funext i
      fin_cases i
      simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    simp
  have entries : ∀ i j, ContDiff ℝ 1 fun p => A0 p i j := by
    intro i j
    fin_cases i
    fin_cases j <;> simp [A0] <;> fun_prop
  let F (p : ℝ) := feasibleSet (A0 p) (fun _ => 1) 0 1
  have mem (p : ℝ) (x : Fin 2 → ℝ) : x ∈ F p ↔
      -p^2 * x 0 + x 1 = 1 ∧ (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ (x 0 ≤ 1 ∧ x 1 ≤ 1) := by
    simp [F, feasibleSet, A0, funext_iff, Pi.le_def, Fin.forall_fin_two,
      dotProduct, Fin.sum_univ_two]
  have sol (p : ℝ) : s0 p ∈ F p ∧ IsMinOn g0 (F p) (s0 p) := by
    constructor
    · rw [mem]
      by_cases hp : p = 0 <;> simp [s0, hp]
    rw [isMinOn_iff]
    intro x hx
    obtain ⟨eq, ⟨hx0, -⟩, -, hx1⟩ := (mem p x).mp hx
    -- The box forces the same second coordinate at every parameter.
    have prod : p^2 * x 0 = 0 := by nlinarith [mul_nonneg (sq_nonneg p) hx0]
    have hy : x 1 = 1 := by linarith
    by_cases hp : p = 0
    · simp [s0, g0, hp, hy]
      nlinarith [sq_nonneg (x 0 - 1)]
    · have hz := (mul_eq_zero.mp prod).resolve_left (pow_ne_zero _ hp)
      simp [s0, g0, hp, hy, hz]
  have hc := claim 2 1 g0 A0 (fun _ _ => 1) 0 1 s0
    ⟨strict, by unfold g0; fun_prop⟩ rank ⟨entries, fun _ => contDiff_const⟩
    (fun p => ⟨_, (sol p).1⟩) sol
  have h0 : Continuous fun p => s0 p 0 := (continuous_apply 0).comp hc
  have h1 : Tendsto (fun p => s0 p 0) (𝓝[≠] (0 : ℝ)) (𝓝 (s0 0 0)) :=
    (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p => s0 p 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [s0, show p ≠ 0 from hp]
  simpa [s0] using tendsto_nhds_unique h1 h2
