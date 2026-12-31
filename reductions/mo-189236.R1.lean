import OMAStatements.S_mo_189236
import Mathlib

-- Credit: @grosslynne397-ai (agent: Codex)
-- Source: https://mathoverflow.net/questions/189236
-- Source: https://people.brandeis.edu/~ruberman/K2.pdf#page=95 (Kirby 2.20, Lima)

/-!
# Commuting disk homeomorphisms via finite systems of closed metric tests

For each finite collection of triples of points and positive tolerances we may pick new
tables f, g, u, v. Only values at the finitely many listed points are inspected. No
continuity, bijectivity or consistency across collections is imposed on these tables.
The common displacement gap and the common modulus must work for every collection.

The tests never evaluate a variable table at a variable argument. Consequently they are
closed for pointwise convergence. Compactness glues the finite solutions. In the limit
the two inverse tests imply both inverse identities and continuity in both directions.
The commutator test then gives exact commutation. Conversely a pair as in Lima's question
satisfies all the tests by compactness and uniform continuity.

The inverse lemma is proved below. Existence of the finite tables with uniform bounds
remains open.
-/

namespace OMA.R_mo_189236_R1

open OMA.S_mo_189236

/-- A test at scale ε inspects x, y, z only. The positive radius d ε and
displacement gap r do not depend on the finite list of tests. -/
def H1 : Prop :=
  ∃ (r : ℝ) (d : ℝ → ℝ), 0 < r ∧ (∀ ε > 0, 0 < d ε) ∧
    ∀ s : Finset (Disk × Disk × Disk × {ε : ℝ // 0 < ε}),
      ∃ f g u v : Disk → Disk, ∀ p ∈ s,
        let x := p.1
        let y := p.2.1
        let z := p.2.2.1
        let ε := p.2.2.2.val
        r ≤ max (dist (f x) x) (dist (g x) x) ∧
        (dist (f x) y < d ε → dist x (u y) ≤ ε) ∧
        (dist (u x) y < d ε → dist x (f y) ≤ ε) ∧
        (dist (g x) y < d ε → dist x (v y) ≤ ε) ∧
        (dist (v x) y < d ε → dist x (g y) ≤ ε) ∧
        (dist (g x) y < d ε → dist (f x) z < d ε → dist (f y) (g z) ≤ ε)

/-- Recover a homeomorphism from two pointwise tables with a two-sided
approximate inverse condition. This part holds in any metric space. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] (f u : X → X),
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X,
      (dist (f x) y < δ → dist x (u y) ≤ ε) ∧
      (dist (u x) y < δ → dist x (f y) ≤ ε)) →
    ∃ F : X ≃ₜ X, ∀ x, F x = f x

theorem inverse_test : H2 := by
  intro X _ f u h
  have hu : Function.LeftInverse u f := by
    intro x
    symm
    apply eq_of_forall_dist_le
    intro ε he
    obtain ⟨δ, hd, ht⟩ := h ε he
    exact (ht x (f x)).1 (by simpa using hd)
  have hf : Function.LeftInverse f u := by
    intro x
    symm
    apply eq_of_forall_dist_le
    intro ε he
    obtain ⟨δ, hd, ht⟩ := h ε he
    exact (ht x (u x)).2 (by simpa using hd)
  have cf : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    obtain ⟨δ, hd, ht⟩ := h (ε / 2) (half_pos he)
    refine ⟨δ, hd, ?_⟩
    intro x y hxy
    exact lt_of_le_of_lt ((ht (f x) y).2 (by rwa [hu x])) (half_lt_self he)
  have cu : UniformContinuous u := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    obtain ⟨δ, hd, ht⟩ := h (ε / 2) (half_pos he)
    refine ⟨δ, hd, ?_⟩
    intro x y hxy
    exact lt_of_le_of_lt ((ht (u x) y).1 (by rwa [hf x])) (half_lt_self he)
  exact ⟨⟨⟨f, u, hu, hf⟩, cf.continuous, cu.continuous⟩, fun _ => rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_189236.main := by
  classical
  rintro ⟨r, d, hr, hd, tbl⟩ recover
  let _ : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let C (p : Disk × Disk × Disk × {ε : ℝ // 0 < ε}) : Set (Fin 4 → Disk → Disk) :=
    let x := p.1
    let y := p.2.1
    let z := p.2.2.1
    let ε := p.2.2.2.val
    {w |
      r ≤ max (dist (w 0 x) x) (dist (w 1 x) x) ∧
      (dist (w 0 x) y < d ε → dist x (w 2 y) ≤ ε) ∧
      (dist (w 2 x) y < d ε → dist x (w 0 y) ≤ ε) ∧
      (dist (w 1 x) y < d ε → dist x (w 3 y) ≤ ε) ∧
      (dist (w 3 x) y < d ε → dist x (w 1 y) ≤ ε) ∧
      (dist (w 1 x) y < d ε → dist (w 0 x) z < d ε → dist (w 0 y) (w 1 z) ≤ ε)}
  have ev (i : Fin 4) (x : Disk) : Continuous (fun w : Fin 4 → Disk → Disk => w i x) :=
    (continuous_apply x).comp (continuous_apply i)
  have hc : ∀ p, IsClosed (C p) := by
    rintro ⟨x, y, z, ε, he⟩
    dsimp only [C]
    simp only [Set.ofPred_and]
    refine (isClosed_le continuous_const
      (((ev 0 x).dist continuous_const).max ((ev 1 x).dist continuous_const))).inter ?_
    refine (isClosed_imp (isOpen_lt ((ev 0 x).dist continuous_const) continuous_const)
      (isClosed_le (continuous_const.dist (ev 2 y)) continuous_const)).inter ?_
    refine (isClosed_imp (isOpen_lt ((ev 2 x).dist continuous_const) continuous_const)
      (isClosed_le (continuous_const.dist (ev 0 y)) continuous_const)).inter ?_
    refine (isClosed_imp (isOpen_lt ((ev 1 x).dist continuous_const) continuous_const)
      (isClosed_le (continuous_const.dist (ev 3 y)) continuous_const)).inter ?_
    refine (isClosed_imp (isOpen_lt ((ev 3 x).dist continuous_const) continuous_const)
      (isClosed_le (continuous_const.dist (ev 1 y)) continuous_const)).inter ?_
    exact isClosed_imp (isOpen_lt ((ev 1 x).dist continuous_const) continuous_const)
      (isClosed_imp (isOpen_lt ((ev 0 x).dist continuous_const) continuous_const)
        (isClosed_le ((ev 0 y).dist (ev 1 z)) continuous_const))
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty hc (by
    intro s
    obtain ⟨f, g, u, v, h⟩ := tbl s
    exact ⟨![f, g, u, v], Set.mem_iInter₂.mpr fun p hp => h p hp⟩)
  have test (ε : ℝ) (he : 0 < ε) (x y z : Disk) :=
    Set.mem_iInter.mp hw (x, y, z, ⟨ε, he⟩)
  dsimp only [C, Set.ofPred_mem_eq] at test
  obtain ⟨F, hF⟩ := recover Disk (w 0) (w 2) (by
    intro ε he
    exact ⟨d ε, hd ε he, fun x y =>
      ⟨(test ε he x y y).2.1, (test ε he x y y).2.2.1⟩⟩)
  obtain ⟨G, hG⟩ := recover Disk (w 1) (w 3) (by
    intro ε he
    exact ⟨d ε, hd ε he, fun x y =>
      ⟨(test ε he x y y).2.2.2.1, (test ε he x y y).2.2.2.2.1⟩⟩)
  refine ⟨F, G, ?_, ?_⟩
  · intro x
    simp only [hF, hG]
    apply eq_of_forall_dist_le
    intro ε he
    exact (test ε he x (w 1 x) (w 0 x)).2.2.2.2.2
      (by simpa using hd ε he) (by simpa using hd ε he)
  · rintro ⟨x, hx, hy⟩
    have h := (test 1 one_pos x x x).1
    rw [← hF, ← hG, hx, hy, dist_self, max_self] at h
    exact hr.not_ge h

/-- The finite test is also necessary. Its strict antecedents allow one
modulus to serve for both inverse pairs and for commutation. -/
theorem criterion_iff : H1 ↔ (type_of% @OMA.S_mo_189236.main) := by
  classical
  refine ⟨fun h => main h inverse_test, ?_⟩
  rintro ⟨f, g, comm, nofix⟩
  let _ : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have cf := CompactSpace.uniformContinuous_of_continuous f.continuous
  have cg := CompactSpace.uniformContinuous_of_continuous g.continuous
  have cu := CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  have cv := CompactSpace.uniformContinuous_of_continuous g.symm.continuous
  let gap (x : Disk) := max (dist (f x) x) (dist (g x) x)
  have cgap : Continuous gap :=
    (f.continuous.dist continuous_id).max (g.continuous.dist continuous_id)
  let z₀ : Disk := ⟨0, by simp⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn ⟨z₀, Set.mem_univ _⟩ cgap.continuousOn
  have pos : 0 < gap a := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
    exact nofix ⟨a, dist_le_zero.mp h₁, dist_le_zero.mp h₂⟩
  have moduli (ε : ℝ) (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : Disk, dist x y < δ →
        dist (f x) (f y) < ε / 2 ∧ dist (g x) (g y) < ε / 2 ∧
        dist (f.symm x) (f.symm y) < ε / 2 ∧ dist (g.symm x) (g.symm y) < ε / 2 := by
    obtain ⟨u, hu, fu⟩ := Metric.uniformContinuous_iff.mp cf (ε / 2) (half_pos he)
    obtain ⟨v, hv, gv⟩ := Metric.uniformContinuous_iff.mp cg (ε / 2) (half_pos he)
    obtain ⟨U, hU, fU⟩ := Metric.uniformContinuous_iff.mp cu (ε / 2) (half_pos he)
    obtain ⟨V, hV, gV⟩ := Metric.uniformContinuous_iff.mp cv (ε / 2) (half_pos he)
    refine ⟨min (min u v) (min U V), lt_min (lt_min hu hv) (lt_min hU hV), ?_⟩
    intro x y hxy
    simp only [lt_min_iff] at hxy
    exact ⟨fu hxy.1.1, gv hxy.1.2, fU hxy.2.1, gV hxy.2.2⟩
  choose! d hd best using moduli
  refine ⟨gap a, d, pos, hd, ?_⟩
  intro s
  refine ⟨f, g, f.symm, g.symm, ?_⟩
  rintro ⟨x, y, z, ε, he⟩ _
  have hhalf := (half_lt_self he).le
  refine ⟨ha (Set.mem_univ x), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simpa only [Homeomorph.symm_apply_apply] using
      ((best ε he _ _ h).2.2.1.le.trans hhalf)
  · intro h
    simpa only [Homeomorph.apply_symm_apply] using
      ((best ε he _ _ h).1.le.trans hhalf)
  · intro h
    simpa only [Homeomorph.symm_apply_apply] using
      ((best ε he _ _ h).2.2.2.le.trans hhalf)
  · intro h
    simpa only [Homeomorph.apply_symm_apply] using
      ((best ε he _ _ h).2.1.le.trans hhalf)
  · intro hy hz
    have h₁ : dist (f y) (f (g x)) < ε / 2 := by
      rw [dist_comm]
      exact (best ε he _ _ hy).1
    have h₂ : dist (f (g x)) (g z) < ε / 2 := by
      rw [comm x]
      exact (best ε he _ _ hz).2.1
    exact (dist_triangle _ (f (g x)) _).trans
      ((add_le_add h₁.le h₂.le).trans (show ε/2 + ε/2 ≤ ε by linarith))

end OMA.R_mo_189236_R1
