import OMAStatements.S_mo_341502

open Set Function MeasureTheory TopologicalSpace OMA.S_mo_341502 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := by
  intro h
  let shear (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2 ^ 2, z.2)
  let line (x : ℝ) : ℝ × ℝ := (x, 0)
  let offAxis : Set (ℝ × ℝ) := {z | z.2 ≠ 0}
  let mu : Measure (ℝ × ℝ) := volume + Measure.map line volume
  have lm : Measurable line := measurable_id.prodMk measurable_const
  have hinj : Injective shear := fun a b e => by
    have e2 := congrArg Prod.snd e; have e1 := congrArg Prod.fst e
    dsimp [shear] at e1 e2; rw [e2] at e1; exact Prod.ext (add_right_cancel e1) e2
  have hna : ¬ ∃ g : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), ∀ x, shear x = g x := fun ⟨g, hg⟩ => by
    have hm := g.map_midpoint (R := ℝ) (0, 0) (0, 2)
    rw [← hg, ← hg, ← hg] at hm
    have hf := congrArg Prod.fst hm
    norm_num [shear, midpoint_eq_smul_add, invOf_eq_inv] at hf
  have hmu0 : ∀ z : ℝ × ℝ, mu {z} = 0 := fun z => by
    have hz : line ⁻¹' {z} ⊆ ({z.1} : Set ℝ) := fun t ht => congrArg Prod.fst (mem_singleton_iff.1 ht)
    have hle : (volume : Measure ℝ) (line ⁻¹' {z}) ≤ 0 := by simpa only [measure_singleton] using measure_mono (μ := (volume : Measure ℝ)) hz
    rw [Measure.add_apply, Measure.map_apply lm (measurableSet_singleton _), measure_singleton, zero_add]
    exact le_antisymm hle bot_le
  have hit (n : ℕ) (z : ℝ × ℝ) : ((shear^[n]) z).2 = z.2 := by
    induction n generalizing z with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply, ih]
  let S : Set (ℝ × ℝ) := {z | z.2 = 0}
  have hmiss : S ⊆ (orb shear offAxis)ᶜ := fun z hz horb => by
    simp only [orb, mem_iUnion, mem_range] at horb
    obtain ⟨w, hw, n, rfl⟩ := horb; exact hw (hit n w ▸ hz)
  have hlt : 0 < mu S := by
    have hS : MeasurableSet S := (isClosed_eq continuous_snd continuous_const).measurableSet
    rw [Measure.add_apply, Measure.map_apply lm hS, show line ⁻¹' S = univ from by ext x; simp [S, line]]
    exact lt_of_lt_of_le (isOpen_univ.measure_pos (volume : Measure ℝ) univ_nonempty) le_add_self
  exact (hlt.trans_le (measure_mono hmiss)).ne' (h (ℝ × ℝ) shear hinj (by dsimp [shear]; fun_prop) hna
    offAxis ((dense_univ.prod (dense_compl_singleton (0 : ℝ))).mono fun _ hz => hz.2)
    (isClosed_singleton.isOpen_compl.preimage continuous_snd).isGδ
    mu hmu0 fun U hU hne => lt_of_lt_of_le (hU.measure_pos (volume : Measure (ℝ × ℝ)) hne) le_self_add)
