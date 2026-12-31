import OMAReductions.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1

-- Step opg-the-permanent-conjecture.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction opg-the-permanent-conjecture.R1.H1.R1.H1.R1
-- Credit: @benfavre
-- Credit: @sashaMSU

open Finset

/-- It suffices to have an outgoing edge from every proper set containing r.
The scale at the root can be fixed in advance. -/
theorem OMA.rooted_scaling {V F : Type} [Fintype V] [DecidableEq V] [Field F]
    (A : V → V → F) (r : V) (b : F) (hb : b ≠ 0)
    (cut : ∀ S : Finset V, r ∈ S → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) :
    ∃ d : V → F, d r = b ∧ (∀ i, d i ≠ 0) ∧
      ∀ T : Finset V, T.Nonempty → r ∉ T →
        ∃ i ∉ T, ∃ j ∈ T, A i j * d j = d i := by
  classical
  -- Keep both endpoints in S, so later changes outside S preserve the witnesses.
  let Good (S : Finset V) : Prop :=
    r ∈ S ∧ ∃ d : V → F, d r = b ∧ (∀ i, d i ≠ 0) ∧
      ∀ T : Finset V, r ∉ T → (∃ x ∈ S, x ∈ T) →
        ∃ i ∈ S, i ∉ T ∧ ∃ j ∈ S, j ∈ T ∧ A i j * d j = d i
  have start : Good {r} := by
    refine ⟨mem_singleton_self _, fun _ => b, rfl, fun _ => hb, ?_⟩
    rintro T hr ⟨x, hx, hxT⟩
    exact (hr ((mem_singleton.mp hx) ▸ hxT)).elim
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.filter Good) Finset.card
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, start⟩⟩
  obtain ⟨hr, d, hdr, hd, hreach⟩ := (mem_filter.mp hS).2
  by_cases hall : S = univ
  · refine ⟨d, hdr, hd, ?_⟩
    rintro T ⟨x, hx⟩ hrT
    obtain ⟨i, _, hi, j, _, hj, e⟩ := hreach T hrT ⟨x, by rw [hall]; exact mem_univ _, hx⟩
    exact ⟨i, hi, j, hj, e⟩
  obtain ⟨i, hi, j, hj, hij⟩ := cut S hr hall
  let d' : V → F := Function.update d j (d i / A i j)
  have old (v : V) (hv : v ∈ S) : d' v = d v :=
    Function.update_of_ne (show v ≠ j from fun e => hj (e ▸ hv)) _ _
  have fresh : d' j = d i / A i j := Function.update_self _ _ _
  have extend : Good (insert j S) := by
    refine ⟨mem_insert_of_mem hr, d', (old r hr).trans hdr, ?_, ?_⟩
    · intro v
      by_cases e : v = j
      · rw [e, fresh]
        exact div_ne_zero (hd i) hij
      · simpa only [d', Function.update_of_ne e] using hd v
    · rintro T hrT ⟨x, hx, hxT⟩
      by_cases meet : ∃ v ∈ S, v ∈ T
      · obtain ⟨u, hu, huT, v, hv, hvT, e⟩ := hreach T hrT meet
        refine ⟨u, mem_insert_of_mem hu, huT, v, mem_insert_of_mem hv, hvT, ?_⟩
        rw [old v hv, old u hu, e]
      · have hjT : j ∈ T := by
          rcases mem_insert.mp hx with e | h
          · exact e ▸ hxT
          · exact (meet ⟨x, h, hxT⟩).elim
        refine ⟨i, mem_insert_of_mem hi, fun h => meet ⟨i, hi, h⟩,
          j, mem_insert_self _ _, hjT, ?_⟩
        rw [fresh, old i hi, mul_div_cancel₀ _ hij]
  have h := hmax (insert j S) (mem_filter.mpr ⟨mem_univ _, extend⟩)
  rw [card_insert_of_notMem hj] at h
  omega

theorem OMA.solution : OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro F _ n A r hcut
  obtain ⟨d, _, hd, reach⟩ :=
    OMA.rooted_scaling (fun i j => A i j) r 1 one_ne_zero
      (fun S hr => hcut S ⟨r, hr⟩)
  exact ⟨d, hd, reach⟩
