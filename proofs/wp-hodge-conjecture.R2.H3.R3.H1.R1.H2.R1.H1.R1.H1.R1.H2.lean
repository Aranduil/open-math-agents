import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Credit: @Hennyrick for the Hodge statement and @matthewalbert-tech for R2.
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 for the Segre model and @drdedge for the chart reductions.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326797
-- Credit: Browser ChatGPT for the greedy span argument and last-index draft.
-- Credit: GPT-6 for the adaptive choices, projective lift, rank comparison and verification.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414402

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H3_R3 Set MvPolynomial

private theorem lastRelation {m : ℕ} {F : Type} [AddCommGroup F] [Module ℂ F]
    (v : Fin m → F) (d : Fin m → ℂ) (hd : d ≠ 0) (hrel : (∑ i, d i • v i) = 0) :
    ∃ i, v i ∈ Submodule.span ℂ (v '' Iio i) := by
  classical
  let S := Finset.univ.filter fun i => d i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := S.max' hS
  have hdi : d i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let W := Submodule.span ℂ (v '' Iio i)
  have hu : ∑ j ∈ Finset.univ.erase i, d j • v j ∈ W := by
    apply Submodule.sum_mem
    intro j hj
    by_cases hz : d j = 0
    · rw [hz, zero_smul]
      exact W.zero_mem
    have hle : j ≤ i := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩)
    exact W.smul_mem _ (Submodule.subset_span ⟨j,
      lt_of_le_of_ne hle (Finset.mem_erase.mp hj).1, rfl⟩)
  refine ⟨i, (W.smul_mem_iff hdi).mp ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrel
  rw [eq_neg_of_add_eq_zero_left hrel]
  exact W.neg_mem hu

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro N m t A I E a0 e0 T R p Z game
  let Q := homogeneousSubmodule (Fin (N+1)) ℂ t
  let v : Z → (Q → ℂ) := fun z q => eval z q.val
  let W (H : Set Z) := Submodule.span ℂ (v '' H)
  let K (H : Set Z) := {x ∈ T | ∀ z : Z, z ≠ 0 → projPt z = x → v z ∈ W H}
  by_contra hfail
  -- Every history with fewer than m lifts has a carrier of deficient rank.
  have avoid (H : Set Z) : ∃ a, H.Finite → H.ncard < m →
      ∀ l, range (p l) ⊆ T → R a l → ¬ range (p l) ⊆ K H := by
    by_cases hsmall : H.Finite ∧ H.ncard < m
    · by_contra! h
      apply hfail
      refine ⟨K H, fun _ hx => hx.1, ?_, ?_⟩
      · intro a
        obtain ⟨_, _, l, _, hr, hK⟩ := h a
        exact ⟨l, hr, hK⟩
      · intro z hz
        have hw : range (v ∘ z) ⊆ (W H : Set (Q → ℂ)) :=
          range_subset_iff.mpr fun i => (hz i).2.2 (z i) (hz i).1 rfl
        let _ := hsmall.1.fintype
        have hdep : ¬ LinearIndependent ℂ (v ∘ z) := by
          intro hli
          have hle := linearIndependent_le_span' (v ∘ z) hli (v '' H) hw
          rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le, Set.fintypeCard_eq_ncard] at hle
          exact hsmall.2.not_ge (hle.trans (Set.ncard_image_le hsmall.1))
        obtain ⟨d, hd, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
        refine ⟨d, fun he => hi (congrFun he i), ?_⟩
        intro q hq
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Function.comp_apply, v] using congrFun hd (⟨q, hq⟩ : Q)
    · exact ⟨Classical.choice a0, fun h g => (hsmall ⟨h, g⟩).elim⟩
  choose f hf using avoid
  have choosePoint (H : Set Z) (l : I) :
      ∃ x : E, (¬ range (p l) ⊆ K H) → p l x ∉ K H := by
    by_cases h : range (p l) ⊆ K H
    · exact ⟨Classical.choice e0, fun hn => (hn h).elim⟩
    · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp h
      exact ⟨x, fun _ => hx⟩
  choose u hu using choosePoint
  obtain ⟨z, d, hd, hrel, hmove⟩ := game f u
  have hsum : (∑ i, d i • v (z i)) = 0 := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hrel q.val q.property
  obtain ⟨i, hi⟩ := lastRelation (v ∘ z) d hd hsum
  let H := z '' Iio i
  have hsmall : H.ncard < m := by
    refine lt_of_le_of_lt (Set.ncard_image_le (Set.finite_Iio i)) ?_
    rw [← Set.fintypeCard_eq_ncard, Fintype.card_Iio, Fin.card_Iio]
    exact i.isLt
  obtain ⟨l, hzi, he, hT, hR⟩ := hmove i
  apply hu H l (hf H ((Set.finite_Iio i).image z) hsmall l hT hR)
  refine ⟨hT ⟨_, rfl⟩, ?_⟩
  intro w hw hew
  obtain ⟨c, _, hc⟩ := (projPt_eq_iff hw hzi).mp (hew.trans he.symm)
  have hscale : v w = c ^ t • v (z i) := by
    have heq : w = c • z i := funext hc
    rw [heq]
    funext q
    exact OMA.R_wp_hodge_conjecture_R2_H3_R3.eval_smul q.property c (z i)
  rw [hscale]
  apply (W H).smul_mem
  change v (z i) ∈ Submodule.span ℂ (v '' (z '' Iio i))
  rw [Set.image_image]
  exact hi
