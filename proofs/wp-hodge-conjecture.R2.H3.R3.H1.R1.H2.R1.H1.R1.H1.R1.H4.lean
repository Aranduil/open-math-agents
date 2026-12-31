import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H1.R1.H4
-- Credit: @charlesbreeze
-- Credit: @Hennyrick for the Hodge statement and @matthewalbert-tech for R2.
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 for the Segre model and @drdedge for the chart reductions.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326797
-- Credit: Browser ChatGPT for a projection approach. GPT-6 for the quotient proof and verification.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414402

open OMA.S_wp_hodge_conjecture Set

private theorem liftChart {M : Type} [AddCommGroup M] [Module ℚ M]
    (U W : Submodule ℚ M) :
    ∃ P : M →ₗ[ℚ] M, (∀ x ∈ U, P x = 0) ∧
      ∀ x ∈ W, P x - x ∈ U ⊓ W := by
  -- Split the quotient map on the second chart and extend the section.
  let q := U.mkQ.comp W.subtype
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨e, he⟩ := s.exists_extend
  refine ⟨W.subtype.comp (e.comp U.mkQ), ?_, ?_⟩
  · intro x hx
    have hq : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    simp [hq]
  · intro x hx
    let w : W := ⟨x, hx⟩
    have he' : e (U.mkQ x) = s (q.rangeRestrict w) := LinearMap.congr_fun he (q.rangeRestrict w)
    have hq : q (e (U.mkQ x)) = U.mkQ x := by
      rw [he']
      exact congrArg Subtype.val (LinearMap.congr_fun hs (q.rangeRestrict w))
    exact ⟨(Submodule.Quotient.eq U).mp hq, W.sub_mem (e (U.mkQ x)).property hx⟩

private def localChains {N : ℕ} (k : ℕ) (S : Set (HSpace N)) :
    Submodule ℚ (Chain k (HSpace N)) :=
  Finsupp.supported ℚ ℚ {s : Simplex k (HSpace N) | range s ⊆ S}

private theorem insideChart {N k : ℕ} {S : Set (HSpace N)}
    {c : Chain k (HSpace N)} (h : c ∈ localChains k S) : ChainIn S c := by
  intro s hs t
  have hr : range s ⊆ S := (Finsupp.mem_supported ℚ c).mp h (Finsupp.mem_support_iff.mpr hs)
  exact hr ⟨t, rfl⟩

private theorem boundaryChart {N k : ℕ} {S : Set (HSpace N)}
    {c : Chain (k+1) (HSpace N)} (h : c ∈ localChains (k+1) S) :
    boundary k c ∈ localChains k S := by
  rw [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro s hs
  have hr : range s ⊆ S := (Finsupp.mem_supported ℚ c).mp h hs
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Finsupp.single_mem_supported
  rintro _ ⟨t, rfl⟩
  unfold simplexFace
  exact hr ⟨_, rfl⟩

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro N r V D G h
  let B := fun i => (localChains (r+2) (V i)).map (boundary (r+1))
  obtain ⟨P, hz, hdiff⟩ := liftChart (B 0) (B 1)
  obtain ⟨l, s, hs, bad⟩ := h (G.comp P)
  let w := boundary (r+1) (Finsupp.single s 1)
  have hw : w ∈ B l := ⟨_, Finsupp.single_mem_supported ℚ 1 hs, rfl⟩
  change ¬ ∃ v, ChainIn D v ∧ boundary 1 v = G (P w) - if l = 0 then 0 else G w at bad
  by_cases hl : l = 0
  · rw [hl] at hw
    rw [if_pos hl, hz _ hw, map_zero, sub_zero] at bad
    exact (bad ⟨0, fun u hu => (hu rfl).elim, map_zero _⟩).elim
  · have hl' : l = 1 := by omega
    rw [hl'] at hw
    rw [if_neg hl, ← map_sub] at bad
    have hx := hdiff w hw
    obtain ⟨c₀, hc₀, h₀⟩ := hx.1
    obtain ⟨c₁, hc₁, h₁⟩ := hx.2
    refine ⟨P w - w, ?_, ?_, bad⟩
    · have hv₀ := insideChart (boundaryChart hc₀)
      have hv₁ := insideChart (boundaryChart hc₁)
      rw [h₀] at hv₀
      rw [h₁] at hv₁
      exact fun u hu t => ⟨hv₀ u hu t, hv₁ u hu t⟩
    · intro i
      fin_cases i
      · exact ⟨c₀, insideChart hc₀, h₀⟩
      · exact ⟨c₁, insideChart hc₁, h₁⟩
