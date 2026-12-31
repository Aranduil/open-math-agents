import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2

-- Reduction neural-code-max-closed-dimension-grows.R1.H1.R2.H2.R1 of step neural-code-max-closed-dimension-grows.R1.H1.R2.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H2_R1
-- Source: Jeffs, arXiv:2111.01010, Conjecture 6.2, closed case.
-- Related: @iKzN, reduction #403950 for the complementary alphabet sizes.
-- Here we use four cofacets of a single set to replace six words.
-- There are two finite problems on just one level of family sizes each.
-- A computer-assisted proof and reproducible enumeration accompany this reduction.
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/results/four-cofacets-20261229-2117/research/four-cofacets

open Finset

/-- At W+2 words at most W−m can have a private deletion. -/
def H1 : Prop :=
  ∀ (m : ℕ), m = 6 ∨ m = 7 → ∀ F : Finset (Finset (Fin (m+1))),
    let W := m.choose (m/2)
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) →
    F.card = W + 2 →
    (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card ≤ W - m

/-- At W+1 words, many private deletions force four usable cofacets.
All six pair intersections are words. -/
def H2 : Prop :=
  ∀ (m : ℕ), m = 6 ∨ m = 7 → ∀ F : Finset (Finset (Fin (m+1))),
    let W := m.choose (m/2)
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) →
    F.card = W + 1 →
    W - m < (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card →
    ∃ S I : Finset (Fin (m+1)), I ⊆ S ∧ I.card = 4 ∧
      (∀ P ∈ I.powersetCard 2, S \ P ∈ F) ∧
      ∀ i ∈ I, ∀ M ∈ F, ∃ N ∈ F, M ∩ S.erase i ⊆ N ∧ N ⊆ S.erase i

/-- Private deletions persist in subfamilies containing the marked word. -/
lemma trim {n W m : ℕ} (F : Finset (Finset (Fin n)))
    (big : W + 2 ≤ F.card)
    (many : W - m < (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ G ⊆ F, G.card = W + 2 ∧
      W - m < (G.filter fun M => ∃ i ∈ M, ∀ N ∈ G, M.erase i ⊆ N → N = M).card := by
  obtain ⟨J,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  obtain ⟨G,jg,gf,cg⟩ :=
    exists_subsuperset_card_eq (sub.trans (filter_subset _ _)) (by omega) big
  refine ⟨G,gf,cg,lt_of_lt_of_le (show W-m < J.card by omega) (card_le_card ?_)⟩
  intro M hm
  obtain ⟨_,i,hi,only⟩ := mem_filter.mp (sub hm)
  exact mem_filter.mpr ⟨jg hm,i,hi,fun N hn => only N (gf hn)⟩

lemma cofacets {n w : ℕ} (F : Finset (Finset (Fin n))) (S I : Finset (Fin n))
    (sub : I ⊆ S) (size : I.card = 4) (bound : F.card ≤ w + 2)
    (pairs : ∀ P ∈ I.powersetCard 2, S \ P ∈ F)
    (ext : ∀ i ∈ I, ∀ M ∈ F, ∃ N ∈ F, M ∩ S.erase i ⊆ N ∧ N ⊆ S.erase i) :
    ∃ T : Fin w → Finset (Fin n),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N := by
  let D := (I.powersetCard 2).image fun P => S \ P
  have df : D ⊆ F := by
    intro M h
    obtain ⟨P,hP,rfl⟩ := mem_image.mp h
    exact pairs P hP
  have cd : D.card = 6 := by
    unfold D
    rw [card_image_of_injOn, card_powersetCard, size]
    · decide
    intro P hp Q hq eq
    exact (Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hp).1.trans sub)).symm.trans
      ((congrArg (fun R => S \ R) eq).trans
        (Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hq).1.trans sub)))
  let V := (F \ D) ∪ I.image S.erase
  have cv : V.card ≤ w := by
    have cu := card_union_le (F \ D) (I.image S.erase)
    rw [card_sdiff_of_subset df] at cu
    have ci : (I.image S.erase).card ≤ I.card := card_image_le
    have := card_le_card df
    unfold V
    omega
  let T (j : Fin w) : Finset (Fin n) :=
    if h : j.val < V.card then (V.equivFin.symm ⟨j.val,h⟩).val else univ
  have listed (A) (ha : A ∈ V) : ∃ j, T j = A := by
    let a : V := ⟨A,ha⟩
    let k := V.equivFin a
    refine ⟨⟨k.val,lt_of_lt_of_le k.isLt cv⟩,?_⟩
    change (if h : k.val < V.card then (V.equivFin.symm ⟨k.val,h⟩).val else univ) = A
    rw [dif_pos k.isLt]
    exact congrArg Subtype.val (V.equivFin.symm_apply_apply a)
  have valid (j) (M) (hm : M ∈ F) : ∃ N ∈ F, M ∩ T j ⊆ N ∧ N ⊆ T j := by
    unfold T
    split
    · rename_i h
      rcases mem_union.mp (V.equivFin.symm ⟨j.val,h⟩).property with hF|hI
      · exact ⟨_,(mem_sdiff.mp hF).1,inter_subset_right,Subset.rfl⟩
      obtain ⟨i,hi,e⟩ := mem_image.mp hI
      rw [← e]
      exact ext i hi M hm
    exact ⟨M,hm,inter_subset_left,subset_univ _⟩
  refine ⟨T,?_,?_⟩
  · intro M hm i hi
    by_cases hd : M ∈ D
    · obtain ⟨P,hP,rfl⟩ := mem_image.mp hd
      have hps := (mem_powersetCard.mp hP).1
      obtain ⟨x,hx,avoid⟩ : ∃ x ∈ P, i ∉ S.erase x := by
        by_cases ins : i ∈ S
        · exact ⟨i,Classical.byContradiction fun h => hi (mem_sdiff.mpr ⟨ins,h⟩),notMem_erase _ _⟩
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by rw [(mem_powersetCard.mp hP).2]; decide)
        exact ⟨x,hx,fun h => ins (mem_erase.mp h).2⟩
      obtain ⟨j,hj⟩ := listed _ (mem_union_right _ (mem_image_of_mem S.erase (hps hx)))
      refine ⟨j,?_,by rw [hj]; exact avoid⟩
      rw [hj]
      intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ hx),(mem_sdiff.mp hy).1⟩
    obtain ⟨j,hj⟩ := listed M (mem_union_left _ (mem_sdiff.mpr ⟨hm,hd⟩))
    exact ⟨j,hj.ge,hj.symm ▸ hi⟩
  intro M hm j i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sm,nt⟩ := valid j M hm
    exact ⟨N,hn,sm,fun h => hi (mem_inter.mpr ⟨im,nt h⟩)⟩
  exact ⟨M,hm,inter_subset_left,im⟩

theorem main : H1 → H2 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.H2 := by
  intro count shape m hm C _ _ _ F maxF many no
  exfalso
  apply no
  have ac : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) := by
    intro A ha B hb ne ab
    exact ne (Finset.Subset.antisymm ab (((maxF _).mp ha).2 ((maxF _).mp hb).1 ab))
  let W := m.choose (m/2)
  let B := F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M
  change W < F.card at many
  by_cases few : B.card ≤ W-m
  · left
    have room : m + 4 ≤ W :=
      OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.room m (by omega)
    obtain ⟨H,hs,hn,hc,contain⟩ :
        ∃ H ⊆ F, H.Nonempty ∧ H.card ≤ W-m ∧ B ⊆ H := by
      by_cases ne : B.Nonempty
      · exact ⟨_,filter_subset _ _,ne,few,Subset.rfl⟩
      obtain ⟨M,hm'⟩ := card_pos.mp (by omega : 0 < F.card)
      exact ⟨{M},singleton_subset_iff.mpr hm',singleton_nonempty _,by rw [card_singleton]; omega,
        fun N h => (ne ⟨N,h⟩).elim⟩
    refine ⟨H,hs,hn,hc,?_⟩
    intro M hM out i im
    by_contra! h
    apply out
    apply contain
    refine mem_filter.mpr ⟨hM,i,im,?_⟩
    intro N hN subN
    by_contra diff
    have ino := h N hN subN
    apply ac hM hN (Ne.symm diff)
    intro k hk
    by_cases ki : k = i
    · exact ki.symm ▸ ino
    exact subN (mem_erase.mpr ⟨ki,hk⟩)
  right
  have lower : W-m < B.card := lt_of_not_ge few
  have exactSize : F.card = W+1 := by
    by_contra h
    obtain ⟨G,gf,cg,lg⟩ := trim F (by omega : W+2 ≤ F.card) lower
    exact lg.not_ge (count m hm G
      (fun _ hx _ hy hxy => ac (gf hx) (gf hy) hxy) cg)
  obtain ⟨S,I,sub,size,pairs,ext⟩ := shape m hm F ac exactSize lower
  exact cofacets F S I sub size (by change F.card ≤ W+2; omega) pairs ext

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H2_R1
