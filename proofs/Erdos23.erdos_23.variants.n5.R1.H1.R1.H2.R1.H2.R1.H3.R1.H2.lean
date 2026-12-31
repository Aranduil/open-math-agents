import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

/- Proof of H2 for Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2_R1.H3.R1 -/

namespace H2Proof

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

lemma internal_twice (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) :
    ∃ d : ℕ, (∑ x ∈ S, (F.neighborFinset x ∩ S).card) = 2 * d := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert z S hz ih =>
    obtain ⟨d, hd⟩ := ih
    have same : F.neighborFinset z ∩ insert z S = F.neighborFinset z ∩ S := by
      ext w
      by_cases hw : w = z
      · subst w; simp [F.notMem_neighborFinset_self z]
      · simp
    refine ⟨(F.neighborFinset z ∩ S).card + d, ?_⟩
    rw [sum_insert hz, same, sum_flip F S (insert z S), sum_insert hz, hd]
    omega

lemma cut_internal (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (S : Finset (Fin 23)) :
    40 ≤ (∑ x ∈ S, (F.neighborFinset x ∩ S).card) +
      (∑ x ∈ Sᶜ, (F.neighborFinset x ∩ Sᶜ).card) := by
  have hS := bad S
  have split (T : Finset (Fin 23)) :
      (∑ x ∈ T, (F.neighborFinset x ∩ T).card) + (∑ x ∈ T, (F.neighborFinset x ∩ Tᶜ).card) =
      ∑ x ∈ T, F.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.sdiff_eq_inter_compl (F.neighborFinset x) T, card_inter_add_card_sdiff,
      card_neighborFinset_eq_degree]
  have h1 := split S
  have h2 := split Sᶜ
  rw [compl_compl, sum_flip F Sᶜ S] at h2
  have tot := sum_add_sum_compl S (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at tot
  omega

/- Unified cut inequality for disjoint independent U, V with R = (U ∪ V)ᶜ:
   Move B ⊆ V and independent T ⊆ R (with no edges between B and T) to U's side. -/
lemma cut_move_BT (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (U V : Finset (Fin 23)) (dis : Disjoint U V)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (B : Finset (Fin 23)) (hBV : B ⊆ V)
    (T : Finset (Fin 23)) (hTR : T ⊆ (U ∪ V)ᶜ)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y)
    (noBT : ∀ v ∈ B, ∀ x ∈ T, ¬ F.Adj v x) :
    40 + 2 * (∑ x ∈ T, (F.neighborFinset x ∩ V).card) +
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ (U ∪ V)ᶜ).card) ≤
      2 * (∑ v ∈ B, (F.neighborFinset v ∩ U).card) +
      2 * (∑ v ∈ V \ B, (F.neighborFinset v ∩ (U ∪ V)ᶜ).card) +
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ U).card) +
      ∑ x ∈ (U ∪ V)ᶜ, (F.neighborFinset x ∩ (U ∪ V)ᶜ).card := by
  let R := (U ∪ V)ᶜ
  let S := U ∪ B ∪ T
  have disUB : Disjoint U B := dis.mono_right hBV
  have disUT : Disjoint U T :=
    disjoint_left.mpr fun _ hu ht => mem_compl.mp (hTR ht) (mem_union_left V hu)
  have disBT : Disjoint B T :=
    disjoint_left.mpr fun _ hb ht => mem_compl.mp (hTR ht) (mem_union_right U (hBV hb))
  have disVT : Disjoint V T :=
    disjoint_left.mpr fun _ hv ht => mem_compl.mp (hTR ht) (mem_union_right U hv)
  have disUBT : Disjoint (U ∪ B) T := disjoint_union_left.mpr ⟨disUT, disBT⟩
  have hSc : Sᶜ = (V \ B) ∪ (R \ T) := by
    ext x
    simp only [S, R, mem_compl, mem_union, mem_sdiff, not_or]
    constructor
    · rintro ⟨⟨nxU, nxB⟩, nxT⟩
      by_cases hxV : x ∈ V
      · exact Or.inl ⟨hxV, nxB⟩
      · exact Or.inr ⟨⟨nxU, hxV⟩, nxT⟩
    · rintro (⟨hxV, nxB⟩ | ⟨⟨nxU, nxV⟩, nxT⟩)
      · exact ⟨⟨fun hxU => disjoint_left.mp dis hxU hxV, nxB⟩,
          fun hxT => disjoint_left.mp disVT hxV hxT⟩
      · exact ⟨⟨nxU, fun hxB => nxV (hBV hxB)⟩, nxT⟩
  have disVB_RT : Disjoint (V \ B) (R \ T) :=
    disjoint_left.mpr fun _ h1 h2 =>
      mem_compl.mp (mem_sdiff.mp h2).1 (mem_union_right U (mem_sdiff.mp h1).1)
  have int_S : (∑ x ∈ S, (F.neighborFinset x ∩ S).card) =
      2 * (∑ v ∈ B, (F.neighborFinset v ∩ U).card) +
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ U).card) := by
    have eq1 : (∑ x ∈ S, (F.neighborFinset x ∩ S).card) =
        (∑ x ∈ U, (F.neighborFinset x ∩ S).card) + (∑ x ∈ B, (F.neighborFinset x ∩ S).card) +
        (∑ x ∈ T, (F.neighborFinset x ∩ S).card) := by
      dsimp only [S]
      rw [sum_union disUBT, sum_union disUB]
    have hU : (∑ x ∈ U, (F.neighborFinset x ∩ S).card) =
        (∑ v ∈ B, (F.neighborFinset v ∩ U).card) + (∑ x ∈ T, (F.neighborFinset x ∩ U).card) := by
      rw [← sum_flip F U B, ← sum_flip F U T, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have eqS : F.neighborFinset x ∩ S = (F.neighborFinset x ∩ B) ∪ (F.neighborFinset x ∩ T) := by
        ext y
        simp only [S, mem_inter, mem_union, mem_neighborFinset]
        constructor
        · rintro ⟨xy, (hyU | hyB) | hyT⟩
          · exact (ui x hx y hyU xy).elim
          · exact Or.inl ⟨xy, hyB⟩
          · exact Or.inr ⟨xy, hyT⟩
        · rintro (⟨xy, hyB⟩ | ⟨xy, hyT⟩)
          · exact ⟨xy, Or.inl (Or.inr hyB)⟩
          · exact ⟨xy, Or.inr hyT⟩
      rw [eqS, card_union_of_disjoint (disBT.mono inter_subset_right inter_subset_right)]
    have hB : (∑ v ∈ B, (F.neighborFinset v ∩ S).card) =
        ∑ v ∈ B, (F.neighborFinset v ∩ U).card := by
      refine sum_congr rfl fun v hv => congrArg card ?_
      ext y
      simp only [S, mem_inter, mem_union, mem_neighborFinset]
      constructor
      · rintro ⟨vy, (hyU | hyB) | hyT⟩
        · exact ⟨vy, hyU⟩
        · exact (vi v (hBV hv) y (hBV hyB) vy).elim
        · exact (noBT v hv y hyT vy).elim
      · rintro ⟨vy, hyU⟩
        exact ⟨vy, Or.inl (Or.inl hyU)⟩
    have hT : (∑ x ∈ T, (F.neighborFinset x ∩ S).card) =
        ∑ x ∈ T, (F.neighborFinset x ∩ U).card := by
      refine sum_congr rfl fun x hx => congrArg card ?_
      ext y
      simp only [S, mem_inter, mem_union, mem_neighborFinset]
      constructor
      · rintro ⟨xy, (hyU | hyB) | hyT⟩
        · exact ⟨xy, hyU⟩
        · exact (noBT y hyB x hx xy.symm).elim
        · exact (ti x hx y hyT xy).elim
      · rintro ⟨xy, hyU⟩
        exact ⟨xy, Or.inl (Or.inl hyU)⟩
    omega
  have int_Sc : (∑ x ∈ Sᶜ, (F.neighborFinset x ∩ Sᶜ).card) =
      2 * (∑ v ∈ V \ B, (F.neighborFinset v ∩ (R \ T)).card) +
      ∑ x ∈ R \ T, (F.neighborFinset x ∩ (R \ T)).card := by
    rw [hSc, sum_union disVB_RT]
    have hVB : (∑ v ∈ V \ B, (F.neighborFinset v ∩ ((V \ B) ∪ (R \ T))).card) =
        ∑ v ∈ V \ B, (F.neighborFinset v ∩ (R \ T)).card := by
      refine sum_congr rfl fun v hv => congrArg card ?_
      ext y
      simp only [mem_inter, mem_union, mem_neighborFinset]
      constructor
      · rintro ⟨vy, hyVB | hyRT⟩
        · exact (vi v (mem_sdiff.mp hv).1 y (mem_sdiff.mp hyVB).1 vy).elim
        · exact ⟨vy, hyRT⟩
      · rintro ⟨vy, hyRT⟩
        exact ⟨vy, Or.inr hyRT⟩
    have hRT : (∑ x ∈ R \ T, (F.neighborFinset x ∩ ((V \ B) ∪ (R \ T))).card) =
        (∑ v ∈ V \ B, (F.neighborFinset v ∩ (R \ T)).card) +
        ∑ x ∈ R \ T, (F.neighborFinset x ∩ (R \ T)).card := by
      rw [← sum_flip F (R \ T) (V \ B), ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [inter_union_distrib_left,
        card_union_of_disjoint (disVB_RT.mono inter_subset_right inter_subset_right)]
    omega
  have split_VB : (∑ v ∈ V \ B, (F.neighborFinset v ∩ (R \ T)).card) +
      (∑ x ∈ T, (F.neighborFinset x ∩ V).card) = ∑ v ∈ V \ B, (F.neighborFinset v ∩ R).card := by
    have hTVB : (∑ x ∈ T, (F.neighborFinset x ∩ V).card) =
        ∑ v ∈ V \ B, (F.neighborFinset v ∩ T).card := by
      rw [← sum_flip F T (V \ B)]
      refine sum_congr rfl fun x hx => congrArg card ?_
      ext v
      simp only [mem_inter, mem_sdiff, mem_neighborFinset]
      exact ⟨fun ⟨xv, hvV⟩ => ⟨xv, hvV, fun hvB => noBT v hvB x hx xv.symm⟩,
        fun ⟨xv, hvV, _⟩ => ⟨xv, hvV⟩⟩
    rw [hTVB, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_union_of_disjoint
      (disjoint_sdiff_self_left.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, sdiff_union_of_subset hTR]
  have split_RT : (∑ x ∈ R \ T, (F.neighborFinset x ∩ (R \ T)).card) +
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ R).card) =
      ∑ x ∈ R, (F.neighborFinset x ∩ R).card := by
    have hTR_flip : (∑ x ∈ R \ T, (F.neighborFinset x ∩ T).card) =
        ∑ x ∈ T, (F.neighborFinset x ∩ R).card := by
      rw [sum_flip F (R \ T) T]
      refine sum_congr rfl fun x hx => congrArg card ?_
      ext y
      simp only [mem_inter, mem_sdiff, mem_neighborFinset]
      exact ⟨fun ⟨xy, hyR, _⟩ => ⟨xy, hyR⟩,
        fun ⟨xy, hyR⟩ => ⟨xy, hyR, fun hyT => ti x hx y hyT xy⟩⟩
    have h1 : (∑ x ∈ R \ T, (F.neighborFinset x ∩ (R \ T)).card) +
        (∑ x ∈ R \ T, (F.neighborFinset x ∩ T).card) =
        ∑ x ∈ R \ T, (F.neighborFinset x ∩ R).card := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← card_union_of_disjoint
        (disjoint_sdiff_self_left.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, sdiff_union_of_subset hTR]
    have h2 := sum_sdiff (show T ⊆ R from hTR) (f := fun x => (F.neighborFinset x ∩ R).card)
    omega
  have hc := cut_internal F bad S
  change 40 + 2 * (∑ x ∈ T, (F.neighborFinset x ∩ V).card) +
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ R).card) ≤
      2 * (∑ v ∈ B, (F.neighborFinset v ∩ U).card) +
      2 * (∑ v ∈ V \ B, (F.neighborFinset v ∩ R).card) +
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ U).card) +
      ∑ x ∈ R, (F.neighborFinset x ∩ R).card
  omega

/- Greedy cut on V: 40 <= 2 * sum_{v in V} min(d_U(v), d_R(v)) + 2 * d_R -/
lemma greedy_cut_V (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (U V : Finset (Fin 23)) (dis : Disjoint U V)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y) :
    40 ≤ 2 * (∑ v ∈ V, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ (U ∪ V)ᶜ).card) +
      ∑ x ∈ (U ∪ V)ᶜ, (F.neighborFinset x ∩ (U ∪ V)ᶜ).card := by
  let R := (U ∪ V)ᶜ
  let B := V.filter fun v => (F.neighborFinset v ∩ U).card ≤ (F.neighborFinset v ∩ R).card
  have h := cut_move_BT F bad U V dis ui vi B (filter_subset _ _) ∅ (empty_subset _)
    (fun _ hx => (notMem_empty _ hx).elim) (fun _ _ _ hx => (notMem_empty _ hx).elim)
  simp only [sum_empty, mul_zero, add_zero] at h
  have hB : (∑ v ∈ B, (F.neighborFinset v ∩ U).card) =
      ∑ v ∈ B, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ R).card :=
    sum_congr rfl fun v hv => (min_eq_left (mem_filter.mp hv).2).symm
  have hVB : (∑ v ∈ V \ B, (F.neighborFinset v ∩ R).card) =
      ∑ v ∈ V \ B, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ R).card := by
    refine sum_congr rfl fun v hv => ?_
    have hlt : ¬ (F.neighborFinset v ∩ U).card ≤ (F.neighborFinset v ∩ R).card := fun le =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, le⟩)
    exact (min_eq_right (le_of_not_ge hlt)).symm
  have hsum := sum_sdiff (filter_subset
    (fun v => (F.neighborFinset v ∩ U).card ≤ (F.neighborFinset v ∩ R).card) V)
    (f := fun v => min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ R).card)
  change 40 ≤ 2 * (∑ v ∈ B, (F.neighborFinset v ∩ U).card) +
      2 * (∑ v ∈ V \ B, (F.neighborFinset v ∩ R).card) +
      ∑ x ∈ R, (F.neighborFinset x ∩ R).card at h
  rw [hB, hVB] at h
  change (∑ v ∈ V \ B, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ R).card) +
    (∑ v ∈ B, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ R).card) = _ at hsum
  change 40 ≤ 2 * (∑ v ∈ V, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ R).card) +
    ∑ x ∈ R, (F.neighborFinset x ∩ R).card
  omega

lemma clique_card_le_two (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (S : Finset (Fin 23))
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → F.Adj x y) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have h1' : 2 ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (S.erase a).card by omega)
  have h2' : 1 ≤ ((S.erase a).erase b).card := by rw [card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((S.erase a).erase b).card by omega)
  have hbS : b ∈ S := mem_of_mem_erase hb
  have hcS : c ∈ S := mem_of_mem_erase (mem_of_mem_erase hc)
  have hab : a ≠ b := (mem_erase.mp hb).1.symm
  have hac : a ≠ c := (mem_erase.mp (mem_of_mem_erase hc)).1.symm
  have hbc : b ≠ c := (mem_erase.mp hc).1.symm
  exact tf {a, b, c} (is3Clique_triple_iff.mpr
    ⟨hcl a ha b hbS hab, hcl a ha c hcS hac, hcl b hbS c hcS hbc⟩)

lemma deg_split_three (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U V : Finset (Fin 23)) (dis : Disjoint U V) (x : Fin 23) :
    (F.neighborFinset x ∩ U).card + (F.neighborFinset x ∩ V).card +
      (F.neighborFinset x ∩ (U ∪ V)ᶜ).card = F.degree x := by
  have h1 : F.neighborFinset x ∩ (U ∪ V) = (F.neighborFinset x ∩ U) ∪ (F.neighborFinset x ∩ V) :=
    inter_union_distrib_left _ _ _
  have h2 := card_inter_add_card_sdiff (F.neighborFinset x) (U ∪ V)
  rw [Finset.sdiff_eq_inter_compl, h1,
    card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
    card_neighborFinset_eq_degree] at h2
  exact h2

/- Supermodularity partition lemma when score_A(R) <= 8 -/
lemma tight_partition (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (width : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8)
    (A B R : Finset (Fin 23))
    (hA : A.card = 8) (hR8 : R.card ≤ 8)
    (disAR : Disjoint A R)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (hBne : B.Nonempty)
    (hB_ge3 : ∀ v ∈ B, 3 ≤ (F.neighborFinset v ∩ R).card)
    (hB_cover : ∀ x ∈ R, ∃ v ∈ B, F.Adj v x)
    (hB_tight : ∀ v ∈ B, (F.neighborFinset v ∩ R).card +
      (A.filter fun u => ∀ x ∈ F.neighborFinset v ∩ R, ¬ F.Adj u x).card = 8)
    (hR_cap : R.card + (A.filter fun u => ∀ x ∈ R, ¬ F.Adj u x).card ≤ 8)
    (hLow3 : ∀ T ⊆ R, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      (A.filter fun u => ∀ x ∈ T, ¬ F.Adj u x).card + T.card = 8 →
      T.Nonempty → 3 ≤ T.card) :
    let avoid (S : Finset (Fin 23)) := A.filter fun u => ∀ x ∈ S, ¬ F.Adj u x
    let score (S : Finset (Fin 23)) := S.card + (avoid S).card
    (∀ S ⊆ R, score S ≤ 8) ∧
    ∃ C1 ⊆ R, 3 ≤ C1.card ∧ (∀ x ∈ C1, ∀ y ∈ C1, ¬ F.Adj x y) ∧ score C1 = 8 ∧
      (∀ v ∈ B, C1 ⊆ F.neighborFinset v ∩ R ∨ Disjoint C1 (F.neighborFinset v ∩ R)) ∧
      ((∀ v ∈ B, C1 ⊆ F.neighborFinset v ∩ R) ∨
        ∃ C2 ⊆ R, Disjoint C1 C2 ∧ 3 ≤ C2.card ∧ (∀ x ∈ C2, ∀ y ∈ C2, ¬ F.Adj x y) ∧
          score C2 = 8 ∧
          (∀ v ∈ B, C2 ⊆ F.neighborFinset v ∩ R ∨ Disjoint C2 (F.neighborFinset v ∩ R)) ∧
          (∀ v ∈ B, C1 ⊆ F.neighborFinset v ∩ R ∨ C2 ⊆ F.neighborFinset v ∩ R) ∧
          Disjoint (A \ avoid C1) (A \ avoid C2)) := by
  intro avoid score
  have join : ∀ S T, score S + score T ≤ score (S ∪ T) + score (S ∩ T) :=
    missing_score F A
  have limit_ind : ∀ T ⊆ R, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) → score T ≤ 8 := by
    intro T hTR ti
    have disT : Disjoint T (avoid T) :=
      disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp disAR (mem_filter.mp h2).1 (hTR h1)
    dsimp only [score]
    rw [← card_union_of_disjoint disT]
    refine width _ fun x hx y hy xy => ?_
    rcases mem_union.mp hx with hxT | hxA <;> rcases mem_union.mp hy with hyT | hyA
    · exact ti x hxT y hyT xy
    · exact (mem_filter.mp hyA).2 x hxT xy.symm
    · exact (mem_filter.mp hxA).2 y hyT xy
    · exact ai x (mem_filter.mp hxA).1 y (mem_filter.mp hyA).1 xy
  have hK_ind : ∀ v ∈ B, ∀ x ∈ F.neighborFinset v ∩ R, ∀ y ∈ F.neighborFinset v ∩ R, ¬ F.Adj x y :=
    fun v _ x hx y hy => independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hcap : ∀ S ⊆ R, score S ≤ 8 := by
    intro S hSR
    let P := R.powerset.filter fun T => score S ≤ score T
    have sn : P.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hSR, le_rfl⟩⟩
    obtain ⟨T, hT, large⟩ := exists_max_image P card sn
    obtain ⟨inR, comp⟩ := mem_filter.mp hT
    have tl : T ⊆ R := mem_powerset.mp inR
    have lt : R ⊆ T := by
      intro x hx
      obtain ⟨v, hv, vx⟩ := hB_cover x hx
      have j := join T (F.neighborFinset v ∩ R)
      have kt : score (F.neighborFinset v ∩ R) = 8 := hB_tight v hv
      have ub : score (T ∩ (F.neighborFinset v ∩ R)) ≤ 8 :=
        limit_ind (T ∩ (F.neighborFinset v ∩ R)) (inter_subset_right.trans inter_subset_right)
          (fun a ha b hb => hK_ind v hv a (mem_inter.mp ha).2 b (mem_inter.mp hb).2)
      have good : T ∪ (F.neighborFinset v ∩ R) ∈ P :=
        mem_filter.mpr ⟨mem_powerset.mpr (union_subset tl inter_subset_right), by omega⟩
      have same := eq_of_subset_of_card_le
        (subset_union_left : T ⊆ T ∪ (F.neighborFinset v ∩ R)) (large _ good)
      rw [same]
      exact mem_union_right T (mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, hx⟩)
    have hTR : T = R := Subset.antisymm tl lt
    rw [hTR] at comp
    exact comp.trans hR_cap
  have extract_min : ∀ v0 ∈ B, ∃ C ⊆ F.neighborFinset v0 ∩ R, 3 ≤ C.card ∧
      (∀ x ∈ C, ∀ y ∈ C, ¬ F.Adj x y) ∧ score C = 8 ∧
      ∀ v ∈ B, C ⊆ F.neighborFinset v ∩ R ∨ Disjoint C (F.neighborFinset v ∩ R) := by
    intro v0 hv0
    let Q := (F.neighborFinset v0 ∩ R).powerset.filter fun T => T.Nonempty ∧ score T = 8
    have qn : Q.Nonempty := ⟨F.neighborFinset v0 ∩ R, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
      card_pos.mp (by have := hB_ge3 v0 hv0; omega), hB_tight v0 hv0⟩⟩
    obtain ⟨C, hC, least⟩ := exists_min_image Q card qn
    obtain ⟨hCsub, hCne, hCsc⟩ := mem_filter.mp hC
    have hCK : C ⊆ F.neighborFinset v0 ∩ R := mem_powerset.mp hCsub
    have hCR : C ⊆ R := hCK.trans inter_subset_right
    have hCind : ∀ x ∈ C, ∀ y ∈ C, ¬ F.Adj x y :=
      fun x hx y hy => hK_ind v0 hv0 x (hCK hx) y (hCK hy)
    have hC3 : 3 ≤ C.card := hLow3 C hCR hCind (by dsimp only [score, avoid] at hCsc; omega) hCne
    refine ⟨C, hCK, hC3, hCind, hCsc, ?_⟩
    intro v hv
    by_cases hd : (C ∩ (F.neighborFinset v ∩ R)).Nonempty
    · left
      have j := join C (F.neighborFinset v ∩ R)
      have kt : score (F.neighborFinset v ∩ R) = 8 := hB_tight v hv
      have ub1 := hcap (C ∪ (F.neighborFinset v ∩ R)) (union_subset hCR inter_subset_right)
      have ub2 := limit_ind (C ∩ (F.neighborFinset v ∩ R)) (inter_subset_left.trans hCR)
        (fun a ha b hb => hCind a (mem_inter.mp ha).1 b (mem_inter.mp hb).1)
      have hsc_int : score (C ∩ (F.neighborFinset v ∩ R)) = 8 := by omega
      have hmem : C ∩ (F.neighborFinset v ∩ R) ∈ Q := mem_filter.mpr
        ⟨mem_powerset.mpr (inter_subset_left.trans hCK), hd, hsc_int⟩
      have hsame := eq_of_subset_of_card_le
        (inter_subset_left : C ∩ (F.neighborFinset v ∩ R) ⊆ C) (least _ hmem)
      rw [← hsame]
      exact inter_subset_right
    · right
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hd)
  obtain ⟨v1, hv1⟩ := hBne
  obtain ⟨C1, hC1K, hC13, hC1ind, hC1sc, hC1all⟩ := extract_min v1 hv1
  have hC1R : C1 ⊆ R := hC1K.trans inter_subset_right
  refine ⟨hcap, C1, hC1R, hC13, hC1ind, hC1sc, hC1all, ?_⟩
  by_cases hall : ∀ v ∈ B, C1 ⊆ F.neighborFinset v ∩ R
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨v2, hv2, hnot⟩ := hall
  have hdis12 : Disjoint C1 (F.neighborFinset v2 ∩ R) := (hC1all v2 hv2).resolve_left hnot
  obtain ⟨C2, hC2K, hC23, hC2ind, hC2sc, hC2all⟩ := extract_min v2 hv2
  have hC2R : C2 ⊆ R := hC2K.trans inter_subset_right
  have hC12dis : Disjoint C1 C2 := hdis12.mono_right hC2K
  have hcover12 : ∀ v ∈ B, C1 ⊆ F.neighborFinset v ∩ R ∨ C2 ⊆ F.neighborFinset v ∩ R := by
    intro v hv
    by_contra! hno
    have d1 : Disjoint C1 (F.neighborFinset v ∩ R) := (hC1all v hv).resolve_left hno.1
    have d2 : Disjoint C2 (F.neighborFinset v ∩ R) := (hC2all v hv).resolve_left hno.2
    obtain ⟨C3, hC3K, hC33, _, _, _⟩ := extract_min v hv
    have d13 : Disjoint C1 C3 := d1.mono_right hC3K
    have d23 : Disjoint C2 C3 := d2.mono_right hC3K
    have hsub : C1 ∪ C2 ∪ C3 ⊆ R :=
      union_subset (union_subset hC1R hC2R) (hC3K.trans inter_subset_right)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩),
      card_union_of_disjoint hC12dis] at hcard
    omega
  have hNAdis : Disjoint (A \ avoid C1) (A \ avoid C2) := by
    have hcap12 := hcap (C1 ∪ C2) (union_subset hC1R hC2R)
    dsimp only [score] at hcap12 hC1sc hC2sc
    rw [card_union_of_disjoint hC12dis] at hcap12
    have hav : avoid (C1 ∪ C2) = avoid C1 ∩ avoid C2 := by
      ext u
      simp only [avoid, mem_filter, mem_inter, mem_union]
      exact ⟨fun ⟨hu, h⟩ => ⟨⟨hu, fun x hx => h x (Or.inl hx)⟩, ⟨hu, fun x hx => h x (Or.inr hx)⟩⟩,
        fun ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩ => ⟨hu, fun x hx => hx.elim (h1 x) (h2 x)⟩⟩
    have hunion : (A \ avoid C1) ∪ (A \ avoid C2) = A \ avoid (C1 ∪ C2) := by
      rw [hav]; ext u; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hc1 := card_sdiff_of_subset (filter_subset (fun u => ∀ x ∈ C1, ¬ F.Adj u x) A)
    have hc2 := card_sdiff_of_subset (filter_subset (fun u => ∀ x ∈ C2, ¬ F.Adj u x) A)
    have hc12 := card_sdiff_of_subset (filter_subset (fun u => ∀ x ∈ C1 ∪ C2, ¬ F.Adj u x) A)
    have hint := card_union_add_card_inter (A \ avoid C1) (A \ avoid C2)
    rw [hunion] at hint
    change (A \ avoid C1).card = A.card - (avoid C1).card at hc1
    change (A \ avoid C2).card = A.card - (avoid C2).card at hc2
    change (A \ avoid (C1 ∪ C2)).card = A.card - (avoid (C1 ∪ C2)).card at hc12
    rw [hc1, hc2, hc12, hA] at hint
    have hzero : ((A \ avoid C1) ∩ (A \ avoid C2)).card = 0 := by omega
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hzero)
  exact ⟨C2, hC2R, hC12dis, hC23, hC2ind, hC2sc, hC2all, hcover12, hNAdis⟩

/- Section 2: Regime 1 (|L| = 8, |V| = 7, R = L) split into 3 small fast lemmas -/

lemma regime1_r1 (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U V C1 : Finset (Fin 23)) (d vp : ℕ)
    (tf : F.CliqueFree 3)
    (dis : Disjoint U V)
    (hL : (U ∪ V)ᶜ.card = 8)
    (hdegL : ∀ x ∈ (U ∪ V)ᶜ, F.degree x = 7)
    (hgain : ∀ T ⊆ (U ∪ V)ᶜ, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      7 * T.card ≤ 2 * (∑ x ∈ T, (F.neighborFinset x ∩ U).card) + 4)
    (hcover : ∀ x ∈ (U ∪ V)ᶜ, ∃ v ∈ V, F.Adj v x)
    (hd : (∑ x ∈ (U ∪ V)ᶜ, (F.neighborFinset x ∩ (U ∪ V)ᶜ).card) = 2 * d)
    (hC1L : C1 ⊆ (U ∪ V)ᶜ) (hC13 : 3 ≤ C1.card)
    (hC1ind : ∀ x ∈ C1, ∀ y ∈ C1, ¬ F.Adj x y)
    (hvp4 : 4 ≤ vp) (hcut : 22 ≤ 4 * vp + d)
    (hdV1 : ∀ x ∈ C1, (F.neighborFinset x ∩ V).card = vp)
    (hbd1 : 2 * (C1.card * vp) + 2 * (∑ x ∈ C1, (F.neighborFinset x ∩ (U ∪ V)ᶜ).card) ≤
      7 * C1.card + 4) : False := by
  let L := (U ∪ V)ᶜ
  have hvp_eq4 : vp = 4 := by
    by_contra hne
    have hge5 : 5 ≤ vp := by omega
    have hmul : 5 * C1.card ≤ C1.card * vp := by
      rw [mul_comm]; exact Nat.mul_le_mul_left C1.card hge5
    omega
  rw [hvp_eq4] at hdV1 hbd1 hcut
  have hC1_le4 : C1.card ≤ 4 := by omega
  have hC1_iso : (∑ x ∈ C1, (F.neighborFinset x ∩ L).card) = 0 := by
    dsimp only [L]; omega
  have hd_ge6 : 6 ≤ d := by omega
  let Y := L \ C1
  have hYcard : Y.card = 8 - C1.card := by rw [card_sdiff_of_subset hC1L, hL]
  have hC1_no_edge : ∀ x ∈ C1, ∀ y ∈ L, ¬ F.Adj x y := by
    intro x hx y hy xy
    have hpos : 0 < (F.neighborFinset x ∩ L).card :=
      card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr xy, hy⟩⟩
    have hle : (F.neighborFinset x ∩ L).card ≤ ∑ z ∈ C1, (F.neighborFinset z ∩ L).card :=
      single_le_sum (f := fun z => (F.neighborFinset z ∩ L).card) (fun _ _ => Nat.zero_le _) hx
    omega
  have hY_edges : (∑ y ∈ Y, (F.neighborFinset y ∩ Y).card) = 2 * d := by
    have hsp := sum_sdiff hC1L (f := fun x => (F.neighborFinset x ∩ L).card)
    have heqY : ∀ y ∈ Y, F.neighborFinset y ∩ Y = F.neighborFinset y ∩ L := by
      intro y hy
      ext z
      simp only [Y, mem_inter, mem_sdiff, mem_neighborFinset]
      exact ⟨fun ⟨yz, hzL, _⟩ => ⟨yz, hzL⟩,
        fun ⟨yz, hzL⟩ => ⟨yz, hzL, fun hzC => hC1_no_edge z hzC y (mem_sdiff.mp hy).1 yz.symm⟩⟩
    rw [sum_congr rfl fun y hy => congrArg card (heqY y hy)]
    dsimp only [L, Y] at hC1_iso hsp ⊢
    omega
  have hman := double_mantel F tf Y
  rw [hY_edges, hYcard] at hman
  have hC1_eq3 : C1.card = 3 := by
    by_contra hne
    have h4 : C1.card = 4 := by omega
    rw [h4] at hman; omega
  have hY5 : Y.card = 5 := by omega
  have hd6 : d = 6 := by rw [hC1_eq3] at hman; omega
  have hYne : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨y0, hy0, hmax⟩ := exists_max_image Y (fun y => (F.neighborFinset y ∩ Y).card) hYne
  have hm_ge3 : 3 ≤ (F.neighborFinset y0 ∩ Y).card := by
    by_contra! hlt
    have hs : (∑ y ∈ Y, (F.neighborFinset y ∩ Y).card) ≤ ∑ _y ∈ Y, 2 :=
      sum_le_sum fun y hy => by have := hmax y hy; omega
    rw [hY_edges, hd6, sum_const, smul_eq_mul, hY5] at hs
    omega
  let BY := F.neighborFinset y0 ∩ Y
  let AY := Y \ BY
  have hBY_sub : BY ⊆ Y := inter_subset_right
  have hBY_ind : ∀ a ∈ BY, ∀ b ∈ BY, ¬ F.Adj a b := fun a ha b hb =>
    independent_neighbors F tf y0 a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
  have hBY_le3 : BY.card ≤ 3 := by
    by_contra! hgt
    have hy0_not : y0 ∉ BY := fun h =>
      F.ne_of_adj ((F.mem_neighborFinset y0 y0).mp (mem_inter.mp h).1) rfl
    have hBY4 : BY.card = 4 := by
      have hle := card_le_card (show BY ⊆ Y.erase y0 from fun z hz =>
        mem_erase.mpr ⟨fun eq => hy0_not (eq ▸ hz), hBY_sub hz⟩)
      rw [card_erase_of_mem hy0, hY5] at hle
      omega
    have hAY1 : AY = {y0} := by
      have hmem : y0 ∈ AY := mem_sdiff.mpr ⟨hy0, hy0_not⟩
      have hcard1 : AY.card = 1 := by rw [card_sdiff_of_subset hBY_sub, hY5, hBY4]
      obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
      rw [hw] at hmem ⊢
      exact congrArg singleton (mem_singleton.mp hmem).symm
    have hsum_BY : (∑ b ∈ BY, (F.neighborFinset b ∩ Y).card) ≤ 4 := by
      calc
        _ ≤ ∑ _b ∈ BY, 1 := sum_le_sum fun b hb => by
          have hsub1 : F.neighborFinset b ∩ Y ⊆ AY := fun z hz =>
            mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzB =>
              hBY_ind b hb z hzB ((F.mem_neighborFinset b z).mp (mem_inter.mp hz).1)⟩
          exact (card_le_card hsub1).trans (by rw [hAY1, card_singleton])
        _ = 4 := by rw [sum_const, smul_eq_mul, hBY4]
    have hsp := sum_sdiff hBY_sub (f := fun y => (F.neighborFinset y ∩ Y).card)
    change (∑ y ∈ AY, (F.neighborFinset y ∩ Y).card) +
      (∑ y ∈ BY, (F.neighborFinset y ∩ Y).card) = _ at hsp
    rw [hAY1, sum_singleton, hY_edges, hd6] at hsp
    change BY.card + (∑ y ∈ BY, (F.neighborFinset y ∩ Y).card) = 12 at hsp
    omega
  have hBY3 : BY.card = 3 := by dsimp only [BY] at hBY_le3 ⊢; omega
  have hAY2 : AY.card = 2 := by rw [card_sdiff_of_subset hBY_sub, hY5, hBY3]
  have hAY_ind : ∀ a ∈ AY, ∀ b ∈ AY, ¬ F.Adj a b := by
    intro a ha b hb ab
    have hy0A : y0 ∈ AY := mem_sdiff.mpr ⟨hy0, fun h =>
      F.ne_of_adj ((F.mem_neighborFinset y0 y0).mp (mem_inter.mp h).1) rfl⟩
    by_cases hay : a = y0
    · subst hay
      exact (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(F.mem_neighborFinset a b).mpr ab, (mem_sdiff.mp hb).1⟩)
    · by_cases hby : b = y0
      · subst hby
        exact (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(F.mem_neighborFinset b a).mpr ab.symm, (mem_sdiff.mp ha).1⟩)
      · have hsub3 : ({y0, a, b} : Finset (Fin 23)) ⊆ AY :=
          insert_subset hy0A (insert_subset ha (singleton_subset_iff.mpr hb))
        have h3 := card_le_card hsub3
        rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨Ne.symm hay, Ne.symm hby⟩), card_pair ab.ne] at h3
        omega
  have hsum_BY : (∑ b ∈ BY, (F.neighborFinset b ∩ Y).card) ≤ 6 := by
    calc
      _ ≤ ∑ _b ∈ BY, 2 := sum_le_sum fun b hb => by
        have hsub : F.neighborFinset b ∩ Y ⊆ AY := fun z hz =>
          mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzB =>
            hBY_ind b hb z hzB ((F.mem_neighborFinset b z).mp (mem_inter.mp hz).1)⟩
        exact (card_le_card hsub).trans_eq hAY2
      _ = 6 := by rw [sum_const, smul_eq_mul, hBY3]
  have hspY := sum_sdiff hBY_sub (f := fun y => (F.neighborFinset y ∩ Y).card)
  have hsum_AY_L : 6 ≤ ∑ a ∈ AY, (F.neighborFinset a ∩ L).card := by
    have heqA : ∀ a ∈ AY, F.neighborFinset a ∩ Y = F.neighborFinset a ∩ L := by
      intro a ha
      ext z
      simp only [Y, mem_inter, mem_sdiff, mem_neighborFinset]
      exact ⟨fun ⟨az, hzL, _⟩ => ⟨az, hzL⟩,
        fun ⟨az, hzL⟩ => ⟨az, hzL, fun hzC =>
          hC1_no_edge z hzC a (mem_sdiff.mp (mem_sdiff.mp ha).1).1 az.symm⟩⟩
    rw [← sum_congr rfl fun a ha => congrArg card (heqA a ha)]
    change 6 ≤ ∑ a ∈ Y \ BY, (F.neighborFinset a ∩ Y).card
    omega
  have hdisC1AY : Disjoint C1 AY :=
    disjoint_left.mpr fun _ hx ha => (mem_sdiff.mp (mem_sdiff.mp ha).1).2 hx
  have hC1AY_sub : C1 ∪ AY ⊆ L := union_subset hC1L (sdiff_subset.trans sdiff_subset)
  have hC1AY_ind : ∀ x ∈ C1 ∪ AY, ∀ y ∈ C1 ∪ AY, ¬ F.Adj x y := by
    intro x hx y hy xy
    rcases mem_union.mp hx with hxC | hxA <;> rcases mem_union.mp hy with hyC | hyA
    · exact hC1ind x hxC y hyC xy
    · exact hC1_no_edge x hxC y (hC1AY_sub (mem_union_right C1 hyA)) xy
    · exact hC1_no_edge y hyC x (hC1AY_sub (mem_union_right C1 hxA)) xy.symm
    · exact hAY_ind x hxA y hyA xy
  have hg5 := hgain (C1 ∪ AY) hC1AY_sub hC1AY_ind
  rw [card_union_of_disjoint hdisC1AY, sum_union hdisC1AY, hC1_eq3, hAY2] at hg5
  have hsumC1U : (∑ x ∈ C1, (F.neighborFinset x ∩ U).card) = 9 := by
    have hs : (∑ x ∈ C1, (F.neighborFinset x ∩ U).card) +
        (∑ x ∈ C1, (F.neighborFinset x ∩ V).card) +
        (∑ x ∈ C1, (F.neighborFinset x ∩ L).card) = 21 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc
        _ = ∑ _x ∈ C1, 7 := sum_congr rfl fun x hx => by
          have hsp := deg_split_three F U V dis x
          have hd7 := hdegL x (hC1L hx)
          dsimp only [L]; omega
        _ = 21 := by rw [sum_const, smul_eq_mul, hC1_eq3]
    have hsV : (∑ x ∈ C1, (F.neighborFinset x ∩ V).card) = 12 := by
      calc
        _ = ∑ _x ∈ C1, 4 := sum_congr rfl hdV1
        _ = 12 := by rw [sum_const, smul_eq_mul, hC1_eq3]
    omega
  have hsumAY_V : (∑ a ∈ AY, (F.neighborFinset a ∩ V).card) ≤ 1 := by
    have hs : (∑ a ∈ AY, (F.neighborFinset a ∩ U).card) +
        (∑ a ∈ AY, (F.neighborFinset a ∩ V).card) +
        (∑ a ∈ AY, (F.neighborFinset a ∩ L).card) = 14 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc
        _ = ∑ _a ∈ AY, 7 := sum_congr rfl fun a ha => by
          have hsp := deg_split_three F U V dis a
          have hd7 := hdegL a (sdiff_subset (sdiff_subset ha))
          dsimp only [L]; omega
        _ = 14 := by rw [sum_const, smul_eq_mul, hAY2]
    omega
  have hsumAY_V_ge2 : 2 ≤ ∑ a ∈ AY, (F.neighborFinset a ∩ V).card := by
    calc
      2 = ∑ _a ∈ AY, 1 := by rw [sum_const, smul_eq_mul, hAY2]
      _ ≤ ∑ a ∈ AY, (F.neighborFinset a ∩ V).card := sum_le_sum fun a ha => by
        obtain ⟨v, hv, va⟩ := hcover a (sdiff_subset (sdiff_subset ha))
        exact card_pos.mpr ⟨v, mem_inter.mpr ⟨(F.mem_neighborFinset a v).mpr va.symm, hv⟩⟩
  omega

lemma regime1_r2_ind (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U V Vp C1 C2 : Finset (Fin 23))
    (tf : F.CliqueFree 3)
    (width : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8)
    (dis : Disjoint U V) (hU : U.card = 8)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (hVp_sub : Vp ⊆ V)
    (_hC1L : C1 ⊆ (U ∪ V)ᶜ) (hC2L : C2 ⊆ (U ∪ V)ᶜ)
    (hC2ind : ∀ x ∈ C2, ∀ y ∈ C2, ¬ F.Adj x y)
    (hC1sc : C1.card + (U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x).card = 8)
    (hC2all : ∀ v ∈ Vp, C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ ∨
      Disjoint C2 (F.neighborFinset v ∩ (U ∪ V)ᶜ))
    (hU12dis : Disjoint (U \ (U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x))
      (U \ (U.filter fun u => ∀ x ∈ C2, ¬ F.Adj u x))) :
    let V1 := Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ
    let V2 := Vp.filter fun v => C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ
    (V1 \ V2).card + C1.card + C2.card ≤ 8 := by
  intro V1 V2
  let U1 := U \ (U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x)
  let U2 := U \ (U.filter fun u => ∀ x ∈ C2, ¬ F.Adj u x)
  have hU1card : U1.card = C1.card := by
    dsimp only [U1]; rw [card_sdiff_of_subset (filter_subset _ _), hU]; omega
  have disUL : Disjoint U (U ∪ V)ᶜ :=
    disjoint_left.mpr fun _ hu hl => mem_compl.mp hl (mem_union_left V hu)
  have disVL : Disjoint V (U ∪ V)ᶜ :=
    disjoint_left.mpr fun _ hv hl => mem_compl.mp hl (mem_union_right U hv)
  have d1 : Disjoint U1 (V1 \ V2) :=
    dis.mono sdiff_subset (sdiff_subset.trans ((filter_subset _ _).trans hVp_sub))
  have d2 : Disjoint U1 C2 := disUL.mono sdiff_subset hC2L
  have d3 : Disjoint (V1 \ V2) C2 :=
    disVL.mono (sdiff_subset.trans ((filter_subset _ _).trans hVp_sub)) hC2L
  have hU1_noV1 : ∀ u ∈ U1, ∀ v ∈ V1, ¬ F.Adj u v := by
    intro u hu v hv uv
    have hex : ∃ z ∈ C1, F.Adj u z := by
      by_contra! hno; exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hno⟩)
    obtain ⟨z, hzC, huz⟩ := hex
    have hvz : F.Adj v z :=
      (F.mem_neighborFinset v z).mp (mem_inter.mp ((mem_filter.mp hv).2 hzC)).1
    exact tf {u, v, z} (is3Clique_triple_iff.mpr ⟨uv, huz, hvz⟩)
  have hU1_noC2 : ∀ u ∈ U1, ∀ z ∈ C2, ¬ F.Adj u z := by
    intro u hu z hz uz
    have huU2 : u ∈ U2 :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, fun h => (mem_filter.mp h).2 z hz uz⟩
    exact disjoint_left.mp hU12dis hu huU2
  have hV12_noC2 : ∀ v ∈ V1 \ V2, ∀ z ∈ C2, ¬ F.Adj v z := by
    intro v hv z hz vz
    have hvVp : v ∈ Vp := (mem_filter.mp (mem_sdiff.mp hv).1).1
    have hnot2 : ¬ C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ :=
      fun hs => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvVp, hs⟩)
    have hdis := (hC2all v hvVp).resolve_left hnot2
    exact disjoint_left.mp hdis hz (mem_inter.mpr ⟨(F.mem_neighborFinset v z).mpr vz, hC2L hz⟩)
  have hcard := width (U1 ∪ (V1 \ V2) ∪ C2) (by
    intro x hx y hy xy
    rcases mem_union.mp hx with hx1 | hxC <;> rcases mem_union.mp hy with hy1 | hyC
    · rcases mem_union.mp hx1 with hxU | hxV <;> rcases mem_union.mp hy1 with hyU | hyV
      · exact ui x (sdiff_subset hxU) y (sdiff_subset hyU) xy
      · exact hU1_noV1 x hxU y (mem_sdiff.mp hyV).1 xy
      · exact hU1_noV1 y hyU x (mem_sdiff.mp hxV).1 xy.symm
      · exact vi x (hVp_sub (mem_filter.mp (mem_sdiff.mp hxV).1).1)
          y (hVp_sub (mem_filter.mp (mem_sdiff.mp hyV).1).1) xy
    · rcases mem_union.mp hx1 with hxU | hxV
      · exact hU1_noC2 x hxU y hyC xy
      · exact hV12_noC2 x hxV y hyC xy
    · rcases mem_union.mp hy1 with hyU | hyV
      · exact hU1_noC2 y hyU x hxC xy.symm
      · exact hV12_noC2 y hyV x hxC xy.symm
    · exact hC2ind x hxC y hyC xy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2, d3⟩),
    card_union_of_disjoint d1, hU1card] at hcard
  omega

lemma regime1_r2_s6 (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U V Vp C1 C2 : Finset (Fin 23)) (d eU eV : ℕ)
    (tf : F.CliqueFree 3)
    (dis : Disjoint U V) (hU : U.card = 8) (hV : V.card = 7) (hL : (U ∪ V)ᶜ.card = 8)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (hdegU : ∀ u ∈ U, F.degree u = 8)
    (hrule : ∀ u ∈ U, ∀ v ∈ V, F.Adj u v ↔ ∀ x ∈ F.neighborFinset u ∩ (U ∪ V)ᶜ, ¬ F.Adj v x)
    (hgain : ∀ T ⊆ (U ∪ V)ᶜ, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      7 * T.card ≤ 2 * (∑ x ∈ T, (F.neighborFinset x ∩ U).card) + 4)
    (hcover : ∀ x ∈ (U ∪ V)ᶜ, ∃ v ∈ V, F.Adj v x)
    (hVp_sub : Vp ⊆ V)
    (heU_def : (∑ x ∈ (U ∪ V)ᶜ, (F.neighborFinset x ∩ U).card) = eU)
    (heV_def : (∑ x ∈ (U ∪ V)ᶜ, (F.neighborFinset x ∩ V).card) = eV)
    (heV : eV + d = 24) (heU : eU + d = 32)
    (hC1L : C1 ⊆ (U ∪ V)ᶜ) (hC2L : C2 ⊆ (U ∪ V)ᶜ)
    (hC12dis : Disjoint C1 C2) (hC1_eq3 : C1.card = 3) (hC2_eq3 : C2.card = 3)
    (hC1ind : ∀ x ∈ C1, ∀ y ∈ C1, ¬ F.Adj x y) (hC2ind : ∀ x ∈ C2, ∀ y ∈ C2, ¬ F.Adj x y)
    (hC1sc : C1.card + (U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x).card = 8)
    (hC2sc : C2.card + (U.filter fun u => ∀ x ∈ C2, ¬ F.Adj u x).card = 8)
    (hC1all : ∀ v ∈ Vp, C1 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ ∨
      Disjoint C1 (F.neighborFinset v ∩ (U ∪ V)ᶜ))
    (hC2all : ∀ v ∈ Vp, C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ ∨
      Disjoint C2 (F.neighborFinset v ∩ (U ∪ V)ᶜ))
    (hcov12 : ∀ v ∈ Vp, C1 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ ∨ C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ)
    (hU12dis : Disjoint (U \ (U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x))
      (U \ (U.filter fun u => ∀ x ∈ C2, ¬ F.Adj u x)))
    (hdV1 : ∀ x ∈ C1, (F.neighborFinset x ∩ V).card =
      (Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ).card)
    (hdV2 : ∀ x ∈ C2, (F.neighborFinset x ∩ V).card =
      (Vp.filter fun v => C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ).card)
    (ha_le : ((Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ) \
      (Vp.filter fun v => C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ)).card ≤ 2)
    (hb_le : ((Vp.filter fun v => C2 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ) \
      (Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ (U ∪ V)ᶜ)).card ≤ 2)
    (hgreedy : 20 ≤ (∑ v ∈ Vp, min (8 - (F.neighborFinset v ∩ (U ∪ V)ᶜ).card)
      (F.neighborFinset v ∩ (U ∪ V)ᶜ).card) + d) : False := by
  let L := (U ∪ V)ᶜ
  let U1 := U \ (U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x)
  let U2 := U \ (U.filter fun u => ∀ x ∈ C2, ¬ F.Adj u x)
  let V1 := Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ L
  let V2 := Vp.filter fun v => C2 ⊆ F.neighborFinset v ∩ L
  have hU1card : U1.card = 3 := by
    dsimp only [U1]; rw [card_sdiff_of_subset (filter_subset _ _), hU]; omega
  have hU2card : U2.card = 3 := by
    dsimp only [U2]; rw [card_sdiff_of_subset (filter_subset _ _), hU]; omega
  let U3 := U \ (U1 ∪ U2)
  let Y := L \ (C1 ∪ C2)
  have hU3card : U3.card = 2 := by
    rw [card_sdiff_of_subset (union_subset sdiff_subset sdiff_subset),
      card_union_of_disjoint hU12dis, hU1card, hU2card, hU]
  have hYcard : Y.card = 2 := by
    rw [card_sdiff_of_subset (union_subset hC1L hC2L),
      card_union_of_disjoint hC12dis, hC1_eq3, hC2_eq3, hL]
  obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < U3.card)
  have hu3U : u3 ∈ U := (mem_sdiff.mp hu3).1
  have hNL_subY : F.neighborFinset u3 ∩ L ⊆ Y := by
    intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hx12 => ?_⟩
    have hux : F.Adj u3 x := (F.mem_neighborFinset u3 x).mp (mem_inter.mp hx).1
    rcases mem_union.mp hx12 with hx1 | hx2
    · exact (mem_sdiff.mp hu3).2 (mem_union_left U2 (mem_sdiff.mpr
        ⟨hu3U, fun hav => (mem_filter.mp hav).2 x hx1 hux⟩))
    · exact (mem_sdiff.mp hu3).2 (mem_union_right U1 (mem_sdiff.mpr
        ⟨hu3U, fun hav => (mem_filter.mp hav).2 x hx2 hux⟩))
  have hU0 : (F.neighborFinset u3 ∩ U).card = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
      ui u3 hu3U y (mem_inter.mp hy).2 ((F.mem_neighborFinset u3 y).mp (mem_inter.mp hy).1))
  have hsp_u3 := deg_split_three F U V dis u3
  have hd8_u3 := hdegU u3 hu3U
  have hV_le7 : (F.neighborFinset u3 ∩ V).card ≤ 7 :=
    (card_le_card inter_subset_right).trans_eq hV
  have hNL_ge1 : 1 ≤ (F.neighborFinset u3 ∩ L).card := by dsimp only [L]; omega
  have hNL_ne1 : (F.neighborFinset u3 ∩ L).card ≠ 1 := by
    intro h1
    have hV7 : (F.neighborFinset u3 ∩ V).card = 7 := by dsimp only [L] at h1; omega
    have hallV : V ⊆ F.neighborFinset u3 := by
      have h := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset u3 ∩ V ⊆ V) (by omega)
      rw [← h]; exact inter_subset_left
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset u3 ∩ L).card)
    obtain ⟨v, hvV, vy⟩ := hcover y (mem_inter.mp hy).2
    exact (hrule u3 hu3U v hvV).mp ((F.mem_neighborFinset u3 v).mp (hallV hvV)) y hy vy
  have hNL_eqY : F.neighborFinset u3 ∩ L = Y :=
    eq_of_subset_of_card_le hNL_subY (by have := card_le_card hNL_subY; omega)
  have hYind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y := fun x hx y hy =>
    independent_neighbors F tf u3 x (mem_inter.mp (hNL_eqY.symm ▸ hx)).1
      y (mem_inter.mp (hNL_eqY.symm ▸ hy)).1
  have hV_miss1 : (V \ F.neighborFinset u3).card = 1 := by
    have hV6 : (F.neighborFinset u3 ∩ V).card = 6 := by
      dsimp only [L] at hNL_eqY; rw [hNL_eqY, hYcard] at hsp_u3; omega
    have hc := card_sdiff_add_card_inter V (F.neighborFinset u3)
    rw [inter_comm] at hc; omega
  obtain ⟨vstar, hvstar_eq⟩ := card_eq_one.mp hV_miss1
  have hVY_all : ∀ y ∈ Y, ∀ v ∈ V, F.Adj v y → v = vstar := by
    intro y hy v hvV vy
    have hv_not : v ∉ F.neighborFinset u3 := fun h =>
      (hrule u3 hu3U v hvV).mp ((F.mem_neighborFinset u3 v).mp h) y (hNL_eqY.symm ▸ hy) vy
    exact mem_singleton.mp (hvstar_eq ▸ mem_sdiff.mpr ⟨hvV, hv_not⟩)
  have hY_vstar : ∀ y ∈ Y, F.Adj vstar y := by
    intro y hy
    obtain ⟨v, hvV, vy⟩ := hcover y (sdiff_subset hy)
    rwa [← hVY_all y hy v hvV vy]
  have hvstarV : vstar ∈ V := (mem_sdiff.mp (hvstar_eq.symm ▸ mem_singleton_self vstar)).1
  have heVY : (∑ y ∈ Y, (F.neighborFinset y ∩ V).card) = 2 := by
    calc
      _ = ∑ _y ∈ Y, 1 := sum_congr rfl fun y hy => by
        have heq : F.neighborFinset y ∩ V = {vstar} := by
          ext v; simp only [mem_inter, mem_singleton, mem_neighborFinset]
          exact ⟨fun ⟨yv, hvV⟩ => hVY_all y hy v hvV yv.symm,
            fun h => h ▸ ⟨(hY_vstar y hy).symm, hvstarV⟩⟩
        rw [heq, card_singleton]
      _ = 2 := by rw [sum_const, smul_eq_mul, hYcard]
  have heV_eq : eV = 3 * V1.card + 3 * V2.card + 2 := by
    have hsp1 := sum_sdiff (union_subset hC1L hC2L) (f := fun x => (F.neighborFinset x ∩ V).card)
    rw [sum_union hC12dis] at hsp1
    have h1 : (∑ x ∈ C1, (F.neighborFinset x ∩ V).card) = 3 * V1.card := by
      calc _ = ∑ _x ∈ C1, V1.card := sum_congr rfl hdV1
           _ = 3 * V1.card := by rw [sum_const, smul_eq_mul, hC1_eq3]
    have h2 : (∑ x ∈ C2, (F.neighborFinset x ∩ V).card) = 3 * V2.card := by
      calc _ = ∑ _x ∈ C2, V2.card := sum_congr rfl hdV2
           _ = 3 * V2.card := by rw [sum_const, smul_eq_mul, hC2_eq3]
    change (∑ x ∈ Y, (F.neighborFinset x ∩ V).card) + ((∑ x ∈ C1, (F.neighborFinset x ∩ V).card) +
      (∑ x ∈ C2, (F.neighborFinset x ∩ V).card)) = ∑ x ∈ L, (F.neighborFinset x ∩ V).card at hsp1
    dsimp only [L] at hsp1
    omega
  have hV12_union : V1 ∪ V2 = Vp := by
    ext v; simp only [V1, V2, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hv => (hcov12 v hv).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩)⟩
  have hV1_split : V1.card = (V1 \ V2).card + (V1 ∩ V2).card := (card_sdiff_add_card_inter V1 V2).symm
  have hV2_split : V2.card = (V2 \ V1).card + (V1 ∩ V2).card := by
    rw [inter_comm]; exact (card_sdiff_add_card_inter V2 V1).symm
  have hd_one : ∀ v ∈ Vp, (F.neighborFinset v ∩ Y).card = if v = vstar then 2 else 0 := by
    intro v hv
    by_cases heq : v = vstar
    · rw [if_pos heq]; subst heq
      have hsub : Y ⊆ F.neighborFinset v ∩ Y :=
        fun y hy => mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr (hY_vstar y hy), hy⟩
      rw [eq_of_subset_of_card_le inter_subset_right (card_le_card hsub), hYcard]
    · rw [if_neg heq]
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
        heq (hVY_all y (mem_inter.mp hy).2 v (hVp_sub hv) ((F.mem_neighborFinset v y).mp (mem_inter.mp hy).1)))
  have hsplitL : ∀ v ∈ Vp, (F.neighborFinset v ∩ L).card =
      (F.neighborFinset v ∩ C1).card + (F.neighborFinset v ∩ C2).card + (F.neighborFinset v ∩ Y).card := by
    intro v _
    have hLpart : L = C1 ∪ C2 ∪ Y := by
      dsimp only [Y]; rw [union_sdiff_of_subset (union_subset hC1L hC2L)]
    have d1Y : Disjoint C1 Y :=
      disjoint_left.mpr fun _ h1 hY => (mem_sdiff.mp hY).2 (mem_union_left C2 h1)
    have d2Y : Disjoint C2 Y :=
      disjoint_left.mpr fun _ h2 hY => (mem_sdiff.mp hY).2 (mem_union_right C1 h2)
    conv_lhs => rw [hLpart, inter_union_distrib_left, inter_union_distrib_left]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d1Y.mono inter_subset_right inter_subset_right,
      d2Y.mono inter_subset_right inter_subset_right⟩),
      card_union_of_disjoint (hC12dis.mono inter_subset_right inter_subset_right)]
  have hmin_s6 : (∑ v ∈ Vp, min (8 - (F.neighborFinset v ∩ L).card) (F.neighborFinset v ∩ L).card) ≤
      3 * (V1 \ V2).card + 3 * (V2 \ V1).card + 2 * (V1 ∩ V2).card := by
    have hpart : Vp = (V1 \ V2) ∪ (V2 \ V1) ∪ (V1 ∩ V2) := by
      rw [← hV12_union]; ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have d12 : Disjoint (V1 \ V2) (V2 \ V1) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    have d13 : Disjoint (V1 \ V2) (V1 ∩ V2) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have d23 : Disjoint (V2 \ V1) (V1 ∩ V2) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
    rw [hpart, sum_union (disjoint_union_left.mpr ⟨d13, d23⟩), sum_union d12]
    have b1 : (∑ v ∈ V1 \ V2, min (8 - (F.neighborFinset v ∩ L).card) (F.neighborFinset v ∩ L).card) ≤
        3 * (V1 \ V2).card := by
      calc
        _ ≤ ∑ _v ∈ V1 \ V2, 3 := sum_le_sum fun v hv => by
          have hvVp := (mem_filter.mp (mem_sdiff.mp hv).1).1
          have h1 : F.neighborFinset v ∩ C1 = C1 := inter_eq_right.mpr
            (fun x hx => (mem_inter.mp ((mem_filter.mp (mem_sdiff.mp hv).1).2 hx)).1)
          have hnot2 : ¬ C2 ⊆ F.neighborFinset v ∩ L :=
            fun hs => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvVp, hs⟩)
          have h2 : F.neighborFinset v ∩ C2 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
            disjoint_left.mp ((hC2all v hvVp).resolve_left hnot2) (mem_inter.mp hx).2
              (mem_inter.mpr ⟨(mem_inter.mp hx).1, hC2L (mem_inter.mp hx).2⟩)
          have hsp := hsplitL v hvVp
          have hY := hd_one v hvVp
          rw [h1, h2, hC1_eq3, card_empty] at hsp
          split_ifs at hY <;> omega
        _ = 3 * (V1 \ V2).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have b2 : (∑ v ∈ V2 \ V1, min (8 - (F.neighborFinset v ∩ L).card) (F.neighborFinset v ∩ L).card) ≤
        3 * (V2 \ V1).card := by
      calc
        _ ≤ ∑ _v ∈ V2 \ V1, 3 := sum_le_sum fun v hv => by
          have hvVp := (mem_filter.mp (mem_sdiff.mp hv).1).1
          have h2 : F.neighborFinset v ∩ C2 = C2 := inter_eq_right.mpr
            (fun x hx => (mem_inter.mp ((mem_filter.mp (mem_sdiff.mp hv).1).2 hx)).1)
          have hnot1 : ¬ C1 ⊆ F.neighborFinset v ∩ L :=
            fun hs => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvVp, hs⟩)
          have h1 : F.neighborFinset v ∩ C1 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
            disjoint_left.mp ((hC1all v hvVp).resolve_left hnot1) (mem_inter.mp hx).2
              (mem_inter.mpr ⟨(mem_inter.mp hx).1, hC1L (mem_inter.mp hx).2⟩)
          have hsp := hsplitL v hvVp
          have hY := hd_one v hvVp
          rw [h1, h2, hC2_eq3, card_empty] at hsp
          split_ifs at hY <;> omega
        _ = 3 * (V2 \ V1).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have b3 : (∑ v ∈ V1 ∩ V2, min (8 - (F.neighborFinset v ∩ L).card) (F.neighborFinset v ∩ L).card) ≤
        2 * (V1 ∩ V2).card := by
      calc
        _ ≤ ∑ _v ∈ V1 ∩ V2, 2 := sum_le_sum fun v hv => by
          have hsub : C1 ∪ C2 ⊆ F.neighborFinset v ∩ L :=
            union_subset (mem_filter.mp (mem_inter.mp hv).1).2 (mem_filter.mp (mem_inter.mp hv).2).2
          have hc := card_le_card hsub
          rw [card_union_of_disjoint hC12dis, hC1_eq3, hC2_eq3] at hc
          omega
        _ = 2 * (V1 ∩ V2).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hc0 : (V1 ∩ V2).card = 0 := by dsimp only [L, V1, V2] at *; omega
  have hd_ge10 : 10 ≤ d := by dsimp only [L, V1, V2] at *; omega
  have heUC1 : (∑ x ∈ C1, (F.neighborFinset x ∩ U).card) = 9 := by
    have hle : (∑ x ∈ C1, (F.neighborFinset x ∩ U).card) ≤ 9 := by
      calc
        _ ≤ ∑ _x ∈ C1, 3 := sum_le_sum fun x hx => by
          have hsub : F.neighborFinset x ∩ U ⊆ U1 := fun u hu => mem_sdiff.mpr
            ⟨(mem_inter.mp hu).2, fun hav => (mem_filter.mp hav).2 x hx
              ((F.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm⟩
          exact (card_le_card hsub).trans_eq hU1card
        _ = 9 := by rw [sum_const, smul_eq_mul, hC1_eq3]
    have hg := hgain C1 hC1L hC1ind
    rw [hC1_eq3] at hg; omega
  have heUC2 : (∑ x ∈ C2, (F.neighborFinset x ∩ U).card) = 9 := by
    have hle : (∑ x ∈ C2, (F.neighborFinset x ∩ U).card) ≤ 9 := by
      calc
        _ ≤ ∑ _x ∈ C2, 3 := sum_le_sum fun x hx => by
          have hsub : F.neighborFinset x ∩ U ⊆ U2 := fun u hu => mem_sdiff.mpr
            ⟨(mem_inter.mp hu).2, fun hav => (mem_filter.mp hav).2 x hx
              ((F.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm⟩
          exact (card_le_card hsub).trans_eq hU2card
        _ = 9 := by rw [sum_const, smul_eq_mul, hC2_eq3]
    have hg := hgain C2 hC2L hC2ind
    rw [hC2_eq3] at hg; omega
  have hspU := sum_sdiff (union_subset hC1L hC2L) (f := fun x => (F.neighborFinset x ∩ U).card)
  rw [sum_union hC12dis] at hspU
  change (∑ x ∈ Y, (F.neighborFinset x ∩ U).card) + ((∑ x ∈ C1, (F.neighborFinset x ∩ U).card) +
    (∑ x ∈ C2, (F.neighborFinset x ∩ U).card)) = ∑ x ∈ L, (F.neighborFinset x ∩ U).card at hspU
  have hgY := hgain Y sdiff_subset hYind
  rw [hYcard] at hgY
  dsimp only [L] at hspU
  omega

lemma regime1_false (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U V : Finset (Fin 23))
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (width : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8)
    (dis : Disjoint U V) (hU : U.card = 8) (hV : V.card = 7)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (hdegU : ∀ u ∈ U, F.degree u = 8)
    (hdegV : ∀ v ∈ V, F.degree v = 8)
    (hv0 : ∃ v ∈ V, F.neighborFinset v = U)
    (hrule : ∀ u ∈ U, ∀ v ∈ V, F.Adj u v ↔ ∀ x ∈ F.neighborFinset u ∩ (U ∪ V)ᶜ, ¬ F.Adj v x)
    (hdegL : ∀ x ∈ (U ∪ V)ᶜ, F.degree x = 7)
    (hgain : ∀ T ⊆ (U ∪ V)ᶜ, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      7 * T.card ≤ 2 * (∑ x ∈ T, (F.neighborFinset x ∩ U).card) + 4)
    (hV3 : ∀ v ∈ V, (F.neighborFinset v ∩ (U ∪ V)ᶜ).card = 0 ∨
      3 ≤ (F.neighborFinset v ∩ (U ∪ V)ᶜ).card)
    (hcover : ∀ x ∈ (U ∪ V)ᶜ, ∃ v ∈ V, F.Adj v x) : False := by
  let L := (U ∪ V)ᶜ
  have hL : L.card = 8 := by
    dsimp only [L]; rw [card_compl, Fintype.card_fin, card_union_of_disjoint dis, hU, hV]
  have disUL : Disjoint U L := disjoint_left.mpr fun _ hu hl => mem_compl.mp hl (mem_union_left V hu)
  obtain ⟨d, hd⟩ := internal_twice F L
  let eU := ∑ x ∈ L, (F.neighborFinset x ∩ U).card
  let eV := ∑ x ∈ L, (F.neighborFinset x ∩ V).card
  let eUV := ∑ u ∈ U, (F.neighborFinset u ∩ V).card
  have hU_sum : eUV + eU = 64 := by
    dsimp only [eUV, eU]; rw [sum_flip F L U, ← sum_add_distrib]
    calc
      _ = ∑ _u ∈ U, 8 := sum_congr rfl fun u hu => by
        have hsp := deg_split_three F U V dis u
        have h0 : (F.neighborFinset u ∩ U).card = 0 := card_eq_zero.mpr
          (eq_empty_iff_forall_notMem.mpr fun y hy =>
            ui u hu y (mem_inter.mp hy).2 ((F.mem_neighborFinset u y).mp (mem_inter.mp hy).1))
        have hd8 := hdegU u hu; dsimp only [L]; omega
      _ = 64 := by rw [sum_const, smul_eq_mul, hU]
  have hV_sum : eUV + eV = 56 := by
    dsimp only [eUV, eV]; rw [sum_flip F U V, sum_flip F L V, ← sum_add_distrib]
    calc
      _ = ∑ _v ∈ V, 8 := sum_congr rfl fun v hv => by
        have hsp := deg_split_three F U V dis v
        have h0 : (F.neighborFinset v ∩ V).card = 0 := card_eq_zero.mpr
          (eq_empty_iff_forall_notMem.mpr fun y hy =>
            vi v hv y (mem_inter.mp hy).2 ((F.mem_neighborFinset v y).mp (mem_inter.mp hy).1))
        have hd8 := hdegV v hv; dsimp only [L]; omega
      _ = 56 := by rw [sum_const, smul_eq_mul, hV]
  have hL_sum : eU + eV + 2 * d = 56 := by
    dsimp only [eU, eV]; rw [← hd, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ L, 7 := sum_congr rfl fun x hx => by
        have hsp := deg_split_three F U V dis x
        have hd7 := hdegL x hx; dsimp only [L]; omega
      _ = 56 := by rw [sum_const, smul_eq_mul, hL]
  have heV : eV + d = 24 := by omega
  have heU : eU + d = 32 := by omega
  have hge2 : ∀ x ∈ L, 2 ≤ (F.neighborFinset x ∩ U).card := by
    intro x hx
    have h1 := hgain {x} (singleton_subset_iff.mpr hx) (fun a ha b hb ab => by
      rw [mem_singleton.mp ha, mem_singleton.mp hb] at ab; exact ab.ne rfl)
    simp only [card_singleton, sum_singleton] at h1; omega
  let B2 := L.filter fun x => (F.neighborFinset x ∩ U).card = 2
  have hB2 : B2.card ≤ 2 := by
    refine clique_card_le_two F tf B2 fun x hx y hy xy => ?_
    by_contra no
    have h2 := hgain {x, y}
      (insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp hy).1))
      (fun a ha b hb ab => by
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ab.ne rfl
        · exact no ab
        · exact no ab.symm
        · exact ab.ne rfl)
    rw [card_pair xy, sum_pair xy] at h2
    have hx2 := (mem_filter.mp hx).2
    have hy2 := (mem_filter.mp hy).2
    omega
  have hind_d : ∀ I ⊆ L, (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → 2 * d + I.card ≤ 24 := by
    intro I hIL hi
    have h1 := hgain I hIL hi
    have h2 : 3 * (L \ I).card ≤ (∑ x ∈ L \ I, (F.neighborFinset x ∩ U).card) + B2.card := by
      have hle : (∑ _x ∈ L \ I, 3) ≤
          ∑ x ∈ L \ I, ((F.neighborFinset x ∩ U).card + if x ∈ B2 then 1 else 0) := by
        refine sum_le_sum fun x hx => ?_
        have hxL : x ∈ L := (mem_sdiff.mp hx).1
        have hg := hge2 x hxL
        by_cases hxb : x ∈ B2
        · rw [if_pos hxb]; omega
        · rw [if_neg hxb]
          have hne : (F.neighborFinset x ∩ U).card ≠ 2 := fun eq => hxb (mem_filter.mpr ⟨hxL, eq⟩)
          omega
      rw [sum_const, smul_eq_mul, sum_add_distrib, ← card_filter] at hle
      have hc := card_le_card (show (L \ I).filter (fun x => x ∈ B2) ⊆ B2 from fun _ h => (mem_filter.mp h).2)
      omega
    have hsp := sum_sdiff hIL (f := fun x => (F.neighborFinset x ∩ U).card)
    have hcs := card_sdiff_of_subset hIL
    have hleI := card_le_card hIL
    change (∑ x ∈ L \ I, (F.neighborFinset x ∩ U).card) + (∑ x ∈ I, (F.neighborFinset x ∩ U).card) = eU at hsp
    omega
  let Vp := V.filter fun v => 0 < (F.neighborFinset v ∩ L).card
  have hVp_sub : Vp ⊆ V := filter_subset _ _
  have hVp_ge3 : ∀ v ∈ Vp, 3 ≤ (F.neighborFinset v ∩ L).card := fun v hv =>
    (hV3 v (hVp_sub hv)).resolve_left (by have h := (mem_filter.mp hv).2; dsimp only [L] at h; omega)
  have hVp_ne : Vp.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨v, hv, vx⟩ := hcover x hx
    exact ⟨v, mem_filter.mpr ⟨hv, card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, hx⟩⟩⟩⟩
  have hd_le10 : d ≤ 10 := by
    obtain ⟨v, hv⟩ := hVp_ne
    have h1 := hind_d (F.neighborFinset v ∩ L) inter_subset_right
      (fun x hx y hy => independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    have h3 := hVp_ge3 v hv; omega
  have heV_Vp : (∑ v ∈ Vp, (F.neighborFinset v ∩ L).card) = eV := by
    dsimp only [eV]
    rw [sum_flip F L V, ← sum_sdiff hVp_sub]
    have h0 : (∑ v ∈ V \ Vp, (F.neighborFinset v ∩ L).card) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      by_contra hne
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
    omega
  have hcut_Vp : 22 ≤ 4 * Vp.card + d := by
    have hc := cut_move_BT F bad U V dis ui vi Vp hVp_sub ∅ (empty_subset _)
      (fun _ hx => (notMem_empty _ hx).elim) (fun _ _ _ hx => (notMem_empty _ hx).elim)
    simp only [sum_empty, mul_zero, add_zero] at hc
    have h0 : (∑ v ∈ V \ Vp, (F.neighborFinset v ∩ L).card) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      by_contra hne
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
    have hUVp : (∑ v ∈ Vp, (F.neighborFinset v ∩ U).card) +
        (∑ v ∈ Vp, (F.neighborFinset v ∩ L).card) = 8 * Vp.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _v ∈ Vp, 8 := sum_congr rfl fun v hv => by
          have hsp := deg_split_three F U V dis v
          have hv0' : (F.neighborFinset v ∩ V).card = 0 := card_eq_zero.mpr
            (eq_empty_iff_forall_notMem.mpr fun y hy =>
              vi v (hVp_sub hv) y (mem_inter.mp hy).2 ((F.mem_neighborFinset v y).mp (mem_inter.mp hy).1))
          have hd8 := hdegV v (hVp_sub hv); dsimp only [L]; omega
        _ = 8 * Vp.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change 40 ≤ 2 * (∑ v ∈ Vp, (F.neighborFinset v ∩ U).card) +
      2 * (∑ v ∈ V \ Vp, (F.neighborFinset v ∩ L).card) +
      ∑ x ∈ L, (F.neighborFinset x ∩ L).card at hc
    rw [h0, hd] at hc; omega
  have hVp_ge4 : 4 ≤ Vp.card := by
    by_contra! hlt
    have hd10 : d = 10 := by omega
    have heV14 : eV = 14 := by omega
    have hex : ∃ v ∈ Vp, 5 ≤ (F.neighborFinset v ∩ L).card := by
      by_contra! hall
      have hsum : (∑ v ∈ Vp, (F.neighborFinset v ∩ L).card) ≤ ∑ _v ∈ Vp, 4 :=
        sum_le_sum fun v hv => by have := hall v hv; omega
      rw [heV_Vp, sum_const, smul_eq_mul] at hsum; omega
    obtain ⟨v, hv, hv5⟩ := hex
    have h1 := hind_d (F.neighborFinset v ∩ L) inter_subset_right
      (fun x hx y hy => independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    omega
  have hB_cover : ∀ x ∈ L, ∃ v ∈ Vp, F.Adj v x := by
    intro x hx; obtain ⟨v, hv, vx⟩ := hcover x hx
    exact ⟨v, mem_filter.mpr ⟨hv, card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, hx⟩⟩⟩, vx⟩
  have hB_tight : ∀ v ∈ Vp, (F.neighborFinset v ∩ L).card +
      (U.filter fun u => ∀ x ∈ F.neighborFinset v ∩ L, ¬ F.Adj u x).card = 8 := by
    intro v hv
    have heq : (U.filter fun u => ∀ x ∈ F.neighborFinset v ∩ L, ¬ F.Adj u x) = F.neighborFinset v ∩ U := by
      ext u; simp only [mem_filter, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨huU, hno⟩
        refine ⟨((hrule u huU v (hVp_sub hv)).mpr ?_).symm, huU⟩
        intro x hx vx
        exact hno x ⟨vx, (mem_inter.mp hx).2⟩
          ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1)
      · rintro ⟨vu, huU⟩
        refine ⟨huU, fun x hx ux => ?_⟩
        exact (hrule u huU v (hVp_sub hv)).mp vu.symm x
          (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr ux, hx.2⟩) hx.1
    rw [heq]
    have hsp := deg_split_three F U V dis v
    have hv0' : (F.neighborFinset v ∩ V).card = 0 := card_eq_zero.mpr
      (eq_empty_iff_forall_notMem.mpr fun y hy =>
        vi v (hVp_sub hv) y (mem_inter.mp hy).2 ((F.mem_neighborFinset v y).mp (mem_inter.mp hy).1))
    have hd8 := hdegV v (hVp_sub hv); dsimp only [L]; omega
  have hR_cap : L.card + (U.filter fun u => ∀ x ∈ L, ¬ F.Adj u x).card ≤ 8 := by
    have hemp : (U.filter fun u => ∀ x ∈ L, ¬ F.Adj u x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
      obtain ⟨huU, hno⟩ := mem_filter.mp hu
      have hL0 : (F.neighborFinset u ∩ L).card = 0 := card_eq_zero.mpr
        (eq_empty_iff_forall_notMem.mpr fun x hx =>
          hno x (mem_inter.mp hx).2 ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1))
      have hU0 : (F.neighborFinset u ∩ U).card = 0 := card_eq_zero.mpr
        (eq_empty_iff_forall_notMem.mpr fun y hy =>
          ui u huU y (mem_inter.mp hy).2 ((F.mem_neighborFinset u y).mp (mem_inter.mp hy).1))
      have hVle : (F.neighborFinset u ∩ V).card ≤ 7 := (card_le_card inter_subset_right).trans_eq hV
      have hsp := deg_split_three F U V dis u
      have hd8 := hdegU u huU; dsimp only [L] at hL0; omega
    rw [hemp, card_empty, hL]
  have hLow3 : ∀ T ⊆ L, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      (U.filter fun u => ∀ x ∈ T, ¬ F.Adj u x).card + T.card = 8 →
      T.Nonempty → 3 ≤ T.card := by
    intro T hTL ti hsc hne
    let av := U.filter fun u => ∀ x ∈ T, ¬ F.Adj u x
    have hsub : ∀ x ∈ T, F.neighborFinset x ∩ U ⊆ U \ av := fun x hx u hu =>
      mem_sdiff.mpr ⟨(mem_inter.mp hu).2, fun hav =>
        (mem_filter.mp hav).2 x hx ((F.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm⟩
    have hcard_u : (U \ av).card = T.card := by
      rw [card_sdiff_of_subset (filter_subset _ _), hU]; omega
    have hsum : (∑ x ∈ T, (F.neighborFinset x ∩ U).card) ≤ T.card * T.card := by
      calc _ ≤ ∑ _x ∈ T, T.card := sum_le_sum fun x hx => (card_le_card (hsub x hx)).trans_eq hcard_u
           _ = T.card * T.card := by rw [sum_const, smul_eq_mul]
    have hg := hgain T hTL ti
    have hpos : 1 ≤ T.card := card_pos.mpr hne
    by_contra! hlt
    have h12 : T.card = 1 ∨ T.card = 2 := by omega
    rcases h12 with h1 | h1 <;> rw [h1] at hsum hg <;> omega
  obtain ⟨_, C1, hC1L, hC13, hC1ind, hC1sc, hC1all, hcases⟩ :=
    tight_partition F tf width U Vp L hU (le_of_eq hL) disUL ui hVp_ne
      hVp_ge3 hB_cover hB_tight hR_cap hLow3
  have hclass_bound : ∀ C ⊆ L, 3 ≤ C.card → (∀ x ∈ C, ∀ y ∈ C, ¬ F.Adj x y) →
      (∀ v ∈ Vp, C ⊆ F.neighborFinset v ∩ L ∨ Disjoint C (F.neighborFinset v ∩ L)) →
      let VC := Vp.filter fun v => C ⊆ F.neighborFinset v ∩ L
      (∀ x ∈ C, (F.neighborFinset x ∩ V).card = VC.card) ∧
      2 * (C.card * VC.card) + 2 * (∑ x ∈ C, (F.neighborFinset x ∩ L).card) ≤
        7 * C.card + 4 := by
    intro C hCL hC3 hCind hCall VC
    have hdV : ∀ x ∈ C, (F.neighborFinset x ∩ V).card = VC.card := by
      intro x hx; refine congrArg card ?_; ext v
      simp only [VC, mem_inter, mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨xv, hvV⟩
        have hvVp : v ∈ Vp := mem_filter.mpr ⟨hvV, card_pos.mpr
          ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hCL hx⟩⟩⟩
        refine ⟨hvVp, (hCall v hvVp).resolve_right fun hdis => ?_⟩
        exact disjoint_left.mp hdis hx (mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hCL hx⟩)
      · rintro ⟨hvVp, hsub⟩
        exact ⟨((F.mem_neighborFinset v x).mp (mem_inter.mp (hsub hx)).1).symm, hVp_sub hvVp⟩
    refine ⟨hdV, ?_⟩
    have hg := hgain C hCL hCind
    have hsum7 : (∑ x ∈ C, (F.neighborFinset x ∩ U).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ V).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ L).card) = 7 * C.card := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc _ = ∑ _x ∈ C, 7 := sum_congr rfl fun x hx => by
               have hsp := deg_split_three F U V dis x
               have hd7 := hdegL x (hCL hx); dsimp only [L]; omega
           _ = 7 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsumV : (∑ x ∈ C, (F.neighborFinset x ∩ V).card) = C.card * VC.card := by
      calc _ = ∑ _x ∈ C, VC.card := sum_congr rfl hdV
           _ = C.card * VC.card := by rw [sum_const, smul_eq_mul]
    omega
  rcases hcases with hr1 | ⟨C2, hC2L, hC12dis, hC23, hC2ind, hC2sc, hC2all, hcov12, hU12dis⟩
  · obtain ⟨hdV1, hbd1⟩ := hclass_bound C1 hC1L hC13 hC1ind hC1all
    have hVC1_eq : (Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ L) = Vp := filter_eq_self.mpr hr1
    rw [hVC1_eq] at hdV1 hbd1
    exact regime1_r1 F U V C1 d Vp.card tf dis hL hdegL hgain hcover hd hC1L hC13 hC1ind
      hVp_ge4 hcut_Vp hdV1 hbd1
  · obtain ⟨hdV1, hbd1⟩ := hclass_bound C1 hC1L hC13 hC1ind hC1all
    obtain ⟨hdV2, hbd2⟩ := hclass_bound C2 hC2L hC23 hC2ind hC2all
    let V1 := Vp.filter fun v => C1 ⊆ F.neighborFinset v ∩ L
    let V2 := Vp.filter fun v => C2 ⊆ F.neighborFinset v ∩ L
    have hv1_le4 : V1.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C1.card ≤ C1.card * V1.card := by
        rw [mul_comm]; exact Nat.mul_le_mul_left C1.card hgt
      dsimp only [V1] at hmul; omega
    have hv2_le4 : V2.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C2.card ≤ C2.card * V2.card := by
        rw [mul_comm]; exact Nat.mul_le_mul_left C2.card hgt
      dsimp only [V2] at hmul; omega
    have ha_le : (V1 \ V2).card + C1.card + C2.card ≤ 8 :=
      regime1_r2_ind F U V Vp C1 C2 tf width dis hU ui vi hVp_sub
        hC1L hC2L hC2ind hC1sc hC2all hU12dis
    have hb_le : (V2 \ V1).card + C2.card + C1.card ≤ 8 :=
      regime1_r2_ind F U V Vp C2 C1 tf width dis hU ui vi hVp_sub
        hC2L hC1L hC1ind hC2sc hC1all hU12dis.symm
    have hV12_union : V1 ∪ V2 = Vp := by
      ext v; simp only [V1, V2, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hv => (hcov12 v hv).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩)⟩
    have hVp_split : Vp.card = (V1 \ V2).card + (V2 \ V1).card + (V1 ∩ V2).card := by
      have h1 := card_sdiff_add_card_inter V1 V2
      have h2 := card_sdiff_add_card_inter V2 V1
      have h3 := card_union_add_card_inter V1 V2
      rw [hV12_union] at h3; rw [inter_comm] at h2; omega
    have hV1_split : V1.card = (V1 \ V2).card + (V1 ∩ V2).card := (card_sdiff_add_card_inter V1 V2).symm
    have hs_le8 : C1.card + C2.card ≤ 8 := by
      have := card_le_card (union_subset hC1L hC2L)
      rwa [card_union_of_disjoint hC12dis, hL] at this
    have hgreedy_Vp : 20 ≤ (∑ v ∈ Vp, min (8 - (F.neighborFinset v ∩ L).card)
        (F.neighborFinset v ∩ L).card) + d := by
      have hgreedy := greedy_cut_V F bad U V dis ui vi
      change 40 ≤ 2 * (∑ v ∈ V, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ L).card) +
        ∑ x ∈ L, (F.neighborFinset x ∩ L).card at hgreedy
      rw [hd] at hgreedy
      have hsp := sum_sdiff hVp_sub
        (f := fun v => min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ L).card)
      have h0 : (∑ v ∈ V \ Vp, min (F.neighborFinset v ∩ U).card (F.neighborFinset v ∩ L).card) = 0 := by
        refine sum_eq_zero fun v hv => ?_
        have hL0 : (F.neighborFinset v ∩ L).card = 0 := by
          by_contra hne
          exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
        rw [hL0, min_eq_right (Nat.zero_le _)]
      have heqVp : ∀ v ∈ Vp, (F.neighborFinset v ∩ U).card = 8 - (F.neighborFinset v ∩ L).card := by
        intro v hv
        have hsp' := deg_split_three F U V dis v
        have hv0' : (F.neighborFinset v ∩ V).card = 0 := card_eq_zero.mpr
          (eq_empty_iff_forall_notMem.mpr fun y hy =>
            vi v (hVp_sub hv) y (mem_inter.mp hy).2 ((F.mem_neighborFinset v y).mp (mem_inter.mp hy).1))
        have hd8 := hdegV v (hVp_sub hv); dsimp only [L]; omega
      rw [h0, zero_add] at hsp
      rw [← hsp, sum_congr rfl fun v hv => by rw [heqVp v hv]] at hgreedy
      omega
    by_cases hs7 : 7 ≤ C1.card + C2.card
    · have hc_ge2 : 2 ≤ (V1 ∩ V2).card := by omega
      obtain ⟨v12, hv12⟩ := card_pos.mp (by omega : 0 < (V1 ∩ V2).card)
      have hC12_sub_K : C1 ∪ C2 ⊆ F.neighborFinset v12 ∩ L :=
        union_subset (mem_filter.mp (mem_inter.mp hv12).1).2 (mem_filter.mp (mem_inter.mp hv12).2).2
      have hC12_ind : ∀ x ∈ C1 ∪ C2, ∀ y ∈ C1 ∪ C2, ¬ F.Adj x y := fun x hx y hy =>
        independent_neighbors F tf v12 x (mem_inter.mp (hC12_sub_K hx)).1
          y (mem_inter.mp (hC12_sub_K hy)).1
      have hd_le : d ≤ 7 * (8 - (C1.card + C2.card)) := by
        let Rem := L \ (C1 ∪ C2)
        have hRem_card : Rem.card = 8 - (C1.card + C2.card) := by
          rw [card_sdiff_of_subset (union_subset hC1L hC2L), card_union_of_disjoint hC12dis, hL]
        have hsp := sum_sdiff (union_subset hC1L hC2L) (f := fun x => (F.neighborFinset x ∩ L).card)
        have h1 : (∑ x ∈ C1 ∪ C2, (F.neighborFinset x ∩ L).card) =
            ∑ x ∈ C1 ∪ C2, (F.neighborFinset x ∩ Rem).card := by
          refine sum_congr rfl fun x hx => congrArg card ?_
          ext y; simp only [Rem, mem_inter, mem_sdiff, mem_neighborFinset]
          exact ⟨fun ⟨xy, hyL⟩ => ⟨xy, hyL, fun hy12 => hC12_ind x hx y hy12 xy⟩,
            fun ⟨xy, hyL, _⟩ => ⟨xy, hyL⟩⟩
        rw [h1, sum_flip F (C1 ∪ C2) Rem] at hsp
        have h2 : (∑ x ∈ Rem, (F.neighborFinset x ∩ L).card) ≤ 7 * Rem.card := by
          calc _ ≤ ∑ _x ∈ Rem, 7 := sum_le_sum fun x hx =>
                   (card_le_card inter_subset_left).trans
                     (by rw [card_neighborFinset_eq_degree, hdegL x (sdiff_subset hx)])
               _ = 7 * Rem.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h3 : (∑ x ∈ Rem, (F.neighborFinset x ∩ (C1 ∪ C2)).card) ≤ 7 * Rem.card := by
          calc _ ≤ ∑ _x ∈ Rem, 7 := sum_le_sum fun x hx =>
                   (card_le_card inter_subset_left).trans
                     (by rw [card_neighborFinset_eq_degree, hdegL x (sdiff_subset hx)])
               _ = 7 * Rem.card := by rw [sum_const, smul_eq_mul, mul_comm]
        change (∑ x ∈ Rem, (F.neighborFinset x ∩ L).card) +
          (∑ x ∈ Rem, (F.neighborFinset x ∩ (C1 ∪ C2)).card) =
          ∑ x ∈ L, (F.neighborFinset x ∩ L).card at hsp
        rw [hd] at hsp
        omega
      have hmin_bd : (∑ v ∈ Vp, min (8 - (F.neighborFinset v ∩ L).card) (F.neighborFinset v ∩ L).card) ≤
          4 * (V1 \ V2).card + 4 * (V2 \ V1).card + (8 - (C1.card + C2.card)) * (V1 ∩ V2).card := by
        have hpart : Vp = (V1 \ V2) ∪ (V2 \ V1) ∪ (V1 ∩ V2) := by
          rw [← hV12_union]; ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
        have d12 : Disjoint (V1 \ V2) (V2 \ V1) :=
          disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
        have d13 : Disjoint (V1 \ V2) (V1 ∩ V2) :=
          disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
        have d23 : Disjoint (V2 \ V1) (V1 ∩ V2) :=
          disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
        rw [hpart, sum_union (disjoint_union_left.mpr ⟨d13, d23⟩), sum_union d12]
        have b1 : (∑ v ∈ V1 \ V2, min (8 - (F.neighborFinset v ∩ L).card)
            (F.neighborFinset v ∩ L).card) ≤ 4 * (V1 \ V2).card := by
          calc _ ≤ ∑ _v ∈ V1 \ V2, 4 := sum_le_sum fun _ _ => by omega
               _ = 4 * (V1 \ V2).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have b2 : (∑ v ∈ V2 \ V1, min (8 - (F.neighborFinset v ∩ L).card)
            (F.neighborFinset v ∩ L).card) ≤ 4 * (V2 \ V1).card := by
          calc _ ≤ ∑ _v ∈ V2 \ V1, 4 := sum_le_sum fun _ _ => by omega
               _ = 4 * (V2 \ V1).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have b3 : (∑ v ∈ V1 ∩ V2, min (8 - (F.neighborFinset v ∩ L).card)
            (F.neighborFinset v ∩ L).card) ≤ (8 - (C1.card + C2.card)) * (V1 ∩ V2).card := by
          calc _ ≤ ∑ _v ∈ V1 ∩ V2, (8 - (C1.card + C2.card)) := sum_le_sum fun v hv => by
                   have hsub : C1 ∪ C2 ⊆ F.neighborFinset v ∩ L :=
                     union_subset (mem_filter.mp (mem_inter.mp hv).1).2
                       (mem_filter.mp (mem_inter.mp hv).2).2
                   have hc := card_le_card hsub
                   rw [card_union_of_disjoint hC12dis] at hc; omega
               _ = (8 - (C1.card + C2.card)) * (V1 ∩ V2).card := by
                   rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hs78 : C1.card + C2.card = 7 ∨ C1.card + C2.card = 8 := by omega
      rcases hs78 with hs | hs <;> rw [hs] at hd_le hmin_bd <;> omega
    · have hC1_eq3 : C1.card = 3 := by omega
      have hC2_eq3 : C2.card = 3 := by omega
      exact regime1_r2_s6 F U V Vp C1 C2 d eU eV tf dis hU hV hL ui hdegU hrule hgain hcover
        hVp_sub rfl rfl heV heU hC1L hC2L hC12dis hC1_eq3 hC2_eq3 hC1ind hC2ind hC1sc hC2sc
        hC1all hC2all hcov12 hU12dis hdV1 hdV2
        (by dsimp only [V1, V2, L] at ha_le; omega)
        (by dsimp only [V1, V2, L] at hb_le; omega) hgreedy_Vp


/- Section 3: |L \ R| >= 2 elimination + Unified |R| = 7 Framework (R7Data) +
   Subcase 3a (|U+| >= 7 or |V'+| >= 7) + Active Cut Reduction to (6, 6) -/

lemma l_minus_r_ge2_false (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U V : Finset (Fin 23))
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (width : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8)
    (dis : Disjoint U V) (hU : U.card = 8) (hV : V.card = 7)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (hdegL : ∀ x ∈ (U ∪ V)ᶜ, F.degree x ≤ 7)
    (z1 z2 : Fin 23) (hz1 : z1 ∈ (U ∪ V)ᶜ) (hz2 : z2 ∈ (U ∪ V)ᶜ) (hne : z1 ≠ z2)
    (hz1V : ∀ v ∈ V, ¬ F.Adj v z1) (hz2V : ∀ v ∈ V, ¬ F.Adj v z2) : False := by
  have hz12 : F.Adj z1 z2 := by
    by_contra no
    have hdis : Disjoint V ({z1, z2} : Finset (Fin 23)) :=
      disjoint_left.mpr fun w hw h12 => by
        rcases mem_insert.mp h12 with rfl | h2
        · exact mem_compl.mp hz1 (mem_union_right U hw)
        · rw [mem_singleton.mp h2] at hw; exact mem_compl.mp hz2 (mem_union_right U hw)
    have hind : ∀ x ∈ V ∪ {z1, z2}, ∀ y ∈ V ∪ {z1, z2}, ¬ F.Adj x y := by
      intro x hx y hy xy
      rcases mem_union.mp hx with hxV | hx12 <;> rcases mem_union.mp hy with hyV | hy12
      · exact vi x hxV y hyV xy
      · rcases mem_insert.mp hy12 with rfl | hy2
        · exact hz1V x hxV xy
        · rw [mem_singleton.mp hy2] at xy; exact hz2V x hxV xy
      · rcases mem_insert.mp hx12 with rfl | hx2
        · exact hz1V y hyV xy.symm
        · rw [mem_singleton.mp hx2] at xy; exact hz2V y hyV xy.symm
      · simp only [mem_insert, mem_singleton] at hx12 hy12
        rcases hx12 with rfl | rfl <;> rcases hy12 with rfl | rfl
        · exact xy.ne rfl
        · exact no xy
        · exact no xy.symm
        · exact xy.ne rfl
    have hc := width _ hind
    rw [card_union_of_disjoint hdis, hV, card_pair hne] at hc
    omega
  have hdis_UV2 : Disjoint U (V ∪ {z1, z2}) :=
    disjoint_union_right.mpr ⟨dis, disjoint_left.mpr fun w hw h12 => by
      rcases mem_insert.mp h12 with rfl | h2
      · exact mem_compl.mp hz1 (mem_union_left V hw)
      · rw [mem_singleton.mp h2] at hw; exact mem_compl.mp hz2 (mem_union_left V hw)⟩
  have hp := pinned F bad U (V ∪ {z1, z2}) hdis_UV2
  rw [inside_zero F U ui] at hp
  have hdisV12 : Disjoint V ({z1, z2} : Finset (Fin 23)) :=
    disjoint_left.mpr fun w hw h12 => by
      rcases mem_insert.mp h12 with rfl | h2
      · exact mem_compl.mp hz1 (mem_union_right U hw)
      · rw [mem_singleton.mp h2] at hw; exact mem_compl.mp hz2 (mem_union_right U hw)
  have hint_V12 : (∑ x ∈ V ∪ {z1, z2}, (F.neighborFinset x ∩ (V ∪ {z1, z2})).card) = 2 := by
    rw [inside_join F V {z1, z2} hdisV12, inside_zero F V vi]
    have hcross : (∑ x ∈ V, (F.neighborFinset x ∩ ({z1, z2} : Finset (Fin 23))).card) = 0 :=
      sum_eq_zero fun v hv => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
        have vw := (F.mem_neighborFinset v w).mp (mem_inter.mp hw).1
        rcases mem_insert.mp (mem_inter.mp hw).2 with rfl | h2
        · exact hz1V v hv vw
        · rw [mem_singleton.mp h2] at vw; exact hz2V v hv vw)
    have hpair : (∑ x ∈ ({z1, z2} : Finset (Fin 23)),
        (F.neighborFinset x ∩ ({z1, z2} : Finset (Fin 23))).card) = 2 := by
      rw [sum_pair hne]
      have h1 : F.neighborFinset z1 ∩ {z1, z2} = {z2} := by
        ext w; simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset]
        exact ⟨fun ⟨h, hw⟩ => hw.resolve_left fun eq => F.ne_of_adj h eq.symm,
          by rintro rfl; exact ⟨hz12, Or.inr rfl⟩⟩
      have h2 : F.neighborFinset z2 ∩ {z1, z2} = {z1} := by
        ext w; simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset]
        exact ⟨fun ⟨h, hw⟩ => hw.resolve_right fun eq => F.ne_of_adj h eq.symm,
          by rintro rfl; exact ⟨hz12.symm, Or.inl rfl⟩⟩
      rw [h1, h2, card_singleton, card_singleton]
    omega
  have hcomp_card : (U ∪ (V ∪ {z1, z2}))ᶜ.card = 6 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdis_UV2,
      card_union_of_disjoint hdisV12, hU, hV, card_pair hne]
  have hsum_half : (∑ x ∈ (U ∪ (V ∪ {z1, z2}))ᶜ, F.degree x / 2) ≤ 18 := by
    calc
      _ ≤ ∑ _x ∈ (U ∪ (V ∪ {z1, z2}))ᶜ, 3 := sum_le_sum fun x hx => by
        have hxL : x ∈ (U ∪ V)ᶜ := mem_compl.mpr fun h =>
          mem_compl.mp hx (by
            rcases mem_union.mp h with hu | hv
            · exact mem_union_left _ hu
            · exact mem_union_right _ (mem_union_left _ hv))
        have hd7 := hdegL x hxL
        omega
      _ = 18 := by rw [sum_const, smul_eq_mul, hcomp_card]
  omega

structure R7Data (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] where
  U : Finset (Fin 23)
  Vp : Finset (Fin 23)
  eps : ℕ
  z : Fin 23
  tf : F.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ w, F.Adj x w ∧ F.Adj y w
  bad : ∀ S : Finset (Fin 23),
    (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card
  width : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8
  dis : Disjoint U Vp
  hU : U.card = 8
  hVp : Vp.card = 8
  ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y
  vi : ∀ x ∈ Vp, ∀ y ∈ Vp, ¬ F.Adj x y
  hdegU : ∀ u ∈ U, F.degree u = 8
  heps : eps = 0 ∨ eps = 1
  hdegV0 : eps = 0 → ∀ v ∈ Vp, F.degree v = 8
  hdegV1 : eps = 1 → z ∈ Vp ∧ F.degree z = 7 ∧ (∀ v ∈ Vp, v ≠ z → F.degree v = 8) ∧
    1 ≤ (F.neighborFinset z ∩ (U ∪ Vp)ᶜ).card
  hdegR : ∀ x ∈ (U ∪ Vp)ᶜ, (eps = 0 → 6 ≤ F.degree x) ∧ (eps = 1 → F.degree x = 7) ∧ F.degree x ≤ 7
  hsumR : (∑ x ∈ (U ∪ Vp)ᶜ, F.degree x) = 48 + eps

namespace R7Data

variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj]

def R (D : R7Data F) : Finset (Fin 23) := (D.U ∪ D.Vp)ᶜ
def Uact (D : R7Data F) : Finset (Fin 23) := D.U.filter fun u => 0 < (F.neighborFinset u ∩ D.R).card
def Vact (D : R7Data F) : Finset (Fin 23) := D.Vp.filter fun v => 0 < (F.neighborFinset v ∩ D.R).card

lemma hR (D : R7Data F) : D.R.card = 7 := by
  dsimp only [R]; rw [card_compl, Fintype.card_fin, card_union_of_disjoint D.dis, D.hU, D.hVp]

lemma disUR (D : R7Data F) : Disjoint D.U D.R :=
  disjoint_left.mpr fun _ hu hr => mem_compl.mp hr (mem_union_left D.Vp hu)

lemma disVR (D : R7Data F) : Disjoint D.Vp D.R :=
  disjoint_left.mpr fun _ hv hr => mem_compl.mp hr (mem_union_right D.U hv)

lemma hrule (D : R7Data F) : ∀ u ∈ D.U, ∀ v ∈ D.Vp,
    F.Adj u v ↔ ∀ x ∈ F.neighborFinset u ∩ D.R, ¬ F.Adj v x :=
  rule F D.tf D.sat D.U D.Vp D.dis D.ui D.vi

lemma deg_split (D : R7Data F) (x : Fin 23) :
    (F.neighborFinset x ∩ D.U).card + (F.neighborFinset x ∩ D.Vp).card +
      (F.neighborFinset x ∩ D.R).card = F.degree x :=
  deg_split_three F D.U D.Vp D.dis x

lemma degU_split (D : R7Data F) {u : Fin 23} (hu : u ∈ D.U) :
    (F.neighborFinset u ∩ D.Vp).card + (F.neighborFinset u ∩ D.R).card = 8 := by
  have hsp := D.deg_split u
  have h0 : (F.neighborFinset u ∩ D.U).card = 0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy =>
      D.ui u hu y (mem_inter.mp hy).2 ((F.mem_neighborFinset u y).mp (mem_inter.mp hy).1))
  have hd := D.hdegU u hu; omega

lemma degV_split (D : R7Data F) {v : Fin 23} (hv : v ∈ D.Vp) :
    (F.neighborFinset v ∩ D.U).card + (F.neighborFinset v ∩ D.R).card = F.degree v := by
  have hsp := D.deg_split v
  have h0 : (F.neighborFinset v ∩ D.Vp).card = 0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy =>
      D.vi v hv y (mem_inter.mp hy).2 ((F.mem_neighborFinset v y).mp (mem_inter.mp hy).1))
  omega

  def swap (D : R7Data F) (h0 : D.eps = 0) : R7Data F where
    U := D.Vp
    Vp := D.U
    eps := 0
    z := D.z
    tf := D.tf
    sat := D.sat
    bad := D.bad
    width := D.width
    dis := D.dis.symm
    hU := D.hVp
    hVp := D.hU
    ui := D.vi
    vi := D.ui
    hdegU := D.hdegV0 h0
    heps := Or.inl rfl
    hdegV0 := fun _ => D.hdegU
    hdegV1 := fun h => by omega
    hdegR := fun x hx => by
      rw [union_comm] at hx
      have h := D.hdegR x hx
      exact ⟨fun _ => h.1 h0, fun h1 => by omega, h.2.2⟩
    hsumR := by rw [union_comm, D.hsumR, h0]

  lemma swap_R (D : R7Data F) (h0 : D.eps = 0) : (D.swap h0).R = D.R := by
    dsimp only [R, swap]; rw [union_comm]

  lemma swap_Uact (D : R7Data F) (h0 : D.eps = 0) : (D.swap h0).Uact = D.Vact := by
    ext v; simp only [Uact, Vact, mem_filter, swap_R]; rfl

  lemma swap_Vact (D : R7Data F) (h0 : D.eps = 0) : (D.swap h0).Vact = D.Uact := by
    ext v; simp only [Uact, Vact, mem_filter, swap_R]; rfl

lemma pinned_U (D : R7Data F) (T : Finset (Fin 23)) (hTR : T ⊆ D.R)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    3 * T.card ≤ (∑ x ∈ T, (F.neighborFinset x ∩ D.U).card) + 1 := by
  have disTU : Disjoint T D.U := D.disUR.symm.mono_left hTR
  have disTV : Disjoint T D.Vp := D.disVR.symm.mono_left hTR
  have hp := pinned F D.bad (T ∪ D.U) D.Vp (disjoint_union_left.mpr ⟨disTV, D.dis⟩)
  rw [inside_join F T D.U disTU, inside_zero F T ti, inside_zero F D.U D.ui,
    inside_zero F D.Vp D.vi, union_assoc] at hp
  have hs : (T ∪ (D.U ∪ D.Vp))ᶜ = D.R \ T := by
    ext x; simp only [R, mem_compl, mem_sdiff, mem_union, not_or]; exact and_comm
  rw [hs] at hp
  have hcost : (∑ x ∈ D.R \ T, F.degree x / 2) ≤ 3 * (D.R \ T).card := by
    calc
      _ ≤ ∑ _x ∈ D.R \ T, 3 := sum_le_sum fun x hx => by
        have := (D.hdegR x (mem_sdiff.mp hx).1).2.2; omega
      _ = 3 * (D.R \ T).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hc := card_sdiff_of_subset hTR
  have hle := card_le_card hTR
  rw [D.hR] at hc hle
  omega

lemma pinned_V (D : R7Data F) (T : Finset (Fin 23)) (hTR : T ⊆ D.R)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    3 * T.card ≤ (∑ x ∈ T, (F.neighborFinset x ∩ D.Vp).card) + 1 := by
  have disTU : Disjoint T D.U := D.disUR.symm.mono_left hTR
  have disTV : Disjoint T D.Vp := D.disVR.symm.mono_left hTR
  have hp := pinned F D.bad D.U (T ∪ D.Vp) (disjoint_union_right.mpr ⟨disTU.symm, D.dis⟩)
  rw [inside_zero F D.U D.ui, inside_join F T D.Vp disTV, inside_zero F T ti,
    inside_zero F D.Vp D.vi] at hp
  have hs : (D.U ∪ (T ∪ D.Vp))ᶜ = D.R \ T := by
    ext x; simp only [R, mem_compl, mem_sdiff, mem_union, not_or]; tauto
  rw [hs] at hp
  have hcost : (∑ x ∈ D.R \ T, F.degree x / 2) ≤ 3 * (D.R \ T).card := by
    calc
      _ ≤ ∑ _x ∈ D.R \ T, 3 := sum_le_sum fun x hx => by
        have := (D.hdegR x (mem_sdiff.mp hx).1).2.2; omega
      _ = 3 * (D.R \ T).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hc := card_sdiff_of_subset hTR
  have hle := card_le_card hTR
  rw [D.hR] at hc hle
  omega

lemma dU_ge2 (D : R7Data F) {x : Fin 23} (hx : x ∈ D.R) :
    2 ≤ (F.neighborFinset x ∩ D.U).card := by
  have h := D.pinned_U {x} (singleton_subset_iff.mpr hx) (fun a ha b hb ab => by
    rw [mem_singleton.mp ha, mem_singleton.mp hb] at ab; exact ab.ne rfl)
  simp only [card_singleton, sum_singleton] at h; omega

lemma dV_ge2 (D : R7Data F) {x : Fin 23} (hx : x ∈ D.R) :
    2 ≤ (F.neighborFinset x ∩ D.Vp).card := by
  have h := D.pinned_V {x} (singleton_subset_iff.mpr hx) (fun a ha b hb ab => by
    rw [mem_singleton.mp ha, mem_singleton.mp hb] at ab; exact ab.ne rfl)
  simp only [card_singleton, sum_singleton] at h; omega

lemma B2U_le2 (D : R7Data F) :
    (D.R.filter fun x => (F.neighborFinset x ∩ D.U).card = 2).card ≤ 2 := by
  refine clique_card_le_two F D.tf _ fun x hx y hy xy => ?_
  by_contra no
  have h := D.pinned_U {x, y}
    (insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp hy).1))
    (fun a ha b hb ab => by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ab.ne rfl
      · exact no ab
      · exact no ab.symm
      · exact ab.ne rfl)
  rw [card_pair xy, sum_pair xy] at h
  have hx2 := (mem_filter.mp hx).2
  have hy2 := (mem_filter.mp hy).2
  omega

lemma B2V_le2 (D : R7Data F) :
    (D.R.filter fun x => (F.neighborFinset x ∩ D.Vp).card = 2).card ≤ 2 := by
  refine clique_card_le_two F D.tf _ fun x hx y hy xy => ?_
  by_contra no
  have h := D.pinned_V {x, y}
    (insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp hy).1))
    (fun a ha b hb ab => by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ab.ne rfl
      · exact no ab
      · exact no ab.symm
      · exact ab.ne rfl)
  rw [card_pair xy, sum_pair xy] at h
  have hx2 := (mem_filter.mp hx).2
  have hy2 := (mem_filter.mp hy).2
  omega

lemma hU3 (D : R7Data F) {u : Fin 23} (hu : u ∈ D.U) :
    (F.neighborFinset u ∩ D.R).card = 0 ∨ 3 ≤ (F.neighborFinset u ∩ D.R).card := by
  let T := F.neighborFinset u ∩ D.R
  have hT_ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := fun x hx y hy =>
    independent_neighbors F D.tf u x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hp := D.pinned_V T inter_subset_right hT_ind
  have hsp := D.degU_split hu
  have hup : (∑ x ∈ T, (F.neighborFinset x ∩ D.Vp).card) ≤ T.card * T.card := by
    calc
      _ ≤ ∑ _x ∈ T, T.card := sum_le_sum fun x hx => by
        have hsep := separate_supports F D.tf D.Vp ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1)
        rw [D.hVp] at hsep; dsimp only [T]; omega
      _ = T.card * T.card := by rw [sum_const, smul_eq_mul]
  by_contra! h
  have h12 : T.card = 1 ∨ T.card = 2 := by dsimp only [T]; omega
  rcases h12 with h1 | h1 <;> rw [h1] at hup hp <;> omega

lemma hV3 (D : R7Data F) {v : Fin 23} (hv : v ∈ D.Vp) (hd8 : F.degree v = 8) :
    (F.neighborFinset v ∩ D.R).card = 0 ∨ 3 ≤ (F.neighborFinset v ∩ D.R).card := by
  let T := F.neighborFinset v ∩ D.R
  have hT_ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := fun x hx y hy =>
    independent_neighbors F D.tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hp := D.pinned_U T inter_subset_right hT_ind
  have hsp := D.degV_split hv
  have hup : (∑ x ∈ T, (F.neighborFinset x ∩ D.U).card) ≤ T.card * T.card := by
    calc
      _ ≤ ∑ _x ∈ T, T.card := sum_le_sum fun x hx => by
        have hsep := separate_supports F D.tf D.U ((F.mem_neighborFinset v x).mp (mem_inter.mp hx).1)
        rw [D.hU] at hsep; dsimp only [T]; omega
      _ = T.card * T.card := by rw [sum_const, smul_eq_mul]
  by_contra! h
  have h12 : T.card = 1 ∨ T.card = 2 := by dsimp only [T]; omega
  rcases h12 with h1 | h1 <;> rw [h1] at hup hp <;> omega

lemma edge_counts (D : R7Data F) :
    ∃ dR : ℕ, (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR ∧
      (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24 ∧
      (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24 + D.eps := by
  obtain ⟨dR, hdR⟩ := internal_twice F D.R
  refine ⟨dR, hdR, ?_⟩
  have hU_sum : (∑ u ∈ D.U, (F.neighborFinset u ∩ D.Vp).card) +
      (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) = 64 := by
    rw [sum_flip F D.R D.U, ← sum_add_distrib]
    calc
      _ = ∑ _u ∈ D.U, 8 := sum_congr rfl fun u hu => D.degU_split hu
      _ = 64 := by rw [sum_const, smul_eq_mul, D.hU]
  have hV_sum : (∑ u ∈ D.U, (F.neighborFinset u ∩ D.Vp).card) +
      (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) = 64 - D.eps := by
    rw [sum_flip F D.U D.Vp, sum_flip F D.R D.Vp, ← sum_add_distrib]
    calc
      _ = ∑ v ∈ D.Vp, F.degree v := sum_congr rfl fun v hv => D.degV_split hv
      _ = 64 - D.eps := by
        rcases D.heps with h0 | h1
        · rw [h0]
          calc _ = ∑ _v ∈ D.Vp, 8 := sum_congr rfl (D.hdegV0 h0)
               _ = 64 := by rw [sum_const, smul_eq_mul, D.hVp]
        · obtain ⟨hzV, hz7, hrest, _⟩ := D.hdegV1 h1
          rw [h1, ← add_sum_erase _ _ hzV, hz7]
          have hsum : (∑ v ∈ D.Vp.erase D.z, F.degree v) = 56 := by
            calc _ = ∑ _v ∈ D.Vp.erase D.z, 8 := sum_congr rfl fun v hv =>
                     hrest v (mem_of_mem_erase hv) (ne_of_mem_erase hv)
                 _ = 56 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzV, D.hVp]
          omega
  have hR_sum : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) +
      (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + 2 * dR = 48 + D.eps := by
    rw [← hdR, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ x ∈ D.R, F.degree x := sum_congr rfl fun x _ => D.deg_split x
      _ = 48 + D.eps := D.hsumR
  rcases D.heps with h0 | h1
  · rw [h0] at hV_sum hR_sum ⊢; exact ⟨by omega, by omega⟩
  · rw [h1] at hV_sum hR_sum ⊢; exact ⟨by omega, by omega⟩

lemma bipartite_R (D : R7Data F) :
    ∃ A ⊆ D.R, (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) ∧
      (∀ x ∈ D.R \ A, ∀ y ∈ D.R \ A, ¬ F.Adj x y) := by
  rcases split_or_odd F D.R with hbip | hodd
  · exact hbip
  exfalso
  let P (n : ℕ) := n % 2 = 1 ∧ ∃ c : ℕ → Fin 23, c n = c 0 ∧
    ∀ i < n, c i ∈ D.R ∧ F.Adj (c i) (c (i + 1))
  change ∃ n, P n at hodd
  let n := Nat.find hodd
  obtain ⟨hodd_n, c, hclose, hstep⟩ := (show P n from Nat.find_spec hodd)
  have hmin : ∀ r, P r → n ≤ r := fun r hr => Nat.find_min' hodd hr
  have hn5 : 5 ≤ n := by
    by_contra! hlt
    rcases show n = 1 ∨ n = 3 by omega with h1 | h3
    · have e := (hstep 0 (by omega)).2
      rw [h1] at hclose; exact e.ne hclose.symm
    · have e0 := (hstep 0 (by omega)).2
      have e1 := (hstep 1 (by omega)).2
      have e2 := (hstep 2 (by omega)).2
      rw [show (2 + 1 : ℕ) = n by omega, hclose] at e2
      exact D.tf {c 0, c 1, c 2} (is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
  have hinj : ∀ i < n, ∀ j < n, c i = c j → i = j := by
    intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    by_cases hpar : (j - i) % 2 = 1
    · have hle := hmin (j - i) ⟨hpar, fun k => c (i + k), by
        dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq],
        fun k hk => by dsimp only; rw [show i + (k + 1) = (i + k) + 1 by omega]; exact hstep (i + k) (by omega)⟩
      omega
    · have hle := hmin (n - (j - i)) ⟨by omega,
        fun k => if k ≤ i then c k else c (k + j - i), by
          dsimp only
          have h1 : ¬ n - (j - i) ≤ i := by omega
          rw [if_neg h1, if_pos (Nat.zero_le i), show n - (j - i) + j - i = n by omega, hclose],
        fun k hk => by
          dsimp only
          by_cases hk1 : k < i
          · rw [if_pos hk1.le, if_pos (show k + 1 ≤ i by omega)]; exact hstep k (by omega)
          · by_cases hk2 : k = i
            · subst hk2
              rw [if_pos le_rfl, if_neg (show ¬ k + 1 ≤ k by omega),
                show k + 1 + j - k = j + 1 by omega, heq]
              exact hstep j hj
            · rw [if_neg (show ¬ k ≤ i by omega), if_neg (show ¬ k + 1 ≤ i by omega),
                show k + 1 + j - i = (k + j - i) + 1 by omega]
              exact hstep (k + j - i) (by omega)⟩
      omega
  have hdeg2 : ∀ i < n, 2 ≤ (F.neighborFinset (c i) ∩ D.R).card := by
    intro i hi
    have hsucc := hstep i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hprev := hstep (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega, hclose] at hprev
      have hne1 : c 1 ≠ c (n - 1) := fun eq => by
        have := hinj 1 (by omega) (n - 1) (by omega) eq; omega
      have hsub : ({c 1, c (n - 1)} : Finset (Fin 23)) ⊆ F.neighborFinset (c 0) ∩ D.R :=
        insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hsucc.2, (hstep 1 (by omega)).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hprev.2.symm, hprev.1⟩))
      have hc := card_le_card hsub; rwa [card_pair hne1] at hc
    · have hprev := hstep (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hprev
      by_cases hilast : i + 1 = n
      · have hne1 : c 0 ≠ c (i - 1) := fun eq => by
          have := hinj 0 (by omega) (i - 1) (by omega) eq; omega
        rw [hilast, hclose] at hsucc
        have hsub : ({c 0, c (i - 1)} : Finset (Fin 23)) ⊆ F.neighborFinset (c i) ∩ D.R :=
          insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hsucc.2, (hstep 0 (by omega)).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hprev.2.symm, hprev.1⟩))
        have hc := card_le_card hsub; rwa [card_pair hne1] at hc
      · have hne1 : c (i + 1) ≠ c (i - 1) := fun eq => by
          have := hinj (i + 1) (by omega) (i - 1) (by omega) eq; omega
        have hsub : ({c (i + 1), c (i - 1)} : Finset (Fin 23)) ⊆ F.neighborFinset (c i) ∩ D.R :=
          insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hsucc.2, (hstep (i + 1) (by omega)).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr hprev.2.symm, hprev.1⟩))
        have hc := card_le_card hsub; rwa [card_pair hne1] at hc
  let B2U := D.R.filter fun x => (F.neighborFinset x ∩ D.U).card = 2
  let B2V := D.R.filter fun x => (F.neighborFinset x ∩ D.Vp).card = 2
  have himg_sub : (range n).image c ⊆ B2U ∪ B2V := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have hxR := (hstep i hi').1
    have hsp := D.deg_split (c i)
    have hd7 := (D.hdegR (c i) hxR).2.2
    have hdU := D.dU_ge2 hxR
    have hdV := D.dV_ge2 hxR
    have hdR := hdeg2 i hi'
    by_cases h2 : (F.neighborFinset (c i) ∩ D.U).card = 2
    · exact mem_union_left B2V (mem_filter.mpr ⟨hxR, h2⟩)
    · exact mem_union_right B2U (mem_filter.mpr ⟨hxR, by omega⟩)
  have hc_img : ((range n).image c).card = n := by
    rw [card_image_of_injOn (fun a ha b hb eq => hinj a (mem_range.mp ha) b (mem_range.mp hb) eq),
      card_range]
  have hle := card_le_card himg_sub
  have hunion := card_union_le B2U B2V
  have hbU : B2U.card ≤ 2 := D.B2U_le2
  have hbV : B2V.card ≤ 2 := D.B2V_le2
  omega

lemma dR_le4 (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR) : dR ≤ 4 := by
  obtain ⟨A, hAR, hAi, hBi⟩ := D.bipartite_R
  have hlo := left_over F D.bad D.U D.Vp D.dis D.ui D.vi A hAR
  have heqA : ∀ x ∈ A, F.neighborFinset x ∩ (D.R \ A) = F.neighborFinset x ∩ D.R := by
    intro x hx; ext y; simp only [mem_inter, mem_sdiff, mem_neighborFinset]
    exact ⟨fun ⟨xy, hyR, _⟩ => ⟨xy, hyR⟩, fun ⟨xy, hyR⟩ => ⟨xy, hyR, fun hyA => hAi x hx y hyA xy⟩⟩
  have heqB : ∀ x ∈ D.R \ A, F.neighborFinset x ∩ A = F.neighborFinset x ∩ D.R := by
    intro x hx; ext y; simp only [mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨xy, hyA⟩ => ⟨xy, hAR hyA⟩,
      fun ⟨xy, hyR⟩ => ⟨xy, by by_contra hno; exact hBi x hx y (mem_sdiff.mpr ⟨hyR, hno⟩) xy⟩⟩
  have hsp := sum_sdiff hAR (f := fun x => (F.neighborFinset x ∩ D.R).card)
  have h1 : (∑ x ∈ A, (F.neighborFinset x ∩ (D.R \ A)).card) =
      ∑ x ∈ A, (F.neighborFinset x ∩ D.R).card :=
    sum_congr rfl fun x hx => congrArg card (heqA x hx)
  have h2 : (∑ x ∈ D.R \ A, (F.neighborFinset x ∩ D.R).card) =
      ∑ x ∈ A, (F.neighborFinset x ∩ (D.R \ A)).card := by
    rw [← sum_congr rfl fun x hx => congrArg card (heqB x hx), sum_flip F (D.R \ A) A]
  change 40 + 2 * (∑ x ∈ A, (F.neighborFinset x ∩ (D.R \ A)).card) ≤ ∑ x ∈ D.R, F.degree x at hlo
  have hsum : (∑ x ∈ D.R, F.degree x) = 48 + D.eps := D.hsumR
  rw [hsum] at hlo
  rcases D.heps with h0 | h1'
  · rw [h0] at hlo; omega
  · rw [h1'] at hlo; omega

lemma gain_V (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24)
    {x : Fin 23} (hx : x ∈ D.R) :
    F.degree x + ∑ v ∈ D.Vp \ F.neighborFinset x,
      (2 * (F.neighborFinset v ∩ D.R).card - F.degree v) ≤
      4 + 2 * (F.neighborFinset x ∩ D.U).card := by
  let B := (D.Vp \ F.neighborFinset x).filter fun v =>
    (F.neighborFinset v ∩ D.U).card < (F.neighborFinset v ∩ D.R).card
  have hBV : B ⊆ D.Vp := (filter_subset _ _).trans sdiff_subset
  have hnoBT : ∀ v ∈ B, ∀ y ∈ ({x} : Finset (Fin 23)), ¬ F.Adj v y := fun v hv y hy vy => by
    rw [mem_singleton.mp hy] at vy
    exact (mem_sdiff.mp (mem_filter.mp hv).1).2 ((F.mem_neighborFinset x v).mpr vy.symm)
  have hc := cut_move_BT F D.bad D.U D.Vp D.dis D.ui D.vi B hBV {x} (singleton_subset_iff.mpr hx)
    (fun a ha b hb ab => by rw [mem_singleton.mp ha, mem_singleton.mp hb] at ab; exact ab.ne rfl)
    hnoBT
  simp only [sum_singleton] at hc
  change 40 + 2 * (F.neighborFinset x ∩ D.Vp).card + 2 * (F.neighborFinset x ∩ D.R).card ≤
    2 * (∑ v ∈ B, (F.neighborFinset v ∩ D.U).card) +
    2 * (∑ v ∈ D.Vp \ B, (F.neighborFinset v ∩ D.R).card) +
    2 * (F.neighborFinset x ∩ D.U).card + ∑ y ∈ D.R, (F.neighborFinset y ∩ D.R).card at hc
  have hsum_V : (∑ v ∈ D.Vp \ B, (F.neighborFinset v ∩ D.R).card) +
      (∑ v ∈ B, (F.neighborFinset v ∩ D.R).card) = 24 - dR := by
    rw [sum_sdiff hBV, ← sum_flip F D.R D.Vp]; omega
  have hdiff : (∑ v ∈ B, (F.neighborFinset v ∩ D.U).card) +
      (∑ v ∈ B, (2 * (F.neighborFinset v ∩ D.R).card - F.degree v)) =
      ∑ v ∈ B, (F.neighborFinset v ∩ D.R).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hlt := (mem_filter.mp hv).2
    have hsp := D.degV_split (hBV hv)
    omega
  have hsum_eq : (∑ v ∈ D.Vp \ F.neighborFinset x,
      (2 * (F.neighborFinset v ∩ D.R).card - F.degree v)) =
      ∑ v ∈ B, (2 * (F.neighborFinset v ∩ D.R).card - F.degree v) := by
    rw [← sum_sdiff (filter_subset (fun v => (F.neighborFinset v ∩ D.U).card <
      (F.neighborFinset v ∩ D.R).card) (D.Vp \ F.neighborFinset x))]
    have h0 : (∑ v ∈ (D.Vp \ F.neighborFinset x) \ B,
        (2 * (F.neighborFinset v ∩ D.R).card - F.degree v)) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      have hv1 := (mem_sdiff.mp hv).1
      have hge : ¬ (F.neighborFinset v ∩ D.U).card < (F.neighborFinset v ∩ D.R).card :=
        fun hlt => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hv1, hlt⟩)
      have hsp := D.degV_split (mem_sdiff.mp hv1).1
      omega
    dsimp only [B] at h0 ⊢; omega
  have hsp_x := D.deg_split x
  rw [hdR] at hc
  omega

lemma gain_U (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24 + D.eps)
    {x : Fin 23} (hx : x ∈ D.R) :
    F.degree x + ∑ u ∈ D.U \ F.neighborFinset x,
      (2 * (F.neighborFinset u ∩ D.R).card - 8) ≤
      4 + D.eps + 2 * (F.neighborFinset x ∩ D.Vp).card := by
  let B := (D.U \ F.neighborFinset x).filter fun u =>
    (F.neighborFinset u ∩ D.Vp).card < (F.neighborFinset u ∩ D.R).card
  have hBU : B ⊆ D.U := (filter_subset _ _).trans sdiff_subset
  have hnoBT : ∀ u ∈ B, ∀ y ∈ ({x} : Finset (Fin 23)), ¬ F.Adj u y := fun u hu y hy uy => by
    rw [mem_singleton.mp hy] at uy
    exact (mem_sdiff.mp (mem_filter.mp hu).1).2 ((F.mem_neighborFinset x u).mpr uy.symm)
  have hx' : x ∈ (D.Vp ∪ D.U)ᶜ := by rw [union_comm]; exact hx
  have hc := cut_move_BT F D.bad D.Vp D.U D.dis.symm D.vi D.ui B hBU {x} (singleton_subset_iff.mpr hx')
    (fun a ha b hb ab => by rw [mem_singleton.mp ha, mem_singleton.mp hb] at ab; exact ab.ne rfl)
    hnoBT
  simp only [sum_singleton, union_comm D.Vp D.U] at hc
  change 40 + 2 * (F.neighborFinset x ∩ D.U).card + 2 * (F.neighborFinset x ∩ D.R).card ≤
    2 * (∑ u ∈ B, (F.neighborFinset u ∩ D.Vp).card) +
    2 * (∑ u ∈ D.U \ B, (F.neighborFinset u ∩ D.R).card) +
    2 * (F.neighborFinset x ∩ D.Vp).card + ∑ y ∈ D.R, (F.neighborFinset y ∩ D.R).card at hc
  have hsum_U : (∑ u ∈ D.U \ B, (F.neighborFinset u ∩ D.R).card) +
      (∑ u ∈ B, (F.neighborFinset u ∩ D.R).card) = 24 + D.eps - dR := by
    rw [sum_sdiff hBU, ← sum_flip F D.R D.U]; omega
  have hdiff : (∑ u ∈ B, (F.neighborFinset u ∩ D.Vp).card) +
      (∑ u ∈ B, (2 * (F.neighborFinset u ∩ D.R).card - 8)) =
      ∑ u ∈ B, (F.neighborFinset u ∩ D.R).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hlt := (mem_filter.mp hu).2
    have hsp := D.degU_split (hBU hu)
    omega
  have hsum_eq : (∑ u ∈ D.U \ F.neighborFinset x,
      (2 * (F.neighborFinset u ∩ D.R).card - 8)) =
      ∑ u ∈ B, (2 * (F.neighborFinset u ∩ D.R).card - 8) := by
    rw [← sum_sdiff (filter_subset (fun u => (F.neighborFinset u ∩ D.Vp).card <
      (F.neighborFinset u ∩ D.R).card) (D.U \ F.neighborFinset x))]
    have h0 : (∑ u ∈ (D.U \ F.neighborFinset x) \ B,
        (2 * (F.neighborFinset u ∩ D.R).card - 8)) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      have hu1 := (mem_sdiff.mp hu).1
      have hge : ¬ (F.neighborFinset u ∩ D.Vp).card < (F.neighborFinset u ∩ D.R).card :=
        fun hlt => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hu1, hlt⟩)
      have hsp := D.degU_split (mem_sdiff.mp hu1).1
      omega
    dsimp only [B] at h0 ⊢; omega
  have hsp_x := D.deg_split x
  rw [hdR] at hc
  omega

lemma up_vp_ge5 (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24 + D.eps) :
    44 + D.eps ≤ 8 * D.Uact.card + 2 * dR ∧ 44 + D.eps ≤ 8 * D.Vact.card + 2 * dR ∧
    5 ≤ D.Uact.card ∧ 5 ≤ D.Vact.card := by
  have hd4 := D.dR_le4 hdR
  have hVp_bd : 44 + D.eps ≤ 8 * D.Vact.card + 2 * dR := by
    have hc := cut_move_BT F D.bad D.U D.Vp D.dis D.ui D.vi D.Vact (filter_subset _ _) ∅
      (empty_subset _) (fun _ h => (notMem_empty _ h).elim) (fun _ _ _ h => (notMem_empty _ h).elim)
    simp only [sum_empty, mul_zero, add_zero] at hc
    change 40 ≤ 2 * (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.U).card) +
      2 * (∑ v ∈ D.Vp \ D.Vact, (F.neighborFinset v ∩ D.R).card) +
      ∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card at hc
    have h0 : (∑ v ∈ D.Vp \ D.Vact, (F.neighborFinset v ∩ D.R).card) = 0 :=
      sum_eq_zero fun v hv => by
        by_contra hne
        exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
    have hsum_R : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) + dR = 24 := by
      have hsp := sum_sdiff (filter_subset (fun v => 0 < (F.neighborFinset v ∩ D.R).card) D.Vp)
        (f := fun v => (F.neighborFinset v ∩ D.R).card)
      rw [← sum_flip F D.R D.Vp] at hsp
      change (∑ v ∈ D.Vp \ D.Vact, (F.neighborFinset v ∩ D.R).card) +
        (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) = _ at hsp
      omega
    have hdeg_Vact : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.U).card) +
        (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) + D.eps = 8 * D.Vact.card := by
      have hsum_deg : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.U).card) +
          (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) = ∑ v ∈ D.Vact, F.degree v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v hv => D.degV_split (mem_filter.mp hv).1
      rw [hsum_deg]
      rcases D.heps with h0' | h1'
      · rw [h0', add_zero]
        calc _ = ∑ _v ∈ D.Vact, 8 := sum_congr rfl fun v hv => D.hdegV0 h0' v (mem_filter.mp hv).1
             _ = 8 * D.Vact.card := by rw [sum_const, smul_eq_mul, mul_comm]
      · obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1'
        have hzAct : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
        rw [h1', ← add_sum_erase _ _ hzAct, hz7]
        have hs : (∑ v ∈ D.Vact.erase D.z, F.degree v) = 8 * (D.Vact.card - 1) := by
          calc _ = ∑ _v ∈ D.Vact.erase D.z, 8 := sum_congr rfl fun v hv =>
                   hrest v (mem_filter.mp (mem_of_mem_erase hv)).1 (ne_of_mem_erase hv)
               _ = 8 * (D.Vact.card - 1) := by
                   rw [sum_const, smul_eq_mul, card_erase_of_mem hzAct, mul_comm]
        have hpos := card_pos.mpr ⟨D.z, hzAct⟩
        omega
    rw [h0, hdR] at hc
    omega
  have hUp_bd : 44 + D.eps ≤ 8 * D.Uact.card + 2 * dR := by
    have hc := cut_move_BT F D.bad D.Vp D.U D.dis.symm D.vi D.ui D.Uact (filter_subset _ _) ∅
      (empty_subset _) (fun _ h => (notMem_empty _ h).elim) (fun _ _ _ h => (notMem_empty _ h).elim)
    simp only [sum_empty, mul_zero, add_zero, union_comm D.Vp D.U] at hc
    change 40 ≤ 2 * (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vp).card) +
      2 * (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ D.R).card) +
      ∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card at hc
    have h0 : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ D.R).card) = 0 :=
      sum_eq_zero fun u hu => by
        by_contra hne
        exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, Nat.pos_of_ne_zero hne⟩)
    have hsum_R : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) + dR = 24 + D.eps := by
      have hsp := sum_sdiff (filter_subset (fun u => 0 < (F.neighborFinset u ∩ D.R).card) D.U)
        (f := fun u => (F.neighborFinset u ∩ D.R).card)
      rw [← sum_flip F D.R D.U] at hsp
      change (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ D.R).card) +
        (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) = _ at hsp
      omega
    have hdeg_Uact : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vp).card) +
        (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) = 8 * D.Uact.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _u ∈ D.Uact, 8 := sum_congr rfl fun u hu => D.degU_split (mem_filter.mp hu).1
        _ = 8 * D.Uact.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [h0, hdR] at hc
    omega
  exact ⟨hUp_bd, hVp_bd, by omega, by omega⟩

/- The Killer Active-Cut: S = Uact ∪ Vact gives
   20 + eps + 8*(|Uact| + |Vact|) <= 2*|Uact|*|Vact| + 40 + 2*dR -/
lemma active_cut (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24 + D.eps) :
    20 + D.eps + 8 * (D.Uact.card + D.Vact.card) ≤
      2 * (D.Uact.card * D.Vact.card) + 40 + 2 * dR := by
  let U0 := D.U \ D.Uact
  let V0 := D.Vp \ D.Vact
  have hUsub : D.Uact ⊆ D.U := filter_subset _ _
  have hVsub : D.Vact ⊆ D.Vp := filter_subset _ _
  have hU0_card : U0.card + D.Uact.card = 8 := by
    rw [card_sdiff_of_subset hUsub, D.hU]; have hle := card_le_card hUsub; rw [D.hU] at hle; omega
  have hV0_card : V0.card + D.Vact.card = 8 := by
    rw [card_sdiff_of_subset hVsub, D.hVp]; have hle := card_le_card hVsub; rw [D.hVp] at hle; omega
  have hU0_R : ∀ u ∈ U0, ∀ x ∈ D.R, ¬ F.Adj u x := fun u hu x hx ux =>
    (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr ux, hx⟩⟩⟩)
  have hV0_R : ∀ v ∈ V0, ∀ x ∈ D.R, ¬ F.Adj v x := fun v hv x hx vx =>
    (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, hx⟩⟩⟩)
  have hU0_allV : ∀ u ∈ U0, ∀ v ∈ D.Vp, F.Adj u v := fun u hu v hv =>
    (D.hrule u (mem_sdiff.mp hu).1 v hv).mpr fun x hx _ =>
      hU0_R u hu x (mem_inter.mp hx).2 ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1)
  have hV0_allU : ∀ u ∈ D.U, ∀ v ∈ V0, F.Adj u v := fun u hu v hv =>
    (D.hrule u hu v (mem_sdiff.mp hv).1).mpr fun x hx => hV0_R v hv x (mem_inter.mp hx).2
  let S := D.Uact ∪ D.Vact
  have disUVa : Disjoint D.Uact D.Vact := D.dis.mono hUsub hVsub
  have hSc : Sᶜ = U0 ∪ V0 ∪ D.R := by
    ext x; simp only [S, U0, V0, R, mem_compl, mem_union, mem_sdiff]
    by_cases hxU : x ∈ D.U
    · have nxV : x ∉ D.Vp := fun h => disjoint_left.mp D.dis hxU h
      have nxVa : x ∉ D.Vact := fun h => nxV (hVsub h)
      tauto
    · have nxUa : x ∉ D.Uact := fun h => hxU (hUsub h)
      tauto
  have dU0V0 : Disjoint U0 V0 := D.dis.mono sdiff_subset sdiff_subset
  have dU0R : Disjoint U0 D.R := D.disUR.mono_left sdiff_subset
  have dV0R : Disjoint V0 D.R := D.disVR.mono_left sdiff_subset
  have hint_S : (∑ x ∈ S, (F.neighborFinset x ∩ S).card) =
      2 * (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vact).card) := by
    dsimp only [S]; rw [inside_join F D.Uact D.Vact disUVa,
      inside_zero F D.Uact (fun a ha b hb => D.ui a (hUsub ha) b (hUsub hb)),
      inside_zero F D.Vact (fun a ha b hb => D.vi a (hVsub ha) b (hVsub hb))]
    omega
  have hint_Sc : (∑ x ∈ Sᶜ, (F.neighborFinset x ∩ Sᶜ).card) =
      2 * (U0.card * V0.card) + 2 * dR := by
    rw [hSc, inside_join F (U0 ∪ V0) D.R (disjoint_union_left.mpr ⟨dU0R, dV0R⟩),
      inside_join F U0 V0 dU0V0,
      inside_zero F U0 (fun a ha b hb => D.ui a (sdiff_subset ha) b (sdiff_subset hb)),
      inside_zero F V0 (fun a ha b hb => D.vi a (sdiff_subset ha) b (sdiff_subset hb)), hdR]
    have hUV0 : (∑ u ∈ U0, (F.neighborFinset u ∩ V0).card) = U0.card * V0.card := by
      calc
        _ = ∑ _u ∈ U0, V0.card := sum_congr rfl fun u hu => by
          rw [inter_eq_right.mpr fun v hv => (F.mem_neighborFinset u v).mpr (hU0_allV u hu v (sdiff_subset hv))]
        _ = U0.card * V0.card := by rw [sum_const, smul_eq_mul]
    have hzero : (∑ x ∈ U0 ∪ V0, (F.neighborFinset x ∩ D.R).card) = 0 :=
      sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => by
        rcases mem_union.mp hx with hu | hv
        · exact hU0_R x hu y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
        · exact hV0_R x hv y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1))
    omega
  have heUV_tot : (∑ u ∈ D.U, (F.neighborFinset u ∩ D.Vp).card) +
      (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) = 64 := by
    rw [sum_flip F D.R D.U, ← sum_add_distrib]
    calc _ = ∑ _u ∈ D.U, 8 := sum_congr rfl fun u hu => D.degU_split hu
         _ = 64 := by rw [sum_const, smul_eq_mul, D.hU]
  have heUV_split : (∑ u ∈ D.U, (F.neighborFinset u ∩ D.Vp).card) =
      (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vact).card) +
      D.Uact.card * V0.card + U0.card * 8 := by
    rw [← sum_sdiff hUsub]
    have h1 : (∑ u ∈ U0, (F.neighborFinset u ∩ D.Vp).card) = U0.card * 8 := by
      calc _ = ∑ _u ∈ U0, 8 := sum_congr rfl fun u hu => by
               rw [inter_eq_right.mpr fun v hv => (F.mem_neighborFinset u v).mpr (hU0_allV u hu v hv), D.hVp]
           _ = U0.card * 8 := by rw [sum_const, smul_eq_mul]
    have h2 : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vp).card) =
        (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vact).card) + D.Uact.card * V0.card := by
      have hVp_eq : D.Vp = D.Vact ∪ V0 := (union_sdiff_of_subset hVsub).symm
      have hdisV : Disjoint D.Vact V0 := disjoint_sdiff_self_right
      calc
        _ = ∑ u ∈ D.Uact, ((F.neighborFinset u ∩ D.Vact).card + V0.card) :=
          sum_congr rfl fun u hu => by
            conv_lhs => rw [hVp_eq, inter_union_distrib_left]
            rw [card_union_of_disjoint (hdisV.mono inter_subset_right inter_subset_right),
              inter_eq_right.mpr fun v hv => (F.mem_neighborFinset u v).mpr (hV0_allU u (hUsub hu) v hv)]
        _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    change (∑ u ∈ U0, (F.neighborFinset u ∩ D.Vp).card) +
      (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.Vp).card) = _
    omega
  have hcut := cut_internal F D.bad S
  have hprod : D.Uact.card * D.Vact.card + D.Uact.card * V0.card + U0.card * 8 = 64 := by
    have h1 : D.Uact.card * D.Vact.card + D.Uact.card * V0.card = D.Uact.card * 8 := by
      rw [← Nat.mul_add, add_comm D.Vact.card V0.card, hV0_card]
    have h2 : D.Uact.card * 8 + U0.card * 8 = 64 := by
      rw [← Nat.add_mul, add_comm D.Uact.card U0.card, hU0_card]
    omega
  have hprod0 : U0.card * V0.card + D.Uact.card * V0.card + U0.card * D.Vact.card +
      D.Uact.card * D.Vact.card = 64 := by
    have h1 : U0.card * V0.card + U0.card * D.Vact.card = U0.card * 8 := by
      rw [← Nat.mul_add, hV0_card]
    omega
  have hprod_sum : D.Uact.card * V0.card + U0.card * D.Vact.card + 2 * (D.Uact.card * D.Vact.card) =
      8 * (D.Uact.card + D.Vact.card) := by
    have h1 : D.Uact.card * V0.card + D.Uact.card * D.Vact.card = 8 * D.Uact.card := by
      rw [← Nat.mul_add, hV0_card, mul_comm]
    have h2 : U0.card * D.Vact.card + D.Uact.card * D.Vact.card = 8 * D.Vact.card := by
      rw [← Nat.add_mul, hU0_card, mul_comm]
    omega
  omega

/- Subcase 3a: |Uact| >= 7 is impossible for BOTH eps = 0 and eps = 1 -/
lemma r7_up_ge7_false (D : R7Data F) (hUp7 : 7 ≤ D.Uact.card) : False := by
  obtain ⟨dR, hdR, heV, heU⟩ := D.edge_counts
  have hd4 := D.dR_le4 hdR
  obtain ⟨_, hVp_bd, _, hVp5⟩ := D.up_vp_ge5 hdR heV heU
  let B := D.Vp.filter fun v => F.degree v = 8 ∧ 0 < (F.neighborFinset v ∩ D.R).card
  have hB_sub : B ⊆ D.Vp := filter_subset _ _
  have hB_ge3 : ∀ v ∈ B, 3 ≤ (F.neighborFinset v ∩ D.R).card := fun v hv =>
    (D.hV3 (hB_sub hv) (mem_filter.mp hv).2.1).resolve_left (by have := (mem_filter.mp hv).2.2; omega)
  have hB_cover : ∀ x ∈ D.R, ∃ v ∈ B, F.Adj v x := by
    intro x hx
    have hd2 := D.dV_ge2 hx
    rcases D.heps with h0 | h1
    · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset x ∩ D.Vp).card)
      have hvV := (mem_inter.mp hv).2
      have vx := ((F.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
      exact ⟨v, mem_filter.mpr ⟨hvV, D.hdegV0 h0 v hvV,
        card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, hx⟩⟩⟩, vx⟩
    · obtain ⟨_, _, hrest, _⟩ := D.hdegV1 h1
      have hne : ((F.neighborFinset x ∩ D.Vp).erase D.z).Nonempty := by
        apply card_pos.mp
        by_cases hzm : D.z ∈ F.neighborFinset x ∩ D.Vp
        · rw [card_erase_of_mem hzm]; omega
        · rw [erase_eq_of_notMem hzm]; omega
      obtain ⟨v, hv⟩ := hne
      have hvV := (mem_inter.mp (mem_of_mem_erase hv)).2
      have vx := ((F.mem_neighborFinset x v).mp (mem_inter.mp (mem_of_mem_erase hv)).1).symm
      exact ⟨v, mem_filter.mpr ⟨hvV, hrest v hvV (ne_of_mem_erase hv),
        card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, hx⟩⟩⟩, vx⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [D.hR]; decide : 0 < D.R.card)
    obtain ⟨v, hv, _⟩ := hB_cover x hx; exact ⟨v, hv⟩
  have hB_card : B.card + D.eps = D.Vact.card := by
    rcases D.heps with h0 | h1
    · rw [h0, add_zero]; refine congrArg card ?_; ext v
      simp only [B, Vact, mem_filter]; exact ⟨fun ⟨hv, _, hp⟩ => ⟨hv, hp⟩,
        fun ⟨hv, hp⟩ => ⟨hv, D.hdegV0 h0 v hv, hp⟩⟩
    · obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
      have hEq : D.Vact = insert D.z B := by
        ext v; simp only [B, Vact, mem_insert, mem_filter]
        constructor
        · rintro ⟨hv, hp⟩
          by_cases eq : v = D.z
          · exact Or.inl eq
          · exact Or.inr ⟨hv, hrest v hv eq, hp⟩
        · rintro (rfl | ⟨hv, _, hp⟩)
          · exact ⟨hzV, hzpos⟩
          · exact ⟨hv, hp⟩
      have hnot : D.z ∉ B := fun h => by have := (mem_filter.mp h).2.1; omega
      rw [hEq, card_insert_of_notMem hnot, h1]
  have hB_tight : ∀ v ∈ B, (F.neighborFinset v ∩ D.R).card +
      (D.U.filter fun u => ∀ x ∈ F.neighborFinset v ∩ D.R, ¬ F.Adj u x).card = 8 := by
    intro v hv
    have heq : (D.U.filter fun u => ∀ x ∈ F.neighborFinset v ∩ D.R, ¬ F.Adj u x) =
        F.neighborFinset v ∩ D.U := by
      ext u; simp only [mem_filter, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨huU, hno⟩
        refine ⟨((D.hrule u huU v (hB_sub hv)).mpr ?_).symm, huU⟩
        intro x hx vx; exact hno x ⟨vx, (mem_inter.mp hx).2⟩ ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1)
      · rintro ⟨vu, huU⟩
        exact ⟨huU, fun x hx ux => (D.hrule u huU v (hB_sub hv)).mp vu.symm x
          (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr ux, hx.2⟩) hx.1⟩
    rw [heq]
    have hsp := D.degV_split (hB_sub hv)
    have hd8 := (mem_filter.mp hv).2.1; omega
  have hR_cap : D.R.card + (D.U.filter fun u => ∀ x ∈ D.R, ¬ F.Adj u x).card ≤ 8 := by
    have hsub : (D.U.filter fun u => ∀ x ∈ D.R, ¬ F.Adj u x) ⊆ D.U \ D.Uact := fun u hu => by
      obtain ⟨huU, hno⟩ := mem_filter.mp hu
      refine mem_sdiff.mpr ⟨huU, fun ha => ?_⟩
      obtain ⟨x, hx⟩ := card_pos.mp (mem_filter.mp ha).2
      exact hno x (mem_inter.mp hx).2 ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1)
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (show D.Uact ⊆ D.U from filter_subset _ _), D.hU] at hc
    rw [D.hR]; omega
  have hLow3 : ∀ T ⊆ D.R, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      (D.U.filter fun u => ∀ x ∈ T, ¬ F.Adj u x).card + T.card = 8 →
      T.Nonempty → 3 ≤ T.card := by
    intro T hTR ti hsc hne
    let av := D.U.filter fun u => ∀ x ∈ T, ¬ F.Adj u x
    have hsub : ∀ x ∈ T, F.neighborFinset x ∩ D.U ⊆ D.U \ av := fun x hx u hu =>
      mem_sdiff.mpr ⟨(mem_inter.mp hu).2, fun hav =>
        (mem_filter.mp hav).2 x hx ((F.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm⟩
    have hcu : (D.U \ av).card = T.card := by rw [card_sdiff_of_subset (filter_subset _ _), D.hU]; omega
    have hsum : (∑ x ∈ T, (F.neighborFinset x ∩ D.U).card) ≤ T.card * T.card := by
      calc _ ≤ ∑ _x ∈ T, T.card := sum_le_sum fun x hx => (card_le_card (hsub x hx)).trans_eq hcu
           _ = T.card * T.card := by rw [sum_const, smul_eq_mul]
    have hp := D.pinned_U T hTR ti
    have hpos : 1 ≤ T.card := card_pos.mpr hne
    by_contra! hlt
    rcases show T.card = 1 ∨ T.card = 2 by omega with h1 | h1 <;> rw [h1] at hsum hp <;> omega
  obtain ⟨_, C1, hC1R, hC13, hC1ind, hC1sc, hC1all, hcases⟩ :=
    tight_partition F D.tf D.width D.U B D.R D.hU (by rw [D.hR]; decide) D.disUR D.ui hB_ne
      hB_ge3 hB_cover hB_tight hR_cap hLow3
  have hclass_bd : ∀ C ⊆ D.R, 3 ≤ C.card → (∀ x ∈ C, ∀ y ∈ C, ¬ F.Adj x y) →
      (∀ v ∈ B, C ⊆ F.neighborFinset v ∩ D.R ∨ Disjoint C (F.neighborFinset v ∩ D.R)) →
      let BC := B.filter fun v => C ⊆ F.neighborFinset v ∩ D.R
      (∀ x ∈ C, (F.neighborFinset x ∩ B).card = BC.card) ∧
      C.card * BC.card + (∑ x ∈ C, (F.neighborFinset x ∩ (D.Vp \ B)).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ D.R).card) ≤ 4 * C.card + 1 := by
    intro C hCR hC3 hCind hCall BC
    have hdB : ∀ x ∈ C, (F.neighborFinset x ∩ B).card = BC.card := by
      intro x hx; refine congrArg card ?_; ext v
      simp only [BC, mem_inter, mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨xv, hvB⟩
        refine ⟨hvB, (hCall v hvB).resolve_right fun hdis => ?_⟩
        exact disjoint_left.mp hdis hx (mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hCR hx⟩)
      · rintro ⟨hvB, hsub⟩
        exact ⟨((F.mem_neighborFinset v x).mp (mem_inter.mp (hsub hx)).1).symm, hvB⟩
    refine ⟨hdB, ?_⟩
    have hp := D.pinned_U C hCR hCind
    have hsplit_V : ∀ x ∈ C, (F.neighborFinset x ∩ D.Vp).card =
        BC.card + (F.neighborFinset x ∩ (D.Vp \ B)).card := fun x hx => by
      have hVp_eq : D.Vp = B ∪ (D.Vp \ B) := (union_sdiff_of_subset hB_sub).symm
      conv_lhs => rw [hVp_eq, inter_union_distrib_left]
      rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right),
        hdB x hx]
    have hsum7 : (∑ x ∈ C, (F.neighborFinset x ∩ D.U).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ D.Vp).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ D.R).card) ≤ 7 * C.card := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc _ ≤ ∑ _x ∈ C, 7 := sum_le_sum fun x hx => by
               have hsp := D.deg_split x; have hd7 := (D.hdegR x (hCR hx)).2.2; omega
           _ = 7 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsumV : (∑ x ∈ C, (F.neighborFinset x ∩ D.Vp).card) =
        C.card * BC.card + ∑ x ∈ C, (F.neighborFinset x ∩ (D.Vp \ B)).card := by
      rw [sum_congr rfl hsplit_V, sum_add_distrib, sum_const, smul_eq_mul]
    omega
  rcases hcases with hr1 | ⟨C2, hC2R, hC12dis, hC23, hC2ind, hC2sc, hC2all, hcov12, hU12dis⟩
  · obtain ⟨hdB1, hbd1⟩ := hclass_bd C1 hC1R hC13 hC1ind hC1all
    have hBC1 : (B.filter fun v => C1 ⊆ F.neighborFinset v ∩ D.R) = B := filter_eq_self.mpr hr1
    rw [hBC1] at hdB1 hbd1
    have hB_le4 : B.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C1.card ≤ C1.card * B.card := by rw [mul_comm]; exact Nat.mul_le_mul_left C1.card hgt
      omega
    rcases D.heps with h0 | h1
    · omega
    · have hB4 : B.card = 4 := by omega
      have hd3 : 3 ≤ dR := by rw [h1] at hVp_bd; omega
      obtain ⟨A, hAR, hAi, hBi⟩ := D.bipartite_R
      let Y := D.R \ C1
      let Y1 := Y ∩ A
      let Y2 := Y \ A
      have hY12 : Y1 ∪ Y2 = Y := by
        ext w; simp only [Y1, Y2, mem_union, mem_inter, mem_sdiff]; tauto
      have hdisY : Disjoint Y1 Y2 :=
        disjoint_left.mpr fun _ h1' h2' => (mem_sdiff.mp h2').2 (mem_inter.mp h1').2
      have hp1 := D.pinned_V Y1 (inter_subset_left.trans sdiff_subset)
        (fun a ha b hb => hAi a (mem_inter.mp ha).2 b (mem_inter.mp hb).2)
      have hp2 := D.pinned_V Y2 (sdiff_subset.trans sdiff_subset)
        (fun a ha b hb => hBi a (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ha).1).1, (mem_sdiff.mp ha).2⟩)
          b (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hb).1).1, (mem_sdiff.mp hb).2⟩))
      have hY_V : 3 * Y.card ≤ (∑ x ∈ Y, (F.neighborFinset x ∩ D.Vp).card) + 2 := by
        rw [← hY12, card_union_of_disjoint hdisY, sum_union hdisY]; omega
      have hC1_V : 4 * C1.card ≤ ∑ x ∈ C1, (F.neighborFinset x ∩ D.Vp).card := by
        calc
          4 * C1.card = ∑ _x ∈ C1, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ C1, (F.neighborFinset x ∩ D.Vp).card := sum_le_sum fun x hx => by
            have := card_le_card (inter_subset_inter Subset.rfl hB_sub : F.neighborFinset x ∩ B ⊆ F.neighborFinset x ∩ D.Vp)
            rw [hdB1 x hx, hB4] at this; exact this
      have hsp := sum_sdiff hC1R (f := fun x => (F.neighborFinset x ∩ D.Vp).card)
      have hYc : Y.card + C1.card = 7 := by
        dsimp only [Y]; rw [card_sdiff_of_subset hC1R, D.hR]; have := card_le_card hC1R; rw [D.hR] at this; omega
      change (∑ x ∈ Y, (F.neighborFinset x ∩ D.Vp).card) +
        (∑ x ∈ C1, (F.neighborFinset x ∩ D.Vp).card) = _ at hsp
      omega
  · obtain ⟨_, hbd1⟩ := hclass_bd C1 hC1R hC13 hC1ind hC1all
    obtain ⟨_, hbd2⟩ := hclass_bd C2 hC2R hC23 hC2ind hC2all
    let B1 := B.filter fun v => C1 ⊆ F.neighborFinset v ∩ D.R
    let B2 := B.filter fun v => C2 ⊆ F.neighborFinset v ∩ D.R
    have hB1_le4 : B1.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C1.card ≤ C1.card * B1.card := by rw [mul_comm]; exact Nat.mul_le_mul_left C1.card hgt
      dsimp only [B1] at hmul; omega
    have hB2_le4 : B2.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C2.card ≤ C2.card * B2.card := by rw [mul_comm]; exact Nat.mul_le_mul_left C2.card hgt
      dsimp only [B2] at hmul; omega
    have hs_le7 : C1.card + C2.card ≤ 7 := by
      have := card_le_card (union_subset hC1R hC2R)
      rwa [card_union_of_disjoint hC12dis, D.hR] at this
    by_cases hs7 : C1.card + C2.card = 7
    · have ha_le : (B1 \ B2).card + C1.card + C2.card ≤ 8 :=
        regime1_r2_ind F D.U D.Vp B C1 C2 D.tf D.width D.dis D.hU D.ui D.vi hB_sub
          hC1R hC2R hC2ind hC1sc hC2all hU12dis
      have hb_le : (B2 \ B1).card + C2.card + C1.card ≤ 8 :=
        regime1_r2_ind F D.U D.Vp B C2 C1 D.tf D.width D.dis D.hU D.ui D.vi hB_sub
          hC2R hC1R hC1ind hC2sc hC1all hU12dis.symm
      have hB12_union : B1 ∪ B2 = B := by
        ext v; simp only [B1, B2, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun hv => (hcov12 v hv).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩)⟩
      have hB_split : B.card = (B1 \ B2).card + (B2 \ B1).card + (B1 ∩ B2).card := by
        have h1 := card_sdiff_add_card_inter B1 B2
        have h2 := card_sdiff_add_card_inter B2 B1
        have h3 := card_union_add_card_inter B1 B2
        rw [hB12_union] at h3; rw [inter_comm] at h2; omega
      have hB1_split : B1.card = (B1 \ B2).card + (B1 ∩ B2).card := (card_sdiff_add_card_inter B1 B2).symm
      have hc_pos : 0 < (B1 ∩ B2).card := by rcases D.heps with h0 | h1 <;> omega
      obtain ⟨v12, hv12⟩ := card_pos.mp hc_pos
      have hC12_eqR : C1 ∪ C2 = D.R := eq_of_subset_of_card_le (union_subset hC1R hC2R)
        (by rw [card_union_of_disjoint hC12dis, D.hR]; omega)
      have hR_sub : D.R ⊆ F.neighborFinset v12 ∩ D.R := by
        conv_lhs => rw [← hC12_eqR]
        exact union_subset (mem_filter.mp (mem_inter.mp hv12).1).2 (mem_filter.mp (mem_inter.mp hv12).2).2
      have hdR0 : dR = 0 := by
        have h0 : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 0 :=
          sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
            independent_neighbors F D.tf v12 x (mem_inter.mp (hR_sub hx)).1
              y (mem_inter.mp (hR_sub (mem_inter.mp hy).2)).1 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1))
        omega
      have hgreedy := greedy_cut_V F D.bad D.U D.Vp D.dis D.ui D.vi
      change 40 ≤ 2 * (∑ v ∈ D.Vp, min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) +
        ∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card at hgreedy
      rw [hdR, hdR0] at hgreedy
      have hsp := sum_sdiff hB_sub
        (f := fun v => min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card)
      have hrest_bd : (∑ v ∈ D.Vp \ B,
          min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) ≤ 3 := by
        rcases D.heps with h0 | h1
        · have hzero : (∑ v ∈ D.Vp \ B,
              min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) = 0 :=
            sum_eq_zero fun v hv => by
              have hR0 : (F.neighborFinset v ∩ D.R).card = 0 := by
                by_contra hne
                exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
                  D.hdegV0 h0 v (mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
              rw [hR0, min_eq_right (Nat.zero_le _)]
          omega
        · obtain ⟨hzV, hz7, hrest, _⟩ := D.hdegV1 h1
          have hsub_z : ∀ v ∈ D.Vp \ B, v ≠ D.z →
              min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card = 0 := fun v hv hne => by
            have hR0 : (F.neighborFinset v ∩ D.R).card = 0 := by
              by_contra hne0
              exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
                hrest v (mem_sdiff.mp hv).1 hne, Nat.pos_of_ne_zero hne0⟩)
            rw [hR0, min_eq_right (Nat.zero_le _)]
          have hz_mem : D.z ∈ D.Vp \ B := mem_sdiff.mpr ⟨hzV, fun hb => by have := (mem_filter.mp hb).2.1; omega⟩
          rw [← add_sum_erase _ _ hz_mem, sum_eq_zero fun v hv => hsub_z v (mem_of_mem_erase hv) (ne_of_mem_erase hv),
            add_zero]
          have hspz := D.degV_split hzV; omega
      have hB_bd : (∑ v ∈ B, min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) ≤
          4 * (B1 \ B2).card + 4 * (B2 \ B1).card + (B1 ∩ B2).card := by
        have hpart : B = (B1 \ B2) ∪ (B2 \ B1) ∪ (B1 ∩ B2) := by
          rw [← hB12_union]; ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
        have d12 : Disjoint (B1 \ B2) (B2 \ B1) :=
          disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
        have d13 : Disjoint (B1 \ B2) (B1 ∩ B2) :=
          disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
        have d23 : Disjoint (B2 \ B1) (B1 ∩ B2) :=
          disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
        rw [hpart, sum_union (disjoint_union_left.mpr ⟨d13, d23⟩), sum_union d12]
        have b1 : (∑ v ∈ B1 \ B2, min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) ≤
            4 * (B1 \ B2).card := by
          calc _ ≤ ∑ _v ∈ B1 \ B2, 4 := sum_le_sum fun v hv => by
                   have hsp' := D.degV_split (hB_sub (mem_filter.mp (mem_sdiff.mp hv).1).1)
                   have hd8 := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2.1; omega
               _ = 4 * (B1 \ B2).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have b2 : (∑ v ∈ B2 \ B1, min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) ≤
            4 * (B2 \ B1).card := by
          calc _ ≤ ∑ _v ∈ B2 \ B1, 4 := sum_le_sum fun v hv => by
                   have hsp' := D.degV_split (hB_sub (mem_filter.mp (mem_sdiff.mp hv).1).1)
                   have hd8 := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2.1; omega
               _ = 4 * (B2 \ B1).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have b3 : (∑ v ∈ B1 ∩ B2, min (F.neighborFinset v ∩ D.U).card (F.neighborFinset v ∩ D.R).card) ≤
            (B1 ∩ B2).card := by
          calc _ ≤ ∑ _v ∈ B1 ∩ B2, 1 := sum_le_sum fun v hv => by
                   have hsub : D.R ⊆ F.neighborFinset v ∩ D.R := by
                     conv_lhs => rw [← hC12_eqR]
                     exact union_subset (mem_filter.mp (mem_inter.mp hv).1).2 (mem_filter.mp (mem_inter.mp hv).2).2
                   have hc := card_le_card hsub; rw [D.hR] at hc
                   have hsp' := D.degV_split (hB_sub (mem_filter.mp (mem_inter.mp hv).1).1)
                   have hd8 := (mem_filter.mp (mem_filter.mp (mem_inter.mp hv).1).1).2.1; omega
               _ = (B1 ∩ B2).card := by rw [sum_const, smul_eq_mul, mul_one]
        omega
      omega
    · have hC1_3 : C1.card = 3 := by omega
      have hC2_3 : C2.card = 3 := by omega
      let U1 := D.U \ (D.U.filter fun u => ∀ x ∈ C1, ¬ F.Adj u x)
      let U2 := D.U \ (D.U.filter fun u => ∀ x ∈ C2, ¬ F.Adj u x)
      let U3 := D.U \ (U1 ∪ U2)
      have hU1_3 : U1.card = 3 := by dsimp only [U1]; dsimp only at hC1sc; rw [card_sdiff_of_subset (filter_subset _ _), D.hU]; omega
      have hU2_3 : U2.card = 3 := by dsimp only [U2]; dsimp only at hC2sc; rw [card_sdiff_of_subset (filter_subset _ _), D.hU]; omega
      have hU3_2 : U3.card = 2 := by
        rw [card_sdiff_of_subset (union_subset sdiff_subset sdiff_subset),
          card_union_of_disjoint hU12dis, hU1_3, hU2_3, D.hU]
      have hU3_sub : U3 ⊆ D.U \ D.Uact := fun u hu => by
        have huU := (mem_sdiff.mp hu).1
        have hsubY : F.neighborFinset u ∩ D.R ⊆ D.R \ (C1 ∪ C2) := fun x hx => by
          refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h12 => ?_⟩
          have ux := (F.mem_neighborFinset u x).mp (mem_inter.mp hx).1
          rcases mem_union.mp h12 with h1 | h2
          · exact (mem_sdiff.mp hu).2 (mem_union_left U2 (mem_sdiff.mpr
              ⟨huU, fun hav => (mem_filter.mp hav).2 x h1 ux⟩))
          · exact (mem_sdiff.mp hu).2 (mem_union_right U1 (mem_sdiff.mpr
              ⟨huU, fun hav => (mem_filter.mp hav).2 x h2 ux⟩))
        have hle1 : (F.neighborFinset u ∩ D.R).card ≤ 1 := by
          have hc := card_le_card hsubY
          rw [card_sdiff_of_subset (union_subset hC1R hC2R), card_union_of_disjoint hC12dis, D.hR] at hc
          omega
        have h0 : (F.neighborFinset u ∩ D.R).card = 0 := (D.hU3 huU).resolve_right (by omega)
        exact mem_sdiff.mpr ⟨huU, fun ha => by have := (mem_filter.mp ha).2; omega⟩
      have hc := card_le_card hU3_sub
      rw [card_sdiff_of_subset (show D.Uact ⊆ D.U from filter_subset _ _), D.hU] at hc
      omega

/- Subcase 3a symmetric: |Vact| >= 7 is impossible for BOTH eps = 0 and eps = 1 -/
lemma r7_vp_ge7_false (D : R7Data F) (hVp7 : 7 ≤ D.Vact.card) : False := by
  rcases D.heps with h0 | h1
  · exact (D.swap h0).r7_up_ge7_false (by rw [D.swap_Uact h0]; exact hVp7)
  obtain ⟨dR, hdR, heV, heU⟩ := D.edge_counts
  have hd4 := D.dR_le4 hdR
  obtain ⟨_, _, hUp5, _⟩ := D.up_vp_ge5 hdR heV heU
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hB_sub : D.Uact ⊆ D.U := filter_subset _ _
  have hB_ge3 : ∀ u ∈ D.Uact, 3 ≤ (F.neighborFinset u ∩ D.R).card := fun u hu =>
    (D.hU3 (hB_sub hu)).resolve_left (by have := (mem_filter.mp hu).2; omega)
  have hB_cover : ∀ x ∈ D.R, ∃ u ∈ D.Uact, F.Adj u x := by
    intro x hx
    obtain ⟨u, hu⟩ := card_pos.mp (by have := D.dU_ge2 hx; omega : 0 < (F.neighborFinset x ∩ D.U).card)
    have huU := (mem_inter.mp hu).2
    have ux := ((F.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
    exact ⟨u, mem_filter.mpr ⟨huU, card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr ux, hx⟩⟩⟩, ux⟩
  have hB_ne : D.Uact.Nonempty := card_pos.mp (by omega)
  have hB_tight : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card +
      (D.Vp.filter fun v => ∀ x ∈ F.neighborFinset u ∩ D.R, ¬ F.Adj v x).card = 8 := by
    intro u hu
    have heq : (D.Vp.filter fun v => ∀ x ∈ F.neighborFinset u ∩ D.R, ¬ F.Adj v x) =
        F.neighborFinset u ∩ D.Vp := by
      ext v; simp only [mem_filter, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hvV, hno⟩
        refine ⟨(D.hrule u (hB_sub hu) v hvV).mpr ?_, hvV⟩
        intro x hx; exact hno x ⟨(F.mem_neighborFinset u x).mp (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      · rintro ⟨uv, hvV⟩
        exact ⟨hvV, fun x hx => (D.hrule u (hB_sub hu) v hvV).mp uv x
          (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr hx.1, hx.2⟩)⟩
    rw [heq]; have := D.degU_split (hB_sub hu); omega
  have hR_cap : D.R.card + (D.Vp.filter fun v => ∀ x ∈ D.R, ¬ F.Adj v x).card ≤ 8 := by
    have hsub : (D.Vp.filter fun v => ∀ x ∈ D.R, ¬ F.Adj v x) ⊆ D.Vp \ D.Vact := fun v hv => by
      obtain ⟨hvV, hno⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨hvV, fun ha => ?_⟩
      obtain ⟨x, hx⟩ := card_pos.mp (mem_filter.mp ha).2
      exact hno x (mem_inter.mp hx).2 ((F.mem_neighborFinset v x).mp (mem_inter.mp hx).1)
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (show D.Vact ⊆ D.Vp from filter_subset _ _), D.hVp] at hc
    rw [D.hR]; omega
  have hLow3 : ∀ T ⊆ D.R, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      (D.Vp.filter fun v => ∀ x ∈ T, ¬ F.Adj v x).card + T.card = 8 →
      T.Nonempty → 3 ≤ T.card := by
    intro T hTR ti hsc hne
    let av := D.Vp.filter fun v => ∀ x ∈ T, ¬ F.Adj v x
    have hsub : ∀ x ∈ T, F.neighborFinset x ∩ D.Vp ⊆ D.Vp \ av := fun x hx v hv =>
      mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hav =>
        (mem_filter.mp hav).2 x hx ((F.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm⟩
    have hcv : (D.Vp \ av).card = T.card := by rw [card_sdiff_of_subset (filter_subset _ _), D.hVp]; omega
    have hsum : (∑ x ∈ T, (F.neighborFinset x ∩ D.Vp).card) ≤ T.card * T.card := by
      calc _ ≤ ∑ _x ∈ T, T.card := sum_le_sum fun x hx => (card_le_card (hsub x hx)).trans_eq hcv
           _ = T.card * T.card := by rw [sum_const, smul_eq_mul]
    have hp := D.pinned_V T hTR ti
    have hpos : 1 ≤ T.card := card_pos.mpr hne
    by_contra! hlt
    rcases show T.card = 1 ∨ T.card = 2 by omega with h1' | h1' <;> rw [h1'] at hsum hp <;> omega
  obtain ⟨_, C1, hC1R, hC13, hC1ind, hC1sc, hC1all, hcases⟩ :=
    tight_partition F D.tf D.width D.Vp D.Uact D.R D.hVp (by rw [D.hR]; decide) D.disVR D.vi hB_ne
      hB_ge3 hB_cover hB_tight hR_cap hLow3
  have hclass_bd : ∀ C ⊆ D.R, 3 ≤ C.card → (∀ x ∈ C, ∀ y ∈ C, ¬ F.Adj x y) →
      (∀ u ∈ D.Uact, C ⊆ F.neighborFinset u ∩ D.R ∨ Disjoint C (F.neighborFinset u ∩ D.R)) →
      let UC := D.Uact.filter fun u => C ⊆ F.neighborFinset u ∩ D.R
      (∀ x ∈ C, (F.neighborFinset x ∩ D.U).card = UC.card) ∧
      C.card * UC.card + (∑ x ∈ C, (F.neighborFinset x ∩ D.R).card) ≤ 4 * C.card + 1 := by
    intro C hCR hC3 hCind hCall UC
    have hdU : ∀ x ∈ C, (F.neighborFinset x ∩ D.U).card = UC.card := by
      intro x hx; refine congrArg card ?_; ext u
      simp only [UC, mem_inter, mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨xu, huU⟩
        have huA : u ∈ D.Uact := mem_filter.mpr ⟨huU, card_pos.mpr
          ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hCR hx⟩⟩⟩
        refine ⟨huA, (hCall u huA).resolve_right fun hdis => ?_⟩
        exact disjoint_left.mp hdis hx (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hCR hx⟩)
      · rintro ⟨huA, hsub⟩
        exact ⟨((F.mem_neighborFinset u x).mp (mem_inter.mp (hsub hx)).1).symm, hB_sub huA⟩
    refine ⟨hdU, ?_⟩
    have hp := D.pinned_V C hCR hCind
    have hsum7 : (∑ x ∈ C, (F.neighborFinset x ∩ D.U).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ D.Vp).card) +
        (∑ x ∈ C, (F.neighborFinset x ∩ D.R).card) = 7 * C.card := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc _ = ∑ _x ∈ C, 7 := sum_congr rfl fun x hx => by
               have hsp := D.deg_split x; have hd7 := (D.hdegR x (hCR hx)).2.1 h1; omega
           _ = 7 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsumU : (∑ x ∈ C, (F.neighborFinset x ∩ D.U).card) = C.card * UC.card := by
      calc _ = ∑ _x ∈ C, UC.card := sum_congr rfl hdU
           _ = C.card * UC.card := by rw [sum_const, smul_eq_mul]
    omega
  rcases hcases with hr1 | ⟨C2, hC2R, hC12dis, hC23, hC2ind, hC2sc, hC2all, hcov12, hV12dis⟩
  · obtain ⟨_, hbd1⟩ := hclass_bd C1 hC1R hC13 hC1ind hC1all
    have hUC1 : (D.Uact.filter fun u => C1 ⊆ F.neighborFinset u ∩ D.R) = D.Uact := filter_eq_self.mpr hr1
    rw [hUC1] at hbd1
    have hmul : 5 * C1.card ≤ C1.card * D.Uact.card := by rw [mul_comm]; exact Nat.mul_le_mul_left C1.card hUp5
    omega
  · obtain ⟨hdU1, hbd1⟩ := hclass_bd C1 hC1R hC13 hC1ind hC1all
    obtain ⟨hdU2, hbd2⟩ := hclass_bd C2 hC2R hC23 hC2ind hC2all
    let U1 := D.Uact.filter fun u => C1 ⊆ F.neighborFinset u ∩ D.R
    let U2 := D.Uact.filter fun u => C2 ⊆ F.neighborFinset u ∩ D.R
    have hU1_le4 : U1.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C1.card ≤ C1.card * U1.card := by rw [mul_comm]; exact Nat.mul_le_mul_left C1.card hgt
      dsimp only [U1] at hmul; omega
    have hU2_le4 : U2.card ≤ 4 := by
      by_contra! hgt
      have hmul : 5 * C2.card ≤ C2.card * U2.card := by rw [mul_comm]; exact Nat.mul_le_mul_left C2.card hgt
      dsimp only [U2] at hmul; omega
    have hR_comm : (D.Vp ∪ D.U)ᶜ = D.R := by rw [union_comm]; rfl
    have ha_le : (U1 \ U2).card + C1.card + C2.card ≤ 8 := by
      have h := regime1_r2_ind F D.Vp D.U D.Uact C1 C2 D.tf D.width D.dis.symm D.hVp D.vi D.ui hB_sub
        (hR_comm.symm ▸ hC1R) (hR_comm.symm ▸ hC2R) hC2ind hC1sc
        (by simpa only [hR_comm] using hC2all) hV12dis
      simpa only [hR_comm] using h
    have hb_le : (U2 \ U1).card + C2.card + C1.card ≤ 8 := by
      have h := regime1_r2_ind F D.Vp D.U D.Uact C2 C1 D.tf D.width D.dis.symm D.hVp D.vi D.ui hB_sub
        (hR_comm.symm ▸ hC2R) (hR_comm.symm ▸ hC1R) hC1ind hC2sc
        (by simpa only [hR_comm] using hC1all) hV12dis.symm
      simpa only [hR_comm] using h
    have hU12_union : U1 ∪ U2 = D.Uact := by
      ext u; simp only [U1, U2, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hu => (hcov12 u hu).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩)⟩
    have hU_split : D.Uact.card = (U1 \ U2).card + (U2 \ U1).card + (U1 ∩ U2).card := by
      have h1' := card_sdiff_add_card_inter U1 U2
      have h2' := card_sdiff_add_card_inter U2 U1
      have h3' := card_union_add_card_inter U1 U2
      rw [hU12_union] at h3'; rw [inter_comm] at h2'; omega
    have hU1_split : U1.card = (U1 \ U2).card + (U1 ∩ U2).card := (card_sdiff_add_card_inter U1 U2).symm
    have hU2_split : U2.card = (U2 \ U1).card + (U1 ∩ U2).card := by
      rw [inter_comm]; exact (card_sdiff_add_card_inter U2 U1).symm
    have hs_le7 : C1.card + C2.card ≤ 7 := by
      have := card_le_card (union_subset hC1R hC2R)
      rwa [card_union_of_disjoint hC12dis, D.hR] at this
    by_cases hs7 : C1.card + C2.card = 7
    · have hc_pos : 0 < (U1 ∩ U2).card := by omega
      obtain ⟨u12, hu12⟩ := card_pos.mp hc_pos
      have hC12_eqR : C1 ∪ C2 = D.R := eq_of_subset_of_card_le (union_subset hC1R hC2R)
        (by rw [card_union_of_disjoint hC12dis, D.hR]; omega)
      have hR_sub : D.R ⊆ F.neighborFinset u12 ∩ D.R := by
        conv_lhs => rw [← hC12_eqR]
        exact union_subset (mem_filter.mp (mem_inter.mp hu12).1).2 (mem_filter.mp (mem_inter.mp hu12).2).2
      have hdR0 : dR = 0 := by
        have h0 : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 0 :=
          sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
            independent_neighbors F D.tf u12 x (mem_inter.mp (hR_sub hx)).1
              y (mem_inter.mp (hR_sub (mem_inter.mp hy).2)).1 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1))
        omega
      have hgreedy := greedy_cut_V F D.bad D.Vp D.U D.dis.symm D.vi D.ui
      simp only [hR_comm] at hgreedy
      rw [hdR, hdR0] at hgreedy
      have hsp := sum_sdiff hB_sub
        (f := fun u => min (F.neighborFinset u ∩ D.Vp).card (F.neighborFinset u ∩ D.R).card)
      have h0 : (∑ u ∈ D.U \ D.Uact,
          min (F.neighborFinset u ∩ D.Vp).card (F.neighborFinset u ∩ D.R).card) = 0 :=
        sum_eq_zero fun u hu => by
          have hR0 : (F.neighborFinset u ∩ D.R).card = 0 := by
            by_contra hne
            exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, Nat.pos_of_ne_zero hne⟩)
          rw [hR0, min_eq_right (Nat.zero_le _)]
      have hB_bd : (∑ u ∈ D.Uact, min (F.neighborFinset u ∩ D.Vp).card (F.neighborFinset u ∩ D.R).card) ≤
          4 * (U1 \ U2).card + 4 * (U2 \ U1).card + (U1 ∩ U2).card := by
        have hpart : D.Uact = (U1 \ U2) ∪ (U2 \ U1) ∪ (U1 ∩ U2) := by
          rw [← hU12_union]; ext u; simp only [mem_union, mem_sdiff, mem_inter]; tauto
        have d12 : Disjoint (U1 \ U2) (U2 \ U1) :=
          disjoint_left.mpr fun _ h1' h2' => (mem_sdiff.mp h1').2 (mem_sdiff.mp h2').1
        have d13 : Disjoint (U1 \ U2) (U1 ∩ U2) :=
          disjoint_left.mpr fun _ h1' h2' => (mem_sdiff.mp h1').2 (mem_inter.mp h2').2
        have d23 : Disjoint (U2 \ U1) (U1 ∩ U2) :=
          disjoint_left.mpr fun _ h1' h2' => (mem_sdiff.mp h1').2 (mem_inter.mp h2').1
        rw [hpart, sum_union (disjoint_union_left.mpr ⟨d13, d23⟩), sum_union d12]
        have b1 : (∑ u ∈ U1 \ U2, min (F.neighborFinset u ∩ D.Vp).card (F.neighborFinset u ∩ D.R).card) ≤
            4 * (U1 \ U2).card := by
          calc _ ≤ ∑ _u ∈ U1 \ U2, 4 := sum_le_sum fun u hu => by
                   have hsp' := D.degU_split (hB_sub (mem_filter.mp (mem_sdiff.mp hu).1).1); omega
               _ = 4 * (U1 \ U2).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have b2 : (∑ u ∈ U2 \ U1, min (F.neighborFinset u ∩ D.Vp).card (F.neighborFinset u ∩ D.R).card) ≤
            4 * (U2 \ U1).card := by
          calc _ ≤ ∑ _u ∈ U2 \ U1, 4 := sum_le_sum fun u hu => by
                   have hsp' := D.degU_split (hB_sub (mem_filter.mp (mem_sdiff.mp hu).1).1); omega
               _ = 4 * (U2 \ U1).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have b3 : (∑ u ∈ U1 ∩ U2, min (F.neighborFinset u ∩ D.Vp).card (F.neighborFinset u ∩ D.R).card) ≤
            (U1 ∩ U2).card := by
          calc _ ≤ ∑ _u ∈ U1 ∩ U2, 1 := sum_le_sum fun u hu => by
                   have hsub : D.R ⊆ F.neighborFinset u ∩ D.R := by
                     conv_lhs => rw [← hC12_eqR]
                     exact union_subset (mem_filter.mp (mem_inter.mp hu).1).2 (mem_filter.mp (mem_inter.mp hu).2).2
                   have hc := card_le_card hsub; rw [D.hR] at hc
                   have hsp' := D.degU_split (hB_sub (mem_filter.mp (mem_inter.mp hu).1).1); omega
               _ = (U1 ∩ U2).card := by rw [sum_const, smul_eq_mul, mul_one]
        omega
      omega
    · have hC1_3 : C1.card = 3 := by omega
      have hC2_3 : C2.card = 3 := by omega
      let V1 := D.Vp \ (D.Vp.filter fun v => ∀ x ∈ C1, ¬ F.Adj v x)
      let V2 := D.Vp \ (D.Vp.filter fun v => ∀ x ∈ C2, ¬ F.Adj v x)
      let V3 := D.Vp \ (V1 ∪ V2)
      have hV1_3 : V1.card = 3 := by dsimp only [V1]; dsimp only at hC1sc; rw [card_sdiff_of_subset (filter_subset _ _), D.hVp]; omega
      have hV2_3 : V2.card = 3 := by dsimp only [V2]; dsimp only at hC2sc; rw [card_sdiff_of_subset (filter_subset _ _), D.hVp]; omega
      have hV3_2 : V3.card = 2 := by
        rw [card_sdiff_of_subset (union_subset sdiff_subset sdiff_subset),
          card_union_of_disjoint hV12dis, hV1_3, hV2_3, D.hVp]
      have hYcard : (D.R \ (C1 ∪ C2)).card = 1 := by
        rw [card_sdiff_of_subset (union_subset hC1R hC2R), card_union_of_disjoint hC12dis, D.hR, hC1_3, hC2_3]
      obtain ⟨y, hy_eq⟩ := card_eq_one.mp hYcard
      have hyR : y ∈ D.R := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).1
      have hV3_subY : ∀ v ∈ V3, F.neighborFinset v ∩ D.R ⊆ {y} := fun v hv x hx => by
        rw [← hy_eq]
        refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h12 => ?_⟩
        have vx := (F.mem_neighborFinset v x).mp (mem_inter.mp hx).1
        rcases mem_union.mp h12 with h1' | h2'
        · exact (mem_sdiff.mp hv).2 (mem_union_left V2 (mem_sdiff.mpr
            ⟨(mem_sdiff.mp hv).1, fun hav => (mem_filter.mp hav).2 x h1' vx⟩))
        · exact (mem_sdiff.mp hv).2 (mem_union_right V1 (mem_sdiff.mpr
            ⟨(mem_sdiff.mp hv).1, fun hav => (mem_filter.mp hav).2 x h2' vx⟩))
      have hz_in_V3 : D.z ∈ V3 := by
        by_contra hnotz
        have hV3_in_V0 : V3 ⊆ D.Vp \ D.Vact := fun v hv => by
          have hvV := (mem_sdiff.mp hv).1
          have hle1 : (F.neighborFinset v ∩ D.R).card ≤ 1 :=
            (card_le_card (hV3_subY v hv)).trans_eq (card_singleton y)
          have hne : v ≠ D.z := fun eq => hnotz (eq ▸ hv)
          have h0 : (F.neighborFinset v ∩ D.R).card = 0 :=
            (D.hV3 hvV (hrest v hvV hne)).resolve_right (by omega)
          exact mem_sdiff.mpr ⟨hvV, fun ha => by have := (mem_filter.mp ha).2; omega⟩
        have hc := card_le_card hV3_in_V0
        rw [card_sdiff_of_subset (show D.Vact ⊆ D.Vp from filter_subset _ _), D.hVp] at hc; omega
      have hNzR : F.neighborFinset D.z ∩ D.R = {y} :=
        eq_of_subset_of_card_le (hV3_subY D.z hz_in_V3) (by rw [card_singleton]; exact hzpos)
      have hdyU : (F.neighborFinset y ∩ D.U).card = 2 := by
        have hcompl : D.U \ (F.neighborFinset D.z ∩ D.U) = F.neighborFinset y ∩ D.U := by
          ext u; simp only [mem_sdiff, mem_inter, mem_neighborFinset]
          constructor
          · rintro ⟨huU, hnot⟩
            refine ⟨?_, huU⟩
            by_contra nyu
            have huz : F.Adj u D.z := (D.hrule u huU D.z hzV).mpr fun x hx zx => by
              have hxy : x = y := mem_singleton.mp (hNzR ▸ mem_inter.mpr
                ⟨(F.mem_neighborFinset D.z x).mpr zx, (mem_inter.mp hx).2⟩)
              subst hxy; exact nyu ((F.mem_neighborFinset u x).mp (mem_inter.mp hx).1).symm
            exact hnot ⟨huz.symm, huU⟩
          · rintro ⟨yu, huU⟩
            refine ⟨huU, fun ⟨zu, _⟩ => ?_⟩
            exact (D.hrule u huU D.z hzV).mp zu.symm y
              (mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
              ((F.mem_neighborFinset D.z y).mp (mem_inter.mp (hNzR.symm ▸ mem_singleton_self y)).1)
        have hspz := D.degV_split hzV
        rw [hNzR, card_singleton, hz7] at hspz
        have hc := card_sdiff_of_subset (inter_subset_right : F.neighborFinset D.z ∩ D.U ⊆ D.U)
        rw [hcompl, D.hU] at hc; omega
      have heU_eq : 3 * (U1.card + U2.card) + 2 = 25 - dR := by
        have hsp := sum_sdiff (union_subset hC1R hC2R) (f := fun x => (F.neighborFinset x ∩ D.U).card)
        rw [hy_eq, sum_singleton, sum_union hC12dis, hdyU] at hsp
        have h1' : (∑ x ∈ C1, (F.neighborFinset x ∩ D.U).card) = 3 * U1.card := by
          calc _ = ∑ _x ∈ C1, U1.card := sum_congr rfl hdU1
               _ = 3 * U1.card := by rw [sum_const, smul_eq_mul, hC1_3]
        have h2' : (∑ x ∈ C2, (F.neighborFinset x ∩ D.U).card) = 3 * U2.card := by
          calc _ = ∑ _x ∈ C2, U2.card := sum_congr rfl hdU2
               _ = 3 * U2.card := by rw [sum_const, smul_eq_mul, hC2_3]
        rw [h1] at heU; omega
      have hdR2 : dR = 2 := by omega
      have hUsum7 : U1.card + U2.card = 7 := by omega
      have hUp5_eq : D.Uact.card = 5 := by omega
      have hVp7_eq : D.Vact.card = 7 ∨ D.Vact.card = 8 := by
        have := card_le_card (filter_subset (fun v => 0 < (F.neighborFinset v ∩ D.R).card) D.Vp)
        rw [D.hVp] at this; omega
      have hac := D.active_cut hdR heU
      rw [h1, hdR2, hUp5_eq] at hac
      rcases hVp7_eq with h7' | h8'
      · rw [h7'] at hac; omega
      · rw [h8'] at hac; omega

/- Star center lemma: a 6-set in R forces dR <= 2, and at dR = 2 forbids 6-sets on BOTH sides! -/
lemma six_set_star (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    {S : Finset (Fin 23)} (hSR : S ⊆ D.R) (hS6 : S.card = 6)
    (hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) :
    ∃ a ∈ D.R, D.R \ S = {a} ∧ (F.neighborFinset a ∩ D.R).card = dR := by
  have h1 : (D.R \ S).card = 1 := by rw [card_sdiff_of_subset hSR, D.hR, hS6]
  obtain ⟨a, ha_eq⟩ := card_eq_one.mp h1
  have haR : a ∈ D.R := (mem_sdiff.mp (ha_eq.symm ▸ mem_singleton_self a)).1
  have hsp := sum_sdiff hSR (f := fun x => (F.neighborFinset x ∩ D.R).card)
  rw [ha_eq, sum_singleton] at hsp
  have hS_to_a : (∑ x ∈ S, (F.neighborFinset x ∩ D.R).card) = (F.neighborFinset a ∩ D.R).card := by
    have heq : ∀ x ∈ S, F.neighborFinset x ∩ D.R = F.neighborFinset x ∩ {a} := fun x hx => by
      ext y; simp only [mem_inter, mem_singleton, mem_neighborFinset]
      constructor
      · rintro ⟨xy, hyR⟩
        have hy_notS : y ∉ S := fun hyS => hSind x hx y hyS xy
        exact ⟨xy, mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨hyR, hy_notS⟩)⟩
      · rintro ⟨xy, rfl⟩; exact ⟨xy, haR⟩
    rw [sum_congr rfl fun x hx => congrArg card (heq x hx), sum_flip F S {a}, sum_singleton]
    refine congrArg card ?_; ext y; simp only [mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨ay, hyS⟩ => ⟨ay, hSR hyS⟩, fun ⟨ay, hyR⟩ => ⟨ay, by
      by_contra hy_notS
      have hya : y = a := mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨hyR, hy_notS⟩)
      exact ay.ne hya.symm⟩⟩
  refine ⟨a, haR, ha_eq, by omega⟩

lemma no_six_set_dR3 (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24 + D.eps)
    (hd3 : 3 ≤ dR) :
    (∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card ≤ 5) ∧
    (∀ v ∈ D.Vact, F.degree v = 8 → (F.neighborFinset v ∩ D.R).card ≤ 5) := by
  constructor
  · intro u hu
    by_contra! hgt
    have huU := (mem_filter.mp hu).1
    have h6 : (F.neighborFinset u ∩ D.R).card = 6 := by
      have hle := card_le_card (inter_subset_right : F.neighborFinset u ∩ D.R ⊆ D.R)
      rw [D.hR] at hle
      by_contra hne
      have h7 : (F.neighborFinset u ∩ D.R).card = 7 := by omega
      have hEq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset u ∩ D.R ⊆ D.R) (by rw [D.hR]; omega)
      have h0 : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 0 :=
        sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
          independent_neighbors F D.tf u x (mem_inter.mp (hEq.symm ▸ hx)).1
            y (mem_inter.mp (hEq.symm ▸ (mem_inter.mp hy).2)).1 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1))
      omega
    obtain ⟨a, haR, ha_eq, ha_dR⟩ := D.six_set_star hdR inter_subset_right h6
      (fun x hx y hy => independent_neighbors F D.tf u x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    have hsp := D.deg_split a
    have hd7 := (D.hdegR a haR).2.2
    have hdU := D.dU_ge2 haR
    have hdV := D.dV_ge2 haR
    have ha_dV : (F.neighborFinset a ∩ D.Vp).card = 2 := by omega
    have hu_not : u ∈ D.U \ F.neighborFinset a := mem_sdiff.mpr ⟨huU, fun h => by
      have hmem : a ∈ F.neighborFinset u ∩ D.R :=
        mem_inter.mpr ⟨(F.mem_neighborFinset u a).mpr ((F.mem_neighborFinset a u).mp h).symm, haR⟩
      exact (mem_sdiff.mp (ha_eq.symm ▸ mem_singleton_self a)).2 hmem⟩
    have hg := D.gain_U hdR heU haR
    have h1 := single_le_sum (f := fun w => 2 * (F.neighborFinset w ∩ D.R).card - 8) (fun _ _ => Nat.zero_le _) hu_not
    rcases D.heps with h0 | h1'
    · have hd6 := (D.hdegR a haR).1 h0; rw [h0] at hg; omega
    · have hd7' := (D.hdegR a haR).2.1 h1'; rw [h1'] at hg; omega
  · intro v hv hd8
    by_contra! hgt
    have hvV := (mem_filter.mp hv).1
    have h6 : (F.neighborFinset v ∩ D.R).card = 6 := by
      have hle := card_le_card (inter_subset_right : F.neighborFinset v ∩ D.R ⊆ D.R)
      rw [D.hR] at hle
      by_contra hne
      have h7 : (F.neighborFinset v ∩ D.R).card = 7 := by omega
      have hEq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset v ∩ D.R ⊆ D.R) (by rw [D.hR]; omega)
      have h0 : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 0 :=
        sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
          independent_neighbors F D.tf v x (mem_inter.mp (hEq.symm ▸ hx)).1
            y (mem_inter.mp (hEq.symm ▸ (mem_inter.mp hy).2)).1 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1))
      omega
    obtain ⟨a, haR, ha_eq, ha_dR⟩ := D.six_set_star hdR inter_subset_right h6
      (fun x hx y hy => independent_neighbors F D.tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    have hsp := D.deg_split a
    have hd7 := (D.hdegR a haR).2.2
    have hdU := D.dU_ge2 haR
    have hdV := D.dV_ge2 haR
    have ha_dU : (F.neighborFinset a ∩ D.U).card = 2 := by omega
    have hv_not : v ∈ D.Vp \ F.neighborFinset a := mem_sdiff.mpr ⟨hvV, fun h => by
      have hmem : a ∈ F.neighborFinset v ∩ D.R :=
        mem_inter.mpr ⟨(F.mem_neighborFinset v a).mpr ((F.mem_neighborFinset a v).mp h).symm, haR⟩
      exact (mem_sdiff.mp (ha_eq.symm ▸ mem_singleton_self a)).2 hmem⟩
    have hg := D.gain_V hdR heV haR
    have h1 := single_le_sum (f := fun w => 2 * (F.neighborFinset w ∩ D.R).card - F.degree w)
      (fun _ _ => Nat.zero_le _) hv_not
    rcases D.heps with h0 | h1'
    · have hd6 := (D.hdegR a haR).1 h0; omega
    · have hd7' := (D.hdegR a haR).2.1 h1'; omega

/- Reduction of R7Data to (|Uact| = 6, |Vact| = 6) with dR in {2,3,4} (eps=0) or {3,4} (eps=1)! -/
lemma reduce_to_66 (D : R7Data F) {dR : ℕ}
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24 + D.eps) :
    D.Uact.card = 6 ∧ D.Vact.card = 6 ∧ (D.eps = 0 → 2 ≤ dR) ∧ (D.eps = 1 → 3 ≤ dR) ∧ dR ≤ 4 := by
  have hd4 := D.dR_le4 hdR
  obtain ⟨_, _, hUp5, hVp5⟩ := D.up_vp_ge5 hdR heV heU
  have hUp6 : D.Uact.card ≤ 6 := by
    by_contra! h7; exact D.r7_up_ge7_false h7
  have hVp6 : D.Vact.card ≤ 6 := by
    by_contra! h7; exact D.r7_vp_ge7_false h7
  have hac := D.active_cut hdR heU
  -- Helper: kill (|Uact| = 5, |Vact| = 6, eps = 0, dR = 4) by P2!
  have hno56 : ∀ (E : R7Data F), E.eps = 0 →
      (∑ x ∈ E.R, (F.neighborFinset x ∩ E.R).card) = 8 →
      (∑ x ∈ E.R, (F.neighborFinset x ∩ E.Vp).card) + 4 = 24 →
      (∑ x ∈ E.R, (F.neighborFinset x ∩ E.U).card) + 4 = 24 →
      E.Uact.card = 5 → E.Vact.card = 6 → False := by
    intro E h0 hd8 heV4 heU4 h5 h6
    obtain ⟨hUle5, hVle5⟩ := E.no_six_set_dR3 hd8 heV4 (by rw [h0, add_zero]; exact heU4) (by decide)
    -- Every u in Uact has d_R(u) != 5 (by P1: 5 + 3 = 8 > 7 => misses all 6 of Vact => d_R(u) = 6!)
    have hUle4 : ∀ u ∈ E.Uact, (F.neighborFinset u ∩ E.R).card ≤ 4 := by
      intro u hu
      have hle5 := hUle5 u hu
      by_contra! hgt
      have h5u : (F.neighborFinset u ∩ E.R).card = 5 := by omega
      have hV0_only : F.neighborFinset u ∩ E.Vp ⊆ E.Vp \ E.Vact := fun v hv => by
        refine mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hva => ?_⟩
        have hv3 := (E.hV3 (mem_filter.mp hva).1 (E.hdegV0 h0 v (mem_filter.mp hva).1)).resolve_left
          (by have := (mem_filter.mp hva).2; omega)
        have hdis := (disj_edge F E.tf ((F.mem_neighborFinset u v).mp (mem_inter.mp hv).1)).mono
          (inter_subset_left : F.neighborFinset u ∩ E.R ⊆ F.neighborFinset u)
          (inter_subset_left : F.neighborFinset v ∩ E.R ⊆ F.neighborFinset v)
        have hc := card_le_card (union_subset (inter_subset_right : F.neighborFinset u ∩ E.R ⊆ E.R)
          (inter_subset_right : F.neighborFinset v ∩ E.R ⊆ E.R))
        rw [card_union_of_disjoint hdis, E.hR] at hc; omega
      have hle2 := card_le_card hV0_only
      rw [card_sdiff_of_subset (show E.Vact ⊆ E.Vp from filter_subset _ _), E.hVp, h6] at hle2
      have hsp := E.degU_split (mem_filter.mp hu).1; omega
    have hUsum : (∑ u ∈ E.Uact, (F.neighborFinset u ∩ E.R).card) = 20 := by
      have hsp := sum_sdiff (filter_subset (fun u => 0 < (F.neighborFinset u ∩ E.R).card) E.U)
        (f := fun u => (F.neighborFinset u ∩ E.R).card)
      rw [← sum_flip F E.R E.U] at hsp
      have h0' : (∑ u ∈ E.U \ E.Uact, (F.neighborFinset u ∩ E.R).card) = 0 :=
        sum_eq_zero fun u hu => by
          by_contra hne
          exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, Nat.pos_of_ne_zero hne⟩)
      change (∑ u ∈ E.U \ E.Uact, (F.neighborFinset u ∩ E.R).card) +
        (∑ u ∈ E.Uact, (F.neighborFinset u ∩ E.R).card) = _ at hsp
      omega
    have hUall4 : ∀ u ∈ E.Uact, (F.neighborFinset u ∩ E.R).card = 4 := by
      intro u hu
      by_contra hne
      have hlt : (∑ w ∈ E.Uact, (F.neighborFinset w ∩ E.R).card) < ∑ _w ∈ E.Uact, 4 :=
        sum_lt_sum hUle4 ⟨u, hu, by have := hUle4 u hu; omega⟩
      rw [sum_const, smul_eq_mul, h5] at hlt; omega
    -- Every u in Uact sees 2 vertices of V3 (each v in V3 sees 2 vertices of Uact with identical J = R \ K(v)).
    -- Hence Uact splits into disjoint pairs of size 2, impossible since |Uact| = 5 is odd (2+2+2 = 6 <= 5)!
    let V3 := E.Vact.filter fun v => (F.neighborFinset v ∩ E.R).card = 3
    have hVge3 : ∀ v ∈ E.Vact, 3 ≤ (F.neighborFinset v ∩ E.R).card := fun v hv =>
      (E.hV3 (mem_filter.mp hv).1 (E.hdegV0 h0 v (mem_filter.mp hv).1)).resolve_left
        (by have := (mem_filter.mp hv).2; omega)
    have hu_dV3 : ∀ u ∈ E.Uact, (F.neighborFinset u ∩ V3).card = 2 := fun u hu => by
      have huU := (mem_filter.mp hu).1
      have hsp := E.degU_split huU
      rw [hUall4 u hu] at hsp
      have hV0_sub : E.Vp \ E.Vact ⊆ F.neighborFinset u ∩ E.Vp := fun v hv =>
        mem_inter.mpr ⟨(F.mem_neighborFinset u v).mpr ((E.hrule u huU v (mem_sdiff.mp hv).1).mpr
          fun x hx vx => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
            card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, (mem_inter.mp hx).2⟩⟩⟩)),
          (mem_sdiff.mp hv).1⟩
      have hVa_eq : F.neighborFinset u ∩ E.Vact = F.neighborFinset u ∩ V3 := by
        ext v; simp only [V3, mem_inter, mem_filter, mem_neighborFinset]
        refine ⟨fun ⟨uv, hvA⟩ => ⟨uv, hvA, ?_⟩, fun ⟨uv, hvA, _⟩ => ⟨uv, hvA⟩⟩
        have h3 := hVge3 v hvA
        have hdis := (disj_edge F E.tf uv).mono
          (inter_subset_left : F.neighborFinset u ∩ E.R ⊆ F.neighborFinset u)
          (inter_subset_left : F.neighborFinset v ∩ E.R ⊆ F.neighborFinset v)
        have hc := card_le_card (union_subset (inter_subset_right : F.neighborFinset u ∩ E.R ⊆ E.R)
          (inter_subset_right : F.neighborFinset v ∩ E.R ⊆ E.R))
        rw [card_union_of_disjoint hdis, hUall4 u hu, E.hR] at hc; omega
      have hVp_eq : E.Vp = E.Vact ∪ (E.Vp \ E.Vact) := (union_sdiff_of_subset (filter_subset _ _)).symm
      have hcard_V := (show (F.neighborFinset u ∩ E.Vp).card =
          (F.neighborFinset u ∩ E.Vact).card + (E.Vp \ E.Vact).card by
        conv_lhs => rw [hVp_eq, inter_union_distrib_left]
        rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right),
          inter_eq_right.mpr fun v hv => (mem_inter.mp (hV0_sub hv)).1])
      rw [card_sdiff_of_subset (show E.Vact ⊆ E.Vp from filter_subset _ _), E.hVp, h6, hVa_eq] at hcard_V
      omega
    have hv_dU : ∀ v ∈ V3, (F.neighborFinset v ∩ E.Uact).card = 2 := fun v hv => by
      have hvA := (mem_filter.mp hv).1
      have hvV := (mem_filter.mp hvA).1
      have hsp := E.degV_split hvV
      rw [E.hdegV0 h0 v hvV, (mem_filter.mp hv).2] at hsp
      have hU0_sub : E.U \ E.Uact ⊆ F.neighborFinset v ∩ E.U := fun u hu =>
        mem_inter.mpr ⟨(F.mem_neighborFinset v u).mpr ((E.hrule u (mem_sdiff.mp hu).1 v hvV).mpr
          fun x hx _ => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
            card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩⟩)).symm,
          (mem_sdiff.mp hu).1⟩
      have hU_eq : E.U = E.Uact ∪ (E.U \ E.Uact) := (union_sdiff_of_subset (filter_subset _ _)).symm
      have hcard_U := (show (F.neighborFinset v ∩ E.U).card =
          (F.neighborFinset v ∩ E.Uact).card + (E.U \ E.Uact).card by
        conv_lhs => rw [hU_eq, inter_union_distrib_left]
        rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right),
          inter_eq_right.mpr fun u hu => (mem_inter.mp (hU0_sub hu)).1])
      rw [card_sdiff_of_subset (show E.Uact ⊆ E.U from filter_subset _ _), E.hU, h5] at hcard_U
      omega
    let cls (u : Fin 23) := E.Uact.filter fun w => F.neighborFinset w ∩ E.R = F.neighborFinset u ∩ E.R
    have hcls_card : ∀ u ∈ E.Uact, (cls u).card = 2 := fun u hu => by
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [hu_dV3 u hu]; decide : 0 < (F.neighborFinset u ∩ V3).card)
      have hv3 := (mem_inter.mp hv).2
      have hvV := (mem_filter.mp (mem_filter.mp hv3).1).1
      have huv := (F.mem_neighborFinset u v).mp (mem_inter.mp hv).1
      have hcomp_u : F.neighborFinset u ∩ E.R = E.R \ (F.neighborFinset v ∩ E.R) := by
        have hsub : F.neighborFinset u ∩ E.R ⊆ E.R \ (F.neighborFinset v ∩ E.R) := fun x hx =>
          mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxv =>
            disjoint_left.mp (disj_edge F E.tf huv) (mem_inter.mp hx).1 (mem_inter.mp hxv).1⟩
        refine eq_of_subset_of_card_le hsub ?_
        rw [card_sdiff_of_subset inter_subset_right, E.hR, (mem_filter.mp hv3).2, hUall4 u hu]
      have heq : cls u = F.neighborFinset v ∩ E.Uact := by
        ext w; simp only [cls, mem_filter, mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨hwA, hwJ⟩
          refine ⟨((E.hrule w (mem_filter.mp hwA).1 v hvV).mpr ?_).symm, hwA⟩
          intro x hx vx
          rw [hwJ, hcomp_u] at hx
          exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, (mem_sdiff.mp hx).1⟩)
        · rintro ⟨vw, hwA⟩
          refine ⟨hwA, ?_⟩
          have hsub : F.neighborFinset w ∩ E.R ⊆ E.R \ (F.neighborFinset v ∩ E.R) := fun x hx =>
            mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxv =>
              disjoint_left.mp (disj_edge F E.tf vw) (mem_inter.mp hxv).1 (mem_inter.mp hx).1⟩
          rw [hcomp_u]
          refine eq_of_subset_of_card_le hsub ?_
          rw [card_sdiff_of_subset inter_subset_right, E.hR, (mem_filter.mp hv3).2, hUall4 w hwA]
      rw [heq, hv_dU v hv3]
    have hcls_dis : ∀ {u1 u2 : Fin 23}, u2 ∈ E.Uact → u2 ∉ cls u1 → Disjoint (cls u1) (cls u2) :=
      fun hu2 hnot => disjoint_left.mpr fun w h1 h2 =>
        hnot (mem_filter.mpr ⟨hu2, (mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2⟩)
    obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < E.Uact.card)
    have hsub1 : cls u1 ⊆ E.Uact := filter_subset _ _
    have hc1 : (cls u1).card = 2 := hcls_card u1 hu1
    have hrem1 : (E.Uact \ cls u1).card = 3 := by rw [card_sdiff_of_subset hsub1, h5, hc1]
    obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < (E.Uact \ cls u1).card)
    have hsub2 : cls u2 ⊆ E.Uact := filter_subset _ _
    have hc2 : (cls u2).card = 2 := hcls_card u2 (mem_sdiff.mp hu2).1
    have hd12 : Disjoint (cls u1) (cls u2) := hcls_dis (mem_sdiff.mp hu2).1 (mem_sdiff.mp hu2).2
    have hrem2 : (E.Uact \ (cls u1 ∪ cls u2)).card = 1 := by
      rw [card_sdiff_of_subset (union_subset hsub1 hsub2), card_union_of_disjoint hd12, h5, hc1, hc2]
    obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < (E.Uact \ (cls u1 ∪ cls u2)).card)
    have hsub3 : cls u3 ⊆ E.Uact := filter_subset _ _
    have hc3 : (cls u3).card = 2 := hcls_card u3 (mem_sdiff.mp hu3).1
    have hd13 : Disjoint (cls u1) (cls u3) := hcls_dis (mem_sdiff.mp hu3).1
      fun h => (mem_sdiff.mp hu3).2 (mem_union_left _ h)
    have hd23 : Disjoint (cls u2) (cls u3) := hcls_dis (mem_sdiff.mp hu3).1
      fun h => (mem_sdiff.mp hu3).2 (mem_union_right _ h)
    have htot := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
      card_union_of_disjoint hd12, hc1, hc2, hc3, h5] at htot
    omega
  have h56_cases : (D.Uact.card = 5 ∧ D.Vact.card = 5) ∨
      (D.Uact.card = 5 ∧ D.Vact.card = 6) ∨
      (D.Uact.card = 6 ∧ D.Vact.card = 5) ∨
      (D.Uact.card = 6 ∧ D.Vact.card = 6) := by omega
  rcases h56_cases with ⟨h5, h5'⟩ | ⟨h5, h6⟩ | ⟨h6, h5⟩ | ⟨h6, h6'⟩
  · rw [h5, h5'] at hac; omega
  · rw [h5, h6] at hac
    rcases D.heps with h0 | h1
    · have hd4' : dR = 4 := by omega
      rw [hd4'] at hdR heV heU
      rw [h0, add_zero] at heU
      exact (hno56 D h0 hdR heV heU h5 h6).elim
    · omega
  · rw [h6, h5] at hac
    rcases D.heps with h0 | h1
    · have hd4' : dR = 4 := by omega
      rw [hd4'] at hdR heV heU
      rw [h0, add_zero] at heU
      exact (hno56 (D.swap h0) rfl
        (by rw [D.swap_R h0]; exact hdR)
        (by rw [D.swap_R h0]; exact heU)
        (by rw [D.swap_R h0]; exact heV)
        (by rw [D.swap_Uact h0]; exact h5)
        (by rw [D.swap_Vact h0]; exact h6)).elim
    · omega
  · rw [h6, h6'] at hac
    exact ⟨h6, h6', fun h0 => by omega, fun h1 => by omega, hd4⟩


/- Section 4A: Shared (6, 6) Toolkit -/

lemma dVact_eq (D : R7Data F) (hVp6 : D.Vact.card = 6) {u : Fin 23} (hu : u ∈ D.Uact) :
    (F.neighborFinset u ∩ D.Vact).card + (F.neighborFinset u ∩ D.R).card = 6 := by
  have huU := (mem_filter.mp hu).1
  have hsp := D.degU_split huU
  have hV0_sub : D.Vp \ D.Vact ⊆ F.neighborFinset u ∩ D.Vp := fun v hv =>
    mem_inter.mpr ⟨(F.mem_neighborFinset u v).mpr ((D.hrule u huU v (mem_sdiff.mp hv).1).mpr
      fun x hx vx => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
        card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, (mem_inter.mp hx).2⟩⟩⟩)),
      (mem_sdiff.mp hv).1⟩
  have hVp_eq : D.Vp = D.Vact ∪ (D.Vp \ D.Vact) := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hcard : (F.neighborFinset u ∩ D.Vp).card =
      (F.neighborFinset u ∩ D.Vact).card + (D.Vp \ D.Vact).card := by
    conv_lhs => rw [hVp_eq, inter_union_distrib_left]
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right),
      inter_eq_right.mpr fun v hv => (mem_inter.mp (hV0_sub hv)).1]
  rw [card_sdiff_of_subset (show D.Vact ⊆ D.Vp from filter_subset _ _), D.hVp, hVp6] at hcard
  omega

lemma dUact_eq (D : R7Data F) (hUp6 : D.Uact.card = 6) {v : Fin 23} (hv : v ∈ D.Vact) :
    (F.neighborFinset v ∩ D.Uact).card + (F.neighborFinset v ∩ D.R).card = F.degree v - 2 := by
  have hvV := (mem_filter.mp hv).1
  have hsp := D.degV_split hvV
  have hU0_sub : D.U \ D.Uact ⊆ F.neighborFinset v ∩ D.U := fun u hu =>
    mem_inter.mpr ⟨(F.mem_neighborFinset v u).mpr ((D.hrule u (mem_sdiff.mp hu).1 v hvV).mpr
      fun x hx _ => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
        card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩⟩)).symm,
      (mem_sdiff.mp hu).1⟩
  have hU_eq : D.U = D.Uact ∪ (D.U \ D.Uact) := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hcard : (F.neighborFinset v ∩ D.U).card =
      (F.neighborFinset v ∩ D.Uact).card + (D.U \ D.Uact).card := by
    conv_lhs => rw [hU_eq, inter_union_distrib_left]
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right),
      inter_eq_right.mpr fun u hu => (mem_inter.mp (hU0_sub hu)).1]
  rw [card_sdiff_of_subset (show D.Uact ⊆ D.U from filter_subset _ _), D.hU, hUp6] at hcard
  omega

lemma adj_disj_R (D : R7Data F) {u v : Fin 23} (hu : u ∈ D.U) (hv : v ∈ D.Vp) :
    F.Adj u v ↔ Disjoint (F.neighborFinset u ∩ D.R) (F.neighborFinset v ∩ D.R) := by
  rw [D.hrule u hu v hv, Finset.disjoint_left]
  constructor
  · intro h x hxu hxv; exact h x hxu ((F.mem_neighborFinset v x).mp (mem_inter.mp hxv).1)
  · intro h x hxu vx; exact h hxu (mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr vx, (mem_inter.mp hxu).2⟩)

lemma disj_sum_le7 (D : R7Data F) {u v : Fin 23} (hu : u ∈ D.U) (hv : v ∈ D.Vp) (huv : F.Adj u v) :
    (F.neighborFinset u ∩ D.R).card + (F.neighborFinset v ∩ D.R).card ≤ 7 := by
  have hdis := (D.adj_disj_R hu hv).mp huv
  have hc := card_le_card (union_subset (inter_subset_right : F.neighborFinset u ∩ D.R ⊆ D.R)
    (inter_subset_right : F.neighborFinset v ∩ D.R ⊆ D.R))
  rwa [card_union_of_disjoint hdis, D.hR] at hc

lemma compl_of_sum7 (D : R7Data F) {u v : Fin 23} (hu : u ∈ D.U) (hv : v ∈ D.Vp) (huv : F.Adj u v)
    (h7 : (F.neighborFinset u ∩ D.R).card + (F.neighborFinset v ∩ D.R).card = 7) :
    F.neighborFinset v ∩ D.R = D.R \ (F.neighborFinset u ∩ D.R) ∧
    F.neighborFinset u ∩ D.R = D.R \ (F.neighborFinset v ∩ D.R) := by
  have hdis := (D.adj_disj_R hu hv).mp huv
  have hsub1 : F.neighborFinset v ∩ D.R ⊆ D.R \ (F.neighborFinset u ∩ D.R) := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxu => disjoint_left.mp hdis hxu hx⟩
  have hsub2 : F.neighborFinset u ∩ D.R ⊆ D.R \ (F.neighborFinset v ∩ D.R) := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxv => disjoint_left.mp hdis hx hxv⟩
  refine ⟨eq_of_subset_of_card_le hsub1 ?_, eq_of_subset_of_card_le hsub2 ?_⟩
  · rw [card_sdiff_of_subset inter_subset_right, D.hR]; omega
  · rw [card_sdiff_of_subset inter_subset_right, D.hR]; omega

lemma same_J_same_NV (D : R7Data F) {u1 u2 : Fin 23} (h1 : u1 ∈ D.U) (h2 : u2 ∈ D.U)
    (heq : F.neighborFinset u1 ∩ D.R = F.neighborFinset u2 ∩ D.R) :
    F.neighborFinset u1 ∩ D.Vact = F.neighborFinset u2 ∩ D.Vact := by
  ext v; simp only [mem_inter, mem_neighborFinset]
  exact ⟨fun ⟨huv, hv⟩ => ⟨(D.adj_disj_R h2 (mem_filter.mp hv).1).mpr
      (heq ▸ (D.adj_disj_R h1 (mem_filter.mp hv).1).mp huv), hv⟩,
    fun ⟨huv, hv⟩ => ⟨(D.adj_disj_R h1 (mem_filter.mp hv).1).mpr
      (heq.symm ▸ (D.adj_disj_R h2 (mem_filter.mp hv).1).mp huv), hv⟩⟩

lemma same_K_same_NU (D : R7Data F) {v1 v2 : Fin 23} (h1 : v1 ∈ D.Vp) (h2 : v2 ∈ D.Vp)
    (heq : F.neighborFinset v1 ∩ D.R = F.neighborFinset v2 ∩ D.R) :
    F.neighborFinset v1 ∩ D.Uact = F.neighborFinset v2 ∩ D.Uact := by
  ext u; simp only [mem_inter, mem_neighborFinset]
  exact ⟨fun ⟨hvu, hu⟩ => ⟨((D.adj_disj_R (mem_filter.mp hu).1 h2).mpr
      (heq ▸ (D.adj_disj_R (mem_filter.mp hu).1 h1).mp hvu.symm)).symm, hu⟩,
    fun ⟨hvu, hu⟩ => ⟨((D.adj_disj_R (mem_filter.mp hu).1 h1).mpr
      (heq.symm ▸ (D.adj_disj_R (mem_filter.mp hu).1 h2).mp hvu.symm)).symm, hu⟩⟩

lemma no_K_eq_Kz (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6)
    {v : Fin 23} (hv : v ∈ D.Vact) (hne : v ≠ D.z) :
    F.neighborFinset v ∩ D.R ≠ F.neighborFinset D.z ∩ D.R := by
  intro heq
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  have hsame := D.same_K_same_NU (mem_filter.mp hv).1 hzV heq
  have h1' := D.dUact_eq hUp6 hv
  have h2' := D.dUact_eq hUp6 hzA
  rw [hrest v (mem_filter.mp hv).1 hne] at h1'
  rw [hz7, ← heq, ← hsame] at h2'
  omega

lemma no_u4_adj_z_kz3 (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hkz3 : (F.neighborFinset D.z ∩ D.R).card = 3)
    {u : Fin 23} (hu : u ∈ D.Uact) (hu4 : (F.neighborFinset u ∩ D.R).card = 4) :
    ¬ F.Adj u D.z := by
  intro huz
  obtain ⟨hzV, _, _, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  have hsp := D.dVact_eq hVp6 hu
  have hmem : D.z ∈ F.neighborFinset u ∩ D.Vact :=
    mem_inter.mpr ⟨(F.mem_neighborFinset u D.z).mpr huz, hzA⟩
  have hpos : 0 < ((F.neighborFinset u ∩ D.Vact).erase D.z).card := by
    rw [card_erase_of_mem hmem]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have hvne : v ≠ D.z := ne_of_mem_erase hv
  have hvA : v ∈ D.Vact := (mem_inter.mp (mem_of_mem_erase hv)).2
  have huv : F.Adj u v := (F.mem_neighborFinset u v).mp (mem_inter.mp (mem_of_mem_erase hv)).1
  obtain ⟨_, _, hrest, _⟩ := D.hdegV1 h1
  have hv3 : 3 ≤ (F.neighborFinset v ∩ D.R).card :=
    (D.hV3 (mem_filter.mp hvA).1 (hrest v (mem_filter.mp hvA).1 hvne)).resolve_left
      (by have := (mem_filter.mp hvA).2; omega)
  have hle7 := D.disj_sum_le7 (mem_filter.mp hu).1 (mem_filter.mp hvA).1 huv
  have hKz := (D.compl_of_sum7 (mem_filter.mp hu).1 hzV huz (by omega)).1
  have hKv := (D.compl_of_sum7 (mem_filter.mp hu).1 (mem_filter.mp hvA).1 huv (by omega)).1
  exact D.no_K_eq_Kz h1 hUp6 hvA hvne (hKv.trans hKz.symm)

lemma disjoint_three_sets_y (D : R7Data F) {S1 S2 : Finset (Fin 23)}
    (h1 : S1 ⊆ D.R) (h2 : S2 ⊆ D.R) (hc1 : S1.card = 3) (hc2 : S2.card = 3)
    (hdis : Disjoint S1 S2)
    (hi1 : ∀ x ∈ D.R \ S1, ∀ y ∈ D.R \ S1, ¬ F.Adj x y)
    (hi2 : ∀ x ∈ D.R \ S2, ∀ y ∈ D.R \ S2, ¬ F.Adj x y) :
    ∃ y ∈ D.R, D.R \ (S1 ∪ S2) = {y} ∧ (F.neighborFinset y ∩ D.R).card = 0 := by
  have hcard : (D.R \ (S1 ∪ S2)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset h1 h2), card_union_of_disjoint hdis, D.hR, hc1, hc2]
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp hcard
  have hy_mem : y ∈ D.R \ (S1 ∪ S2) := hy_eq.symm ▸ mem_singleton_self y
  have hyR : y ∈ D.R := (mem_sdiff.mp hy_mem).1
  have hy_not1 : y ∉ S1 := fun h => (mem_sdiff.mp hy_mem).2 (mem_union_left S2 h)
  have hy_not2 : y ∉ S2 := fun h => (mem_sdiff.mp hy_mem).2 (mem_union_right S1 h)
  refine ⟨y, hyR, hy_eq, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => ?_)⟩
  have yw := (F.mem_neighborFinset y w).mp (mem_inter.mp hw).1
  have hwR := (mem_inter.mp hw).2
  by_cases hw1 : w ∈ S1
  · have hw_not2 : w ∉ S2 := fun hw2 => disjoint_left.mp hdis hw1 hw2
    exact hi2 y (mem_sdiff.mpr ⟨hyR, hy_not2⟩) w (mem_sdiff.mpr ⟨hwR, hw_not2⟩) yw
  · exact hi1 y (mem_sdiff.mpr ⟨hyR, hy_not1⟩) w (mem_sdiff.mpr ⟨hwR, hw1⟩) yw

lemma even_deg_pair_U (D : R7Data F) {P : Finset (Fin 23)} (hPU : P ⊆ D.U) (hP2 : P.card = 2)
    (hsame : ∀ u1 ∈ P, ∀ u2 ∈ P, F.neighborFinset u1 ∩ D.R = F.neighborFinset u2 ∩ D.R)
    {v : Fin 23} (hv : v ∈ D.Vp) :
    (F.neighborFinset v ∩ P).card = 0 ∨ (F.neighborFinset v ∩ P).card = 2 := by
  by_cases hne : (F.neighborFinset v ∩ P).Nonempty
  · right
    obtain ⟨u1, hu1⟩ := hne
    have hPsub : P ⊆ F.neighborFinset v ∩ P := fun u2 hu2 =>
      mem_inter.mpr ⟨(F.mem_neighborFinset v u2).mpr
        (((D.adj_disj_R (hPU hu2) hv).mpr
          ((hsame u1 (mem_inter.mp hu1).2 u2 hu2) ▸
            (D.adj_disj_R (hPU (mem_inter.mp hu1).2) hv).mp
              ((F.mem_neighborFinset v u1).mp (mem_inter.mp hu1).1).symm)).symm), hu2⟩
    rw [eq_of_subset_of_card_le inter_subset_right (card_le_card hPsub), hP2]
  · left; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)

lemma even_deg_pair_V (D : R7Data F) {P : Finset (Fin 23)} (hPV : P ⊆ D.Vp) (hP2 : P.card = 2)
    (hsame : ∀ v1 ∈ P, ∀ v2 ∈ P, F.neighborFinset v1 ∩ D.R = F.neighborFinset v2 ∩ D.R)
    {u : Fin 23} (hu : u ∈ D.U) :
    (F.neighborFinset u ∩ P).card = 0 ∨ (F.neighborFinset u ∩ P).card = 2 := by
  by_cases hne : (F.neighborFinset u ∩ P).Nonempty
  · right
    obtain ⟨v1, hv1⟩ := hne
    have hPsub : P ⊆ F.neighborFinset u ∩ P := fun v2 hv2 =>
      mem_inter.mpr ⟨(F.mem_neighborFinset u v2).mpr
        ((D.adj_disj_R hu (hPV hv2)).mpr
          ((hsame v1 (mem_inter.mp hv1).2 v2 hv2) ▸
            (D.adj_disj_R hu (hPV (mem_inter.mp hv1).2)).mp
              ((F.mem_neighborFinset u v1).mp (mem_inter.mp hv1).1))), hv2⟩
    rw [eq_of_subset_of_card_le inter_subset_right (card_le_card hPsub), hP2]
  · left; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)

/- P2 Class Extraction for V4 (deg 8, |K(v)| = 4) when |Uact| = 6, |Vact| = 6 -/
lemma v4_nbr_props (D : R7Data F) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    {v : Fin 23} (hv : v ∈ D.Vact) (hd8 : F.degree v = 8) (hv4 : (F.neighborFinset v ∩ D.R).card = 4) :
    let P := F.neighborFinset v ∩ D.Uact
    let S := D.R \ (F.neighborFinset v ∩ D.R)
    P.card = 2 ∧ S.card = 3 ∧
    (∀ u ∈ P, (F.neighborFinset u ∩ D.R) = S) ∧
    (∀ w ∈ D.Vact, F.degree w = 8 → (F.neighborFinset w ∩ D.R).card = 4 →
      ((F.neighborFinset w ∩ D.Uact) = P ∧ (F.neighborFinset w ∩ D.R) = (F.neighborFinset v ∩ D.R)) ∨
      Disjoint (F.neighborFinset w ∩ D.Uact) P) ∧
    (D.Vact.filter fun w => F.neighborFinset w ∩ D.R = F.neighborFinset v ∩ D.R).card ≤ 3 := by
  intro P S
  have hP2 : P.card = 2 := by have := D.dUact_eq hUp6 hv; rw [hd8, hv4] at this; dsimp only [P]; omega
  have hS3 : S.card = 3 := by dsimp only [S]; rw [card_sdiff_of_subset inter_subset_right, D.hR, hv4]
  have hJ : ∀ u ∈ P, F.neighborFinset u ∩ D.R = S := fun u hu => by
    have huA := (mem_inter.mp hu).2
    have hu3 : 3 ≤ (F.neighborFinset u ∩ D.R).card :=
      (D.hU3 (mem_filter.mp huA).1).resolve_left (by have := (mem_filter.mp huA).2; omega)
    have hvu := (F.mem_neighborFinset v u).mp (mem_inter.mp hu).1
    have hle7 := D.disj_sum_le7 (mem_filter.mp huA).1 (mem_filter.mp hv).1 hvu.symm
    exact (D.compl_of_sum7 (mem_filter.mp huA).1 (mem_filter.mp hv).1 hvu.symm (by omega)).2
  have hdich : ∀ w ∈ D.Vact, F.degree w = 8 → (F.neighborFinset w ∩ D.R).card = 4 →
      ((F.neighborFinset w ∩ D.Uact) = P ∧ (F.neighborFinset w ∩ D.R) = (F.neighborFinset v ∩ D.R)) ∨
      Disjoint (F.neighborFinset w ∩ D.Uact) P := by
    intro w hw hwd8 hw4
    by_cases hne : ((F.neighborFinset w ∩ D.Uact) ∩ P).Nonempty
    · left
      obtain ⟨u, hu⟩ := hne
      have huP := (mem_inter.mp hu).2
      have huA := (mem_inter.mp huP).2
      have hwu := (F.mem_neighborFinset w u).mp (mem_inter.mp (mem_inter.mp hu).1).1
      have hKw := (D.compl_of_sum7 (mem_filter.mp huA).1 (mem_filter.mp hw).1 hwu.symm
        (by rw [hJ u huP, hS3, hw4])).1
      rw [hJ u huP] at hKw
      have hKv_eq : D.R \ S = F.neighborFinset v ∩ D.R := by
        dsimp only [S]; rw [Finset.sdiff_sdiff_eq_self inter_subset_right]
      rw [hKv_eq] at hKw
      exact ⟨D.same_K_same_NU (mem_filter.mp hw).1 (mem_filter.mp hv).1 hKw, hKw⟩
    · right; exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
  have hle3 : (D.Vact.filter fun w => F.neighborFinset w ∩ D.R = F.neighborFinset v ∩ D.R).card ≤ 3 := by
    obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < P.card)
    have hu0A := (mem_inter.mp hu0).2
    have hsub : (D.Vact.filter fun w => F.neighborFinset w ∩ D.R = F.neighborFinset v ∩ D.R) ⊆
        F.neighborFinset u0 ∩ D.Vact := fun w hw => by
      have hwA := (mem_filter.mp hw).1
      have hsame := D.same_K_same_NU (mem_filter.mp hwA).1 (mem_filter.mp hv).1 (mem_filter.mp hw).2
      have hmem : u0 ∈ F.neighborFinset w ∩ D.Uact := hsame.symm ▸ hu0
      exact mem_inter.mpr ⟨(F.mem_neighborFinset u0 w).mpr ((F.mem_neighborFinset w u0).mp (mem_inter.mp hmem).1).symm, hwA⟩
    have hsp := D.dVact_eq hVp6 hu0A
    rw [hJ u0 hu0, hS3] at hsp
    exact (card_le_card hsub).trans (by omega)
  exact ⟨hP2, hS3, hJ, hdich, hle3⟩

/- Dual P2 Class Extraction for U4 (when every neighbor of U4 in Vact has deg 8) -/
lemma u4_nbr_props (D : R7Data F) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8)
    {u : Fin 23} (hu : u ∈ D.Uact) (hu4 : (F.neighborFinset u ∩ D.R).card = 4) :
    let E := F.neighborFinset u ∩ D.Vact
    let T := D.R \ (F.neighborFinset u ∩ D.R)
    E.card = 2 ∧ T.card = 3 ∧
    (∀ v ∈ E, F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R) = T) ∧
    (∀ w ∈ D.Uact, (F.neighborFinset w ∩ D.R).card = 4 →
      ((F.neighborFinset w ∩ D.Vact) = E ∧ (F.neighborFinset w ∩ D.R) = (F.neighborFinset u ∩ D.R)) ∨
      Disjoint (F.neighborFinset w ∩ D.Vact) E) ∧
    (D.Uact.filter fun w => F.neighborFinset w ∩ D.R = F.neighborFinset u ∩ D.R).card ≤ 3 := by
  intro E T
  have hE2 : E.card = 2 := by have := D.dVact_eq hVp6 hu; rw [hu4] at this; dsimp only [E]; omega
  have hT3 : T.card = 3 := by dsimp only [T]; rw [card_sdiff_of_subset inter_subset_right, D.hR, hu4]
  have hK : ∀ v ∈ E, F.degree v = 8 ∧ F.neighborFinset v ∩ D.R = T := fun v hv => by
    have hvA := (mem_inter.mp hv).2
    have hvd8 := hnoz u hu hu4 v hv
    have hv3 : 3 ≤ (F.neighborFinset v ∩ D.R).card :=
      (D.hV3 (mem_filter.mp hvA).1 hvd8).resolve_left (by have := (mem_filter.mp hvA).2; omega)
    have huv := (F.mem_neighborFinset u v).mp (mem_inter.mp hv).1
    have hle7 := D.disj_sum_le7 (mem_filter.mp hu).1 (mem_filter.mp hvA).1 huv
    exact ⟨hvd8, (D.compl_of_sum7 (mem_filter.mp hu).1 (mem_filter.mp hvA).1 huv (by omega)).1⟩
  have hdich : ∀ w ∈ D.Uact, (F.neighborFinset w ∩ D.R).card = 4 →
      ((F.neighborFinset w ∩ D.Vact) = E ∧ (F.neighborFinset w ∩ D.R) = (F.neighborFinset u ∩ D.R)) ∨
      Disjoint (F.neighborFinset w ∩ D.Vact) E := by
    intro w hw hw4
    by_cases hne : ((F.neighborFinset w ∩ D.Vact) ∩ E).Nonempty
    · left
      obtain ⟨v, hv⟩ := hne
      have hvE := (mem_inter.mp hv).2
      have hvA := (mem_inter.mp hvE).2
      have hwv := (F.mem_neighborFinset w v).mp (mem_inter.mp (mem_inter.mp hv).1).1
      have hJw := (D.compl_of_sum7 (mem_filter.mp hw).1 (mem_filter.mp hvA).1 hwv
        (by rw [(hK v hvE).2, hT3, hw4])).2
      rw [(hK v hvE).2] at hJw
      have hJu_eq : D.R \ T = F.neighborFinset u ∩ D.R := by
        dsimp only [T]; rw [Finset.sdiff_sdiff_eq_self inter_subset_right]
      rw [hJu_eq] at hJw
      exact ⟨D.same_J_same_NV (mem_filter.mp hw).1 (mem_filter.mp hu).1 hJw, hJw⟩
    · right; exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
  have hle3 : (D.Uact.filter fun w => F.neighborFinset w ∩ D.R = F.neighborFinset u ∩ D.R).card ≤ 3 := by
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < E.card)
    have hv0A := (mem_inter.mp hv0).2
    have hsub : (D.Uact.filter fun w => F.neighborFinset w ∩ D.R = F.neighborFinset u ∩ D.R) ⊆
        F.neighborFinset v0 ∩ D.Uact := fun w hw => by
      have hwA := (mem_filter.mp hw).1
      have hsame := D.same_J_same_NV (mem_filter.mp hwA).1 (mem_filter.mp hu).1 (mem_filter.mp hw).2
      have hmem : v0 ∈ F.neighborFinset w ∩ D.Vact := hsame.symm ▸ hv0
      exact mem_inter.mpr ⟨(F.mem_neighborFinset v0 w).mpr ((F.mem_neighborFinset w v0).mp (mem_inter.mp hmem).1).symm, hwA⟩
    have hsp := D.dUact_eq hUp6 hv0A
    rw [(hK v0 hv0).1, (hK v0 hv0).2, hT3] at hsp
    exact (card_le_card hsub).trans (by omega)
  exact ⟨hE2, hT3, hK, hdich, hle3⟩

/- Two disjoint pairs in U3 when |V4| >= 4 (so 4 <= |U3| and V4 = G1 ⊔ G2) -/
lemma v4_ge4_split (D : R7Data F) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (V4 : Finset (Fin 23)) (hV4_def : V4 = D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4)
    (hV4_ge4 : 4 ≤ V4.card) :
    let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
    ∃ (v1 v2 : Fin 23) (F1 F2 G1 G2 : Finset (Fin 23)),
      v1 ∈ V4 ∧ v2 ∈ V4 ∧
      F1 = F.neighborFinset v1 ∩ D.Uact ∧ F2 = F.neighborFinset v2 ∩ D.Uact ∧
      F1 ⊆ U3 ∧ F2 ⊆ U3 ∧ Disjoint F1 F2 ∧ F1.card = 2 ∧ F2.card = 2 ∧ 4 ≤ U3.card ∧
      G1 = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v1 ∩ D.R) ∧
      G2 = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v2 ∩ D.R) ∧
      Disjoint G1 G2 ∧ 1 ≤ G1.card ∧ G1.card ≤ 3 ∧ 1 ≤ G2.card ∧ G2.card ≤ 3 ∧
      (U3.card = 4 → G1 ∪ G2 = V4) := by
  intro U3
  obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < V4.card)
  have hv1A : v1 ∈ D.Vact := (mem_filter.mp (hV4_def ▸ hv1)).1
  have hv1d8 : F.degree v1 = 8 := (mem_filter.mp (hV4_def ▸ hv1)).2.1
  have hv1_4 : (F.neighborFinset v1 ∩ D.R).card = 4 := (mem_filter.mp (hV4_def ▸ hv1)).2.2
  obtain ⟨hF1_2, hS1_3, hJ1, hdich1, hle3_1⟩ := D.v4_nbr_props hUp6 hVp6 hv1A hv1d8 hv1_4
  let F1 := F.neighborFinset v1 ∩ D.Uact
  let G1 := V4.filter fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v1 ∩ D.R
  have hG1_le3 : G1.card ≤ 3 :=
    (card_le_card fun w hw => mem_filter.mpr ⟨(mem_filter.mp (hV4_def ▸ (mem_filter.mp hw).1)).1,
      (mem_filter.mp hw).2⟩).trans hle3_1
  have hG1_ge1 : 1 ≤ G1.card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨hv1, rfl⟩⟩
  have hrem_pos : 0 < (V4 \ G1).card := by
    rw [card_sdiff_of_subset (show G1 ⊆ V4 from filter_subset _ _)]; omega
  obtain ⟨v2, hv2s⟩ := card_pos.mp hrem_pos
  have hv2 := (mem_sdiff.mp hv2s).1
  have hv2A : v2 ∈ D.Vact := (mem_filter.mp (hV4_def ▸ hv2)).1
  have hv2d8 : F.degree v2 = 8 := (mem_filter.mp (hV4_def ▸ hv2)).2.1
  have hv2_4 : (F.neighborFinset v2 ∩ D.R).card = 4 := (mem_filter.mp (hV4_def ▸ hv2)).2.2
  have hv2_ne : F.neighborFinset v2 ∩ D.R ≠ F.neighborFinset v1 ∩ D.R := fun eq =>
    (mem_sdiff.mp hv2s).2 (mem_filter.mpr ⟨hv2, eq⟩)
  obtain ⟨hF2_2, hS2_3, hJ2, hdich2, hle3_2⟩ := D.v4_nbr_props hUp6 hVp6 hv2A hv2d8 hv2_4
  let F2 := F.neighborFinset v2 ∩ D.Uact
  let G2 := V4.filter fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v2 ∩ D.R
  have hdisF : Disjoint F1 F2 := ((hdich1 v2 hv2A hv2d8 hv2_4).resolve_left fun h => hv2_ne h.2).symm
  have hF1_sub : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ1 u hu, hS1_3]⟩
  have hF2_sub : F2 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ2 u hu, hS2_3]⟩
  have hU3_ge4 : 4 ≤ U3.card := by
    have hc := card_le_card (union_subset hF1_sub hF2_sub)
    rw [card_union_of_disjoint hdisF, hF1_2, hF2_2] at hc; exact hc
  have hdisG : Disjoint G1 G2 := disjoint_left.mpr fun w h1 h2 =>
    hv2_ne ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)
  have hG2_le3 : G2.card ≤ 3 :=
    (card_le_card fun w hw => mem_filter.mpr ⟨(mem_filter.mp (hV4_def ▸ (mem_filter.mp hw).1)).1,
      (mem_filter.mp hw).2⟩).trans hle3_2
  have hG2_ge1 : 1 ≤ G2.card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨hv2, rfl⟩⟩
  refine ⟨v1, v2, F1, F2, G1, G2, hv1, hv2, rfl, rfl, hF1_sub, hF2_sub, hdisF, hF1_2, hF2_2,
    hU3_ge4, rfl, rfl, hdisG, hG1_ge1, hG1_le3, hG2_ge1, hG2_le3, ?_⟩
  intro hU3_4
  have hF12_eq : F1 ∪ F2 = U3 := eq_of_subset_of_card_le (union_subset hF1_sub hF2_sub)
    (by rw [card_union_of_disjoint hdisF, hF1_2, hF2_2, hU3_4])
  ext v; simp only [G1, G2, mem_union, mem_filter]
  refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
  have hvA := (mem_filter.mp (hV4_def ▸ hv)).1
  have hvd8 := (mem_filter.mp (hV4_def ▸ hv)).2.1
  have hv4 := (mem_filter.mp (hV4_def ▸ hv)).2.2
  obtain ⟨hFv2, _, hJv, _, _⟩ := D.v4_nbr_props hUp6 hVp6 hvA hvd8 hv4
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset v ∩ D.Uact).card)
  have huU3 : u ∈ U3 := mem_filter.mpr ⟨(mem_inter.mp hu).2, by
    rw [hJv u hu, card_sdiff_of_subset inter_subset_right, D.hR, hv4]⟩
  rw [← hF12_eq] at huU3
  rcases mem_union.mp huU3 with hu1 | hu2
  · left; exact ⟨hv, ((hdich1 v hvA hvd8 hv4).resolve_right fun hd => disjoint_left.mp hd hu hu1).2⟩
  · right; exact ⟨hv, ((hdich2 v hvA hvd8 hv4).resolve_right fun hd => disjoint_left.mp hd hu hu2).2⟩

/- Dual: Two disjoint pairs in V3 when |U4| >= 4 and no U4 sees z -/
lemma u4_ge4_split (D : R7Data F) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8)
    (U4 : Finset (Fin 23)) (hU4_def : U4 = D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4)
    (hU4_ge4 : 4 ≤ U4.card) :
    let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
    ∃ (u1 u2 : Fin 23) (E1 E2 H1 H2 : Finset (Fin 23)),
      u1 ∈ U4 ∧ u2 ∈ U4 ∧
      E1 = F.neighborFinset u1 ∩ D.Vact ∧ E2 = F.neighborFinset u2 ∩ D.Vact ∧
      E1 ⊆ V3 ∧ E2 ⊆ V3 ∧ Disjoint E1 E2 ∧ E1.card = 2 ∧ E2.card = 2 ∧ 4 ≤ V3.card ∧
      H1 = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u1 ∩ D.R) ∧
      H2 = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u2 ∩ D.R) ∧
      Disjoint H1 H2 ∧ 1 ≤ H1.card ∧ H1.card ≤ 3 ∧ 1 ≤ H2.card ∧ H2.card ≤ 3 ∧
      (V3.card = 4 → H1 ∪ H2 = U4) := by
  intro V3
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < U4.card)
  have hu1f : u1 ∈ D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4 := hU4_def ▸ hu1
  have hu1A : u1 ∈ D.Uact := (mem_filter.mp hu1f).1
  have hu1_4 : (F.neighborFinset u1 ∩ D.R).card = 4 := (mem_filter.mp hu1f).2
  obtain ⟨hE1_2, hT1_3, hK1, hdich1, hle3_1⟩ := D.u4_nbr_props hUp6 hVp6 hnoz hu1A hu1_4
  let E1 := F.neighborFinset u1 ∩ D.Vact
  let H1 := U4.filter fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u1 ∩ D.R
  have hH1_le3 : H1.card ≤ 3 :=
    (card_le_card fun w hw => mem_filter.mpr ⟨(mem_filter.mp (hU4_def ▸ (mem_filter.mp hw).1)).1,
      (mem_filter.mp hw).2⟩).trans hle3_1
  have hH1_ge1 : 1 ≤ H1.card := card_pos.mpr ⟨u1, mem_filter.mpr ⟨hu1, rfl⟩⟩
  have hrem_pos : 0 < (U4 \ H1).card := by
    rw [card_sdiff_of_subset (show H1 ⊆ U4 from filter_subset _ _)]; omega
  obtain ⟨u2, hu2s⟩ := card_pos.mp hrem_pos
  have hu2 := (mem_sdiff.mp hu2s).1
  have hu2f : u2 ∈ D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4 := hU4_def ▸ hu2
  have hu2A : u2 ∈ D.Uact := (mem_filter.mp hu2f).1
  have hu2_4 : (F.neighborFinset u2 ∩ D.R).card = 4 := (mem_filter.mp hu2f).2
  have hu2_ne : F.neighborFinset u2 ∩ D.R ≠ F.neighborFinset u1 ∩ D.R := fun eq =>
    (mem_sdiff.mp hu2s).2 (mem_filter.mpr ⟨hu2, eq⟩)
  obtain ⟨hE2_2, hT2_3, hK2, hdich2, hle3_2⟩ := D.u4_nbr_props hUp6 hVp6 hnoz hu2A hu2_4
  let E2 := F.neighborFinset u2 ∩ D.Vact
  let H2 := U4.filter fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u2 ∩ D.R
  have hdisE : Disjoint E1 E2 := ((hdich1 u2 hu2A hu2_4).resolve_left fun h => hu2_ne h.2).symm
  have hE1_sub : E1 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK1 v hv).1, by rw [(hK1 v hv).2, hT1_3]⟩
  have hE2_sub : E2 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK2 v hv).1, by rw [(hK2 v hv).2, hT2_3]⟩
  have hV3_ge4 : 4 ≤ V3.card := by
    have hc := card_le_card (union_subset hE1_sub hE2_sub)
    rw [card_union_of_disjoint hdisE, hE1_2, hE2_2] at hc; exact hc
  have hdisH : Disjoint H1 H2 := disjoint_left.mpr fun w h1 h2 =>
    hu2_ne ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)
  have hH2_le3 : H2.card ≤ 3 :=
    (card_le_card fun w hw => mem_filter.mpr ⟨(mem_filter.mp (hU4_def ▸ (mem_filter.mp hw).1)).1,
      (mem_filter.mp hw).2⟩).trans hle3_2
  have hH2_ge1 : 1 ≤ H2.card := card_pos.mpr ⟨u2, mem_filter.mpr ⟨hu2, rfl⟩⟩
  refine ⟨u1, u2, E1, E2, H1, H2, hu1, hu2, rfl, rfl, hE1_sub, hE2_sub, hdisE, hE1_2, hE2_2,
    hV3_ge4, rfl, rfl, hdisH, hH1_ge1, hH1_le3, hH2_ge1, hH2_le3, ?_⟩
  intro hV3_4
  have hE12_eq : E1 ∪ E2 = V3 := eq_of_subset_of_card_le (union_subset hE1_sub hE2_sub)
    (by rw [card_union_of_disjoint hdisE, hE1_2, hE2_2, hV3_4])
  ext u; simp only [H1, H2, mem_union, mem_filter]
  refine ⟨fun h => h.elim And.left And.left, fun hu => ?_⟩
  have huA := (mem_filter.mp (hU4_def ▸ hu)).1
  have hu4 := (mem_filter.mp (hU4_def ▸ hu)).2
  obtain ⟨hEu2, _, hKu, _, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz huA hu4
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset u ∩ D.Vact).card)
  have hvV3 : v ∈ V3 := mem_filter.mpr ⟨(mem_inter.mp hv).2, (hKu v hv).1, by
    rw [(hKu v hv).2, card_sdiff_of_subset inter_subset_right, D.hR, hu4]⟩
  rw [← hE12_eq] at hvV3
  rcases mem_union.mp hvV3 with hv1 | hv2
  · left; exact ⟨hu, ((hdich1 u huA hu4).resolve_right fun hd => disjoint_left.mp hd hv hv1).2⟩
  · right; exact ⟨hu, ((hdich2 u huA hu4).resolve_right fun hd => disjoint_left.mp hd hv hv2).2⟩

/- Section 4B: Regime 3 (eps = 0, |Uact| = 6, |Vact| = 6, dR in {2, 3, 4}) -/

lemma eps0_dR2_411_false (D : R7Data F) (h0 : D.eps = 0) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 4)
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 2)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 4)
    (hV3_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3).card = 4)
    (hV4_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4).card = 1)
    (hV6_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 6).card = 1) : False := by
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let V3 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4
  let V6 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 6
  change U3.card = 2 at hU3_card
  change U4.card = 4 at hU4_card
  change V3.card = 4 at hV3_card
  change V4.card = 1 at hV4_card
  change V6.card = 1 at hV6_card
  have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 :=
    fun _ _ _ v hv => D.hdegV0 h0 v (mem_filter.mp (mem_inter.mp hv).2).1
  have hV3_eq : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3) = V3 := by
    ext v; simp only [V3, mem_filter]
    exact ⟨fun ⟨hv, _, h3⟩ => ⟨hv, h3⟩, fun ⟨hv, h3⟩ => ⟨hv, D.hdegV0 h0 v (mem_filter.mp hv).1, h3⟩⟩
  obtain ⟨u1, u2, E1, E2, H1, H2, hu1, hu2, hE1_def, hE2_def, hE1V3, hE2V3, hdisE, hE1_2, hE2_2, _,
    hH1_def, hH2_def, hdisH, hH1_1, hH1_3, hH2_1, hH2_3, hH12_eq⟩ :=
    D.u4_ge4_split hUp6 hVp6 hnoz U4 rfl (by omega)
  rw [hV3_eq] at hE1V3 hE2V3 hH12_eq
  have hH12_all : H1 ∪ H2 = U4 := hH12_eq hV3_card
  have hE12_all : E1 ∪ E2 = V3 := eq_of_subset_of_card_le (union_subset hE1V3 hE2V3)
    (by rw [card_union_of_disjoint hdisE, hE1_2, hE2_2, hV3_card])
  obtain ⟨vs, hvs_eq⟩ := card_eq_one.mp hV4_card
  have hvs : vs ∈ V4 := hvs_eq.symm ▸ mem_singleton_self vs
  have hvsA : vs ∈ D.Vact := (mem_filter.mp hvs).1
  have hvsd8 : F.degree vs = 8 := D.hdegV0 h0 vs (mem_filter.mp hvsA).1
  have hvs4 : (F.neighborFinset vs ∩ D.R).card = 4 := (mem_filter.mp hvs).2
  obtain ⟨hFs2, hS3, hJs, _, _⟩ := D.v4_nbr_props hUp6 hVp6 hvsA hvsd8 hvs4
  have hU3_eq_Nvs : F.neighborFinset vs ∩ D.Uact = U3 := eq_of_subset_of_card_le
    (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJs u hu, hS3]⟩) (by omega)
  have hU3_same : ∀ a ∈ U3, ∀ b ∈ U3, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R := fun a ha b hb => by
    rw [hJs a (hU3_eq_Nvs.symm ▸ ha), hJs b (hU3_eq_Nvs.symm ▸ hb)]
  have hUact_eq : U3 ∪ U4 = D.Uact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
      hU3_card, hU4_card, hUp6])
  -- Each v in E1 has d_{Uact}(v) = 3, sees H1 (size h1 in {1..3}) and misses H2, so d_{U3}(v) = 3 - h1 in {0, 2}!
  have hH_sum : H1.card + H2.card = 4 := by rw [← card_union_of_disjoint hdisH, hH12_all, hU4_card]
  have hH_parity : ∀ (u0 : Fin 23) (E0 H0 : Finset (Fin 23)),
      u0 ∈ U4 → E0 = F.neighborFinset u0 ∩ D.Vact → E0.card = 2 →
      H0 = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u0 ∩ D.R) →
      (∀ v ∈ E0, (F.neighborFinset v ∩ U4) = H0) →
      (H0.card = 1 ∧ ∀ v ∈ E0, U3 ⊆ F.neighborFinset v) ∨
      (H0.card = 3 ∧ ∀ v ∈ E0, Disjoint U3 (F.neighborFinset v)) := by
    intro u0 E0 H0 hu0 hE0 hE0_2 hH0 hE0U4
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < E0.card)
    have hv0A := (mem_inter.mp (hE0 ▸ hv0)).2
    have hK0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v0 (hE0 ▸ hv0)
    have hsp := D.dUact_eq hUp6 hv0A
    rw [hK0.1, hK0.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu0).2] at hsp
    have hdisU34 : Disjoint U3 U4 := disjoint_left.mpr fun _ h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsplit : (F.neighborFinset v0 ∩ D.Uact).card =
        (F.neighborFinset v0 ∩ U3).card + H0.card := by
      conv_lhs => rw [← hUact_eq, inter_union_distrib_left]
      rw [card_union_of_disjoint (hdisU34.mono inter_subset_right inter_subset_right), hE0U4 v0 hv0]
    have hev : (F.neighborFinset v0 ∩ U3).card = 0 ∨ (F.neighborFinset v0 ∩ U3).card = 2 :=
      D.even_deg_pair_U ((filter_subset _ _).trans (filter_subset _ _)) hU3_card hU3_same (mem_filter.mp hv0A).1
    rcases hev with hzero | htwo
    · right; refine ⟨by omega, fun v hv => ?_⟩
      have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v (hE0 ▸ hv)
      have hsame := D.same_K_same_NU (mem_filter.mp (mem_inter.mp (hE0 ▸ hv)).2).1 (mem_filter.mp hv0A).1
        (hKv.2.trans hK0.2.symm)
      refine disjoint_left.mpr fun u huU3 huv => ?_
      have hu0' : u ∈ F.neighborFinset v0 ∩ U3 := by
        have hmem : u ∈ F.neighborFinset v ∩ D.Uact := mem_inter.mpr ⟨huv, (mem_filter.mp huU3).1⟩
        rw [hsame] at hmem; exact mem_inter.mpr ⟨(mem_inter.mp hmem).1, huU3⟩
      have := card_pos.mpr ⟨u, hu0'⟩; omega
    · left; refine ⟨by omega, fun v hv u huU3 => ?_⟩
      have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v (hE0 ▸ hv)
      have hsame := D.same_K_same_NU (mem_filter.mp (mem_inter.mp (hE0 ▸ hv)).2).1 (mem_filter.mp hv0A).1
        (hKv.2.trans hK0.2.symm)
      have hsub : U3 ⊆ F.neighborFinset v0 ∩ U3 := by
        rw [eq_of_subset_of_card_le inter_subset_right (by omega : U3.card ≤ (F.neighborFinset v0 ∩ U3).card)]
      have hmem : u ∈ F.neighborFinset v0 ∩ D.Uact :=
        mem_inter.mpr ⟨(mem_inter.mp (hsub huU3)).1, (mem_filter.mp huU3).1⟩
      rw [← hsame] at hmem; exact (mem_inter.mp hmem).1
  have hE1_U4 : ∀ v ∈ E1, F.neighborFinset v ∩ U4 = H1 := fun v hv => by
    have hK1 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu1).1 (mem_filter.mp hu1).2).2.2.1 v (hE1_def ▸ hv)
    ext u; simp only [hH1_def, mem_inter, mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨vu, huU4⟩
      have hJu := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_inter.mp (hE1_def ▸ hv)).2).1
        vu.symm (by rw [hK1.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu1).2, (mem_filter.mp huU4).2])).2
      rw [hK1.2, Finset.sdiff_sdiff_eq_self inter_subset_right] at hJu
      exact ⟨huU4, hJu⟩
    · rintro ⟨huU4, heq⟩
      have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_filter.mp hu1).1).1 heq
      have hmem : v ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ (hE1_def ▸ hv)
      exact ⟨((F.mem_neighborFinset u v).mp (mem_inter.mp hmem).1).symm, huU4⟩
  have hE2_U4 : ∀ v ∈ E2, F.neighborFinset v ∩ U4 = H2 := fun v hv => by
    have hK2 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu2).1 (mem_filter.mp hu2).2).2.2.1 v (hE2_def ▸ hv)
    ext u; simp only [hH2_def, mem_inter, mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨vu, huU4⟩
      have hJu := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_inter.mp (hE2_def ▸ hv)).2).1
        vu.symm (by rw [hK2.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu2).2, (mem_filter.mp huU4).2])).2
      rw [hK2.2, Finset.sdiff_sdiff_eq_self inter_subset_right] at hJu
      exact ⟨huU4, hJu⟩
    · rintro ⟨huU4, heq⟩
      have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_filter.mp hu2).1).1 heq
      have hmem : v ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ (hE2_def ▸ hv)
      exact ⟨((F.mem_neighborFinset u v).mp (mem_inter.mp hmem).1).symm, huU4⟩
  have hp1 := hH_parity u1 E1 H1 hu1 hE1_def hE1_2 hH1_def hE1_U4
  have hp2 := hH_parity u2 E2 H2 hu2 hE2_def hE2_2 hH2_def hE2_U4
  -- WLOG H1 has card 3 (misses U3) and H2 has card 1 (E2 sees U3)!
  have hkill : ∀ (uA uB : Fin 23) (EA EB HA HB : Finset (Fin 23)),
      uA ∈ U4 → uB ∈ U4 →
      EA = F.neighborFinset uA ∩ D.Vact → EB = F.neighborFinset uB ∩ D.Vact →
      Disjoint EA EB → EA.card = 2 → EB.card = 2 → EA ∪ EB = V3 →
      HA = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset uA ∩ D.R) →
      HB = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset uB ∩ D.R) →
      Disjoint HA HB → HA ∪ HB = U4 → HA.card = 3 → HB.card = 1 →
      (∀ v ∈ EB, U3 ⊆ F.neighborFinset v) → False := by
    intro uA uB EA EB HA HB huA huB hEA hEB hdisE' hEA2 hEB2 hEAB hHA hHB hdisH' hHAB hHA3 hHB1 hEB_U3
    let TA := D.R \ (F.neighborFinset uA ∩ D.R)
    let TB := D.R \ (F.neighborFinset uB ∩ D.R)
    have hTA3 : TA.card = 3 := by dsimp only [TA]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huA).2]
    have hTB3 : TB.card = 3 := by dsimp only [TB]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huB).2]
    obtain ⟨vB0, hvB0⟩ := card_pos.mp (by omega : 0 < EB.card)
    have hKvB0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 vB0 (hEB ▸ hvB0)
    have hdisT : Disjoint TA TB := disjoint_left.mpr fun x hxA hxB => by
      have hxR : x ∈ D.R := (mem_sdiff.mp hxA).1
      have hnoU : (F.neighborFinset x ∩ D.U).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
        have xu := (F.mem_neighborFinset x u).mp (mem_inter.mp hu).1
        have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
          card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩⟩⟩
        rw [← hUact_eq] at huA'
        rcases mem_union.mp huA' with hu3 | hu4
        · have hvB0u := (F.mem_neighborFinset vB0 u).mp (hEB_U3 vB0 hvB0 hu3)
          exact disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu3).1).1
            (mem_filter.mp (mem_inter.mp (hEB ▸ hvB0)).2).1).mp hvB0u.symm)
            (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) (hKvB0.2.symm ▸ hxB)
        · rw [← hHAB] at hu4
          rcases mem_union.mp hu4 with h1 | h2
          · rw [hHA] at h1; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp h1).2 ▸
              mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩)
          · rw [hHB] at h2; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp h2).2 ▸
              mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩))
      have := D.dU_ge2 hxR; omega
    have hiA : ∀ x ∈ D.R \ TA, ∀ y ∈ D.R \ TA, ¬ F.Adj x y := fun x hx y hy => by
      dsimp only [TA] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
      exact independent_neighbors F D.tf uA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    have hiB : ∀ x ∈ D.R \ TB, ∀ y ∈ D.R \ TB, ¬ F.Adj x y := fun x hx y hy => by
      dsimp only [TB] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
      exact independent_neighbors F D.tf uB x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hTA3 hTB3 hdisT hiA hiB
    -- Check e(U, TA) >= 8 forces S = TA!
    have hTA_ind : ∀ x ∈ TA, ∀ y ∈ TA, ¬ F.Adj x y := by
      obtain ⟨vA0, hvA0⟩ := card_pos.mp (by omega : 0 < EA.card)
      have hKvA0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huA).1 (mem_filter.mp huA).2).2.2.1 vA0 (hEA ▸ hvA0)
      intro x hx y hy
      have hx' : x ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hx
      have hy' : y ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hy
      exact independent_neighbors F D.tf vA0 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
    have hpTA := D.pinned_U TA sdiff_subset hTA_ind
    rw [hTA3] at hpTA
    have hS_eq_TA : D.R \ (F.neighborFinset vs ∩ D.R) = TA := by
      obtain ⟨u30, hu30⟩ := card_pos.mp (by omega : 0 < U3.card)
      have hJ30 : F.neighborFinset u30 ∩ D.R = D.R \ (F.neighborFinset vs ∩ D.R) :=
        hJs u30 (hU3_eq_Nvs.symm ▸ hu30)
      have hsub : TA ⊆ F.neighborFinset u30 ∩ D.R := by
        by_contra hnot
        have hlt3 : (F.neighborFinset u30 ∩ TA).card ≤ 2 := by
          have hle := card_le_card (inter_subset_right : F.neighborFinset u30 ∩ TA ⊆ TA)
          by_contra! hge3
          have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset u30 ∩ TA ⊆ TA) (by omega)
          exact hnot fun x hx => mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hx)).1, sdiff_subset hx⟩
        have hsum_le : (∑ x ∈ TA, (F.neighborFinset x ∩ D.U).card) ≤ 7 := by
          have hU_TA : (∑ x ∈ TA, (F.neighborFinset x ∩ D.U).card) =
              ∑ u ∈ D.Uact, (F.neighborFinset u ∩ TA).card := by
            rw [sum_flip F TA D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
            have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ TA).card) = 0 :=
              sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
                (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
                  card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
            omega
          rw [hU_TA, ← hUact_eq, sum_union (disjoint_left.mpr fun _ h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
            ← hHAB, sum_union hdisH']
          have hHA0 : (∑ u ∈ HA, (F.neighborFinset u ∩ TA).card) = 0 :=
            sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
              rw [hHA] at hu
              exact (mem_sdiff.mp (mem_inter.mp hx).2).2 ((mem_filter.mp hu).2 ▸
                mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
          have hHB3 : (∑ u ∈ HB, (F.neighborFinset u ∩ TA).card) ≤ 3 := by
            calc _ ≤ ∑ _u ∈ HB, 3 := sum_le_sum fun _ _ => (card_le_card inter_subset_right).trans_eq hTA3
                 _ = 3 := by rw [sum_const, smul_eq_mul, hHB1, one_mul]
          have hU3_4 : (∑ u ∈ U3, (F.neighborFinset u ∩ TA).card) ≤ 4 := by
            calc _ ≤ ∑ _u ∈ U3, 2 := sum_le_sum fun u hu => by
                   have hsame : F.neighborFinset u ∩ TA = F.neighborFinset u30 ∩ TA := by
                     ext x; simp only [mem_inter]
                     exact ⟨fun ⟨hux, hxA⟩ => ⟨(mem_inter.mp ((hU3_same u hu u30 hu30) ▸
                         mem_inter.mpr ⟨hux, sdiff_subset hxA⟩)).1, hxA⟩,
                       fun ⟨hux, hxA⟩ => ⟨(mem_inter.mp ((hU3_same u hu u30 hu30).symm ▸
                         mem_inter.mpr ⟨hux, sdiff_subset hxA⟩)).1, hxA⟩⟩
                   rw [hsame]; exact hlt3
                 _ = 4 := by rw [sum_const, smul_eq_mul, hU3_card]
          omega
        omega
      rw [← hJ30]
      exact (eq_of_subset_of_card_le hsub (by rw [hJ30, hS3, hTA3])).symm
    have hKvs_eq : F.neighborFinset vs ∩ D.R = D.R \ TA := by
      rw [← hS_eq_TA, Finset.sdiff_sdiff_eq_self inter_subset_right]
    -- Compute d_U(x) for every x in R: x in TA u TB => d_U(x) = 3!
    have hdU_TA : ∀ x ∈ TA, (F.neighborFinset x ∩ D.U).card = 3 := fun x hx => by
      have heq : F.neighborFinset x ∩ D.U = U3 ∪ HB := by
        ext u; simp only [mem_inter, mem_union, mem_neighborFinset]
        constructor
        · rintro ⟨xu, huU⟩
          have huA' : u ∈ D.Uact := mem_filter.mpr ⟨huU,
            card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩⟩⟩
          rw [← hUact_eq] at huA'
          rcases mem_union.mp huA' with h3 | h4
          · exact Or.inl h3
          · rw [← hHAB] at h4
            rcases mem_union.mp h4 with h1 | h2
            · rw [hHA] at h1
              exact ((mem_sdiff.mp hx).2 ((mem_filter.mp h1).2 ▸
                mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩)).elim
            · exact Or.inr h2
        · rintro (hu3 | huB')
          · have hmem : x ∈ F.neighborFinset u ∩ D.R := by
              rw [hJs u (hU3_eq_Nvs.symm ▸ hu3), hS_eq_TA]; exact hx
            exact ⟨((F.mem_neighborFinset u x).mp (mem_inter.mp hmem).1).symm, (mem_filter.mp (mem_filter.mp hu3).1).1⟩
          · rw [hHB] at huB'
            have hx_notB : x ∉ TB := fun hxB => disjoint_left.mp hdisT hx hxB
            have hmem : x ∈ F.neighborFinset uB ∩ D.R := by
              by_contra hnot; exact hx_notB (mem_sdiff.mpr ⟨sdiff_subset hx, hnot⟩)
            rw [← (mem_filter.mp huB').2] at hmem
            exact ⟨((F.mem_neighborFinset u x).mp (mem_inter.mp hmem).1).symm,
              (mem_filter.mp (mem_filter.mp (mem_filter.mp huB').1).1).1⟩
      rw [heq, card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
        have h4 : _ ∈ U4 := (mem_filter.mp (hHB ▸ h2)).1
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h4).2; omega), hU3_card, hHB1]
    have hdU_TB : ∀ x ∈ TB, (F.neighborFinset x ∩ D.U).card = 3 := fun x hx => by
      have heq : F.neighborFinset x ∩ D.U = HA := by
        ext u; simp only [mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨xu, huU⟩
          have huA' : u ∈ D.Uact := mem_filter.mpr ⟨huU,
            card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩⟩⟩
          rw [← hUact_eq] at huA'
          rcases mem_union.mp huA' with h3 | h4
          · have hmem : x ∈ F.neighborFinset u ∩ D.R :=
              mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩
            rw [hJs u (hU3_eq_Nvs.symm ▸ h3), hS_eq_TA] at hmem
            exact (disjoint_left.mp hdisT hmem hx).elim
          · rw [← hHAB] at h4
            rcases mem_union.mp h4 with h1 | h2
            · exact h1
            · rw [hHB] at h2
              exact ((mem_sdiff.mp hx).2 ((mem_filter.mp h2).2 ▸
                mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩)).elim
        · intro huA'
          rw [hHA] at huA'
          have hx_notA : x ∉ TA := fun hxA => disjoint_left.mp hdisT hxA hx
          have hmem : x ∈ F.neighborFinset uA ∩ D.R := by
            by_contra hnot; exact hx_notA (mem_sdiff.mpr ⟨sdiff_subset hx, hnot⟩)
          rw [← (mem_filter.mp huA').2] at hmem
          exact ⟨((F.mem_neighborFinset u x).mp (mem_inter.mp hmem).1).symm,
            (mem_filter.mp (mem_filter.mp (mem_filter.mp huA').1).1).1⟩
      rw [heq, hHA3]
    -- Star center a of V6 has d_R(a) = 2!
    obtain ⟨v6, hv6_eq⟩ := card_eq_one.mp hV6_card
    have hv6 : v6 ∈ V6 := hv6_eq.symm ▸ mem_singleton_self v6
    have hv6A : v6 ∈ D.Vact := (mem_filter.mp hv6).1
    have hv6_6 : (F.neighborFinset v6 ∩ D.R).card = 6 := (mem_filter.mp hv6).2
    obtain ⟨a, haR, ha_eq, ha_dR2⟩ := D.six_set_star (dR := 2) hdR inter_subset_right hv6_6
      (fun x hx y hy => independent_neighbors F D.tf v6 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    have ha_ne_y : a ≠ y := fun eq => by rw [eq] at ha_dR2; omega
    have ha_not_TB : a ∉ TB := fun haB => by
      have hsub : insert vs EB ⊆ F.neighborFinset a ∩ D.Vp := insert_subset
        (mem_inter.mpr ⟨(F.mem_neighborFinset a vs).mpr ((F.mem_neighborFinset vs a).mp
          (mem_inter.mp (hKvs_eq.symm ▸ mem_sdiff.mpr ⟨haR, fun haA => disjoint_left.mp hdisT haA haB⟩)).1).symm,
          (mem_filter.mp hvsA).1⟩)
        (fun v hv => by
          have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 v (hEB ▸ hv)
          have ha_in : a ∈ F.neighborFinset v ∩ D.R := by rw [hKv.2]; exact haB
          exact mem_inter.mpr ⟨(F.mem_neighborFinset a v).mpr
            ((F.mem_neighborFinset v a).mp (mem_inter.mp ha_in).1).symm,
            (mem_filter.mp (mem_inter.mp (hEB ▸ hv)).2).1⟩)
      have hvs_not : vs ∉ EB := fun h => by
        have h3 := (mem_filter.mp (hEAB ▸ mem_union_right EA h)).2; omega
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem hvs_not, hEB2] at hcard
      have hsp := D.deg_split a; have hd7 := (D.hdegR a haR).2.2; have hdU := hdU_TB a haB
      omega
    have ha_in_TA : a ∈ TA := by
      by_contra hnot
      have hmem : a ∈ D.R \ (TA ∪ TB) := mem_sdiff.mpr ⟨haR, fun h => (mem_union.mp h).elim hnot ha_not_TB⟩
      rw [hy_eq] at hmem; exact ha_ne_y (mem_singleton.mp hmem)
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset a ∩ D.R).card)
    have hwR := (mem_inter.mp hw).2
    have haw := (F.mem_neighborFinset a w).mp (mem_inter.mp hw).1
    have hw_not_TA : w ∉ TA := fun hwA => hTA_ind a ha_in_TA w hwA haw
    have hw_ne_y : w ≠ y := fun eq => by
      subst eq; have := card_pos.mpr ⟨a, mem_inter.mpr ⟨(F.mem_neighborFinset w a).mpr haw.symm, haR⟩⟩; omega
    have hw_in_TB : w ∈ TB := by
      by_contra hnot
      have hmem : w ∈ D.R \ (TA ∪ TB) := mem_sdiff.mpr ⟨hwR, fun h => (mem_union.mp h).elim hw_not_TA hnot⟩
      rw [hy_eq] at hmem; exact hw_ne_y (mem_singleton.mp hmem)
    have hw_ne_a : w ≠ a := haw.ne.symm
    have hw_in_Kv6 : w ∈ F.neighborFinset v6 ∩ D.R := by
      by_contra hnot
      exact hw_ne_a (mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨hwR, hnot⟩))
    have hsubV : insert v6 (insert vs EB) ⊆ F.neighborFinset w ∩ D.Vp :=
      insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset w v6).mpr
        ((F.mem_neighborFinset v6 w).mp (mem_inter.mp hw_in_Kv6).1).symm, (mem_filter.mp hv6A).1⟩)
        (insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset w vs).mpr ((F.mem_neighborFinset vs w).mp
          (mem_inter.mp (hKvs_eq.symm ▸ mem_sdiff.mpr ⟨hwR, hw_not_TA⟩)).1).symm, (mem_filter.mp hvsA).1⟩)
        (fun v hv => by
          have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 v (hEB ▸ hv)
          have hw_in : w ∈ F.neighborFinset v ∩ D.R := by rw [hKv.2]; exact hw_in_TB
          exact mem_inter.mpr ⟨(F.mem_neighborFinset w v).mpr
            ((F.mem_neighborFinset v w).mp (mem_inter.mp hw_in).1).symm,
            (mem_filter.mp (mem_inter.mp (hEB ▸ hv)).2).1⟩))
    have hvs_not : vs ∉ EB := fun h => by
      have h3 := (mem_filter.mp (hEAB ▸ mem_union_right EA h)).2; omega
    have hv6_not : v6 ∉ insert vs EB := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · omega
      · have h3 := (mem_filter.mp (hEAB ▸ mem_union_right EA h')).2; omega
    have hcardV := card_le_card hsubV
    rw [card_insert_of_notMem hv6_not, card_insert_of_notMem hvs_not, hEB2] at hcardV
    have hdR_w : 1 ≤ (F.neighborFinset w ∩ D.R).card :=
      card_pos.mpr ⟨a, mem_inter.mpr ⟨(F.mem_neighborFinset w a).mpr haw.symm, haR⟩⟩
    have hsp_w := D.deg_split w
    have hd7_w := (D.hdegR w hwR).2.2
    have hdU_w := hdU_TB w hw_in_TB
    omega
  rcases hp1 with ⟨h1_1, h1_U3⟩ | ⟨h1_3, _⟩
  · rcases hp2 with ⟨h2_1, _⟩ | ⟨h2_3, _⟩
    · omega
    · exact hkill u2 u1 E2 E1 H2 H1 hu2 hu1 hE2_def hE1_def hdisE.symm hE2_2 hE1_2 (union_comm E2 E1 ▸ hE12_all)
        hH2_def hH1_def hdisH.symm (union_comm H2 H1 ▸ hH12_all) h2_3 h1_1 h1_U3
  · rcases hp2 with ⟨h2_1, h2_U3⟩ | ⟨h2_3, _⟩
    · exact hkill u1 u2 E1 E2 H1 H2 hu1 hu2 hE1_def hE2_def hdisE hE1_2 hE2_2 hE12_all
        hH1_def hH2_def hdisH hH12_all h1_3 h2_1 h2_U3
    · omega

lemma eps0_dR3_false (D : R7Data F) (h0 : D.eps = 0) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 3)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 3)
    (hV3_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3).card = 3)
    (hV4_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4).card = 3) : False := by
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let V3 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4
  change U3.card = 3 at hU3_card
  change U4.card = 3 at hU4_card
  change V3.card = 3 at hV3_card
  change V4.card = 3 at hV4_card
  have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 :=
    fun _ _ _ v hv => D.hdegV0 h0 v (mem_filter.mp (mem_inter.mp hv).2).1
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < U4.card)
  obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < V4.card)
  obtain ⟨hE1_2, hT1_3, hK1, hdichU, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu1).1 (mem_filter.mp hu1).2
  obtain ⟨hF1_2, hS1_3, hJ1, hdichV, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv1).1
    (D.hdegV0 h0 v1 (mem_filter.mp (mem_filter.mp hv1).1).1) (mem_filter.mp hv1).2
  let E1 := F.neighborFinset u1 ∩ D.Vact
  let F1 := F.neighborFinset v1 ∩ D.Uact
  have hE1_V3 : E1 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, by rw [(hK1 v hv).2, hT1_3]⟩
  have hF1_U3 : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ1 u hu, hS1_3]⟩
  have hall_U4 : ∀ u ∈ U4, F.neighborFinset u ∩ D.Vact = E1 := fun u hu => by
    rcases hdichU u (mem_filter.mp hu).1 (mem_filter.mp hu).2 with ⟨heq, _⟩ | hdis
    · exact heq
    · obtain ⟨hE2, hT2, hK2, _, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu).1 (mem_filter.mp hu).2
      have hsub : (F.neighborFinset u ∩ D.Vact) ∪ E1 ⊆ V3 := union_subset
        (fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, by rw [(hK2 v hv).2, hT2]⟩) hE1_V3
      have hc := card_le_card hsub; rw [card_union_of_disjoint hdis, hE2, hE1_2, hV3_card] at hc; omega
  have hall_V4 : ∀ v ∈ V4, F.neighborFinset v ∩ D.Uact = F1 := fun v hv => by
    have hvd8 := D.hdegV0 h0 v (mem_filter.mp (mem_filter.mp hv).1).1
    rcases hdichV v (mem_filter.mp hv).1 hvd8 (mem_filter.mp hv).2 with ⟨heq, _⟩ | hdis
    · exact heq
    · obtain ⟨hF2, hS2, hJ2, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv).1 hvd8 (mem_filter.mp hv).2
      have hsub : (F.neighborFinset v ∩ D.Uact) ∪ F1 ⊆ U3 := union_subset
        (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ2 u hu, hS2]⟩) hF1_U3
      have hc := card_le_card hsub; rw [card_union_of_disjoint hdis, hF2, hF1_2, hU3_card] at hc; omega
  have hrem_pos : 0 < (U3 \ F1).card := by rw [card_sdiff_of_subset hF1_U3, hU3_card, hF1_2]; decide
  obtain ⟨u0, hu0s⟩ := card_pos.mp hrem_pos
  have hu0 := (mem_sdiff.mp hu0s).1
  have hu0_notF1 := (mem_sdiff.mp hu0s).2
  have hVact_eq : V3 ∪ V4 = D.Vact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
      hV3_card, hV4_card, hVp6])
  have hsub1 : F.neighborFinset u0 ∩ D.Vact ⊆ V3 \ E1 := fun v hv => by
    have hvA := (mem_inter.mp hv).2
    have huv := (F.mem_neighborFinset u0 v).mp (mem_inter.mp hv).1
    rw [← hVact_eq] at hvA
    rcases mem_union.mp hvA with hv3 | hv4
    · refine mem_sdiff.mpr ⟨hv3, fun hvE1 => ?_⟩
      -- Every v in E1 already sees ALL 3 of U4, so N_{Uact}(v) = U4, contradicting u0 in U3!
      have hU4_sub : U4 ⊆ F.neighborFinset v ∩ D.Uact := fun u hu => by
        have hmem : v ∈ F.neighborFinset u ∩ D.Vact := (hall_U4 u hu).symm ▸ hvE1
        exact mem_inter.mpr ⟨(F.mem_neighborFinset v u).mpr ((F.mem_neighborFinset u v).mp (mem_inter.mp hmem).1).symm,
          (mem_filter.mp hu).1⟩
      have hsp := D.dUact_eq hUp6 (mem_filter.mp hv3).1
      rw [D.hdegV0 h0 v (mem_filter.mp (mem_filter.mp hv3).1).1, (mem_filter.mp hv3).2] at hsp
      have heq := eq_of_subset_of_card_le hU4_sub (by omega)
      have hu0_in : u0 ∈ U4 := heq ▸ mem_inter.mpr ⟨(F.mem_neighborFinset v u0).mpr huv.symm, (mem_filter.mp hu0).1⟩
      have := (mem_filter.mp hu0).2; have := (mem_filter.mp hu0_in).2; omega
    · exfalso
      have hmem : u0 ∈ F.neighborFinset v ∩ D.Uact :=
        mem_inter.mpr ⟨(F.mem_neighborFinset v u0).mpr huv.symm, (mem_filter.mp hu0).1⟩
      rw [hall_V4 v hv4] at hmem; exact hu0_notF1 hmem
  have hsp0 := D.dVact_eq hVp6 (mem_filter.mp hu0).1
  rw [(mem_filter.mp hu0).2] at hsp0
  have hc := card_le_card hsub1
  rw [card_sdiff_of_subset hE1_V3, hV3_card, hE1_2] at hc
  omega

lemma eps0_dR4_false (D : R7Data F) (h0 : D.eps = 0) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 4)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 2)
    (hV3_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3).card = 4)
    (hV4_card : (D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4).card = 2) : False := by
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let V3 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4
  change U3.card = 4 at hU3_card
  change U4.card = 2 at hU4_card
  change V3.card = 4 at hV3_card
  change V4.card = 2 at hV4_card
  have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 :=
    fun _ _ _ v hv => D.hdegV0 h0 v (mem_filter.mp (mem_inter.mp hv).2).1
  have hUact_eq : U3 ∪ U4 = D.Uact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
      hU3_card, hU4_card, hUp6])
  have hVact_eq : V3 ∪ V4 = D.Vact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
      hV3_card, hV4_card, hVp6])
  obtain ⟨u1, u2, hneU, hU4_eq⟩ := card_eq_two.mp hU4_card
  obtain ⟨v1, v2, hneV, hV4_eq⟩ := card_eq_two.mp hV4_card
  have hu1 : u1 ∈ U4 := hU4_eq.symm ▸ mem_insert_self u1 {u2}
  have hu2 : u2 ∈ U4 := hU4_eq.symm ▸ mem_insert_of_mem (mem_singleton_self u2)
  have hv1 : v1 ∈ V4 := hV4_eq.symm ▸ mem_insert_self v1 {v2}
  have hv2 : v2 ∈ V4 := hV4_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
  obtain ⟨hE1_2, hT1_3, hK1, hdichU, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu1).1 (mem_filter.mp hu1).2
  obtain ⟨hE2_2, hT2_3, hK2, _, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu2).1 (mem_filter.mp hu2).2
  obtain ⟨hF1_2, hS1_3, hJ1, hdichV, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv1).1
    (D.hdegV0 h0 v1 (mem_filter.mp (mem_filter.mp hv1).1).1) (mem_filter.mp hv1).2
  obtain ⟨hF2_2, hS2_3, hJ2, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv2).1
    (D.hdegV0 h0 v2 (mem_filter.mp (mem_filter.mp hv2).1).1) (mem_filter.mp hv2).2
  let E1 := F.neighborFinset u1 ∩ D.Vact
  let E2 := F.neighborFinset u2 ∩ D.Vact
  let F1 := F.neighborFinset v1 ∩ D.Uact
  let F2 := F.neighborFinset v2 ∩ D.Uact
  change E1.card = 2 at hE1_2
  change E2.card = 2 at hE2_2
  change F1.card = 2 at hF1_2
  change F2.card = 2 at hF2_2
  have hE1_V3 : E1 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, by rw [(hK1 v hv).2, hT1_3]⟩
  have hE2_V3 : E2 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, by rw [(hK2 v hv).2, hT2_3]⟩
  have hF1_U3 : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ1 u hu, hS1_3]⟩
  have hF2_U3 : F2 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ2 u hu, hS2_3]⟩
  rcases hdichU u2 (mem_filter.mp hu2).1 (mem_filter.mp hu2).2 with ⟨hE_eq, hJ_eq⟩ | hdisE
  · change E2 = E1 at hE_eq
    rcases hdichV v2 (mem_filter.mp hv2).1 (D.hdegV0 h0 v2 (mem_filter.mp (mem_filter.mp hv2).1).1)
        (mem_filter.mp hv2).2 with ⟨hF_eq, _⟩ | hdisF
    · change F2 = F1 at hF_eq
      -- Case (p=1, q=1): F1 sees v1,v2 so needs 1 in V3; cannot see E1 (size 2 identical!), so sees v_a in V3 \ E1;
      -- then the other v_b in V3 \ E1 misses U4 (2) and F1 (2), leaving <= 2 < 3!
      obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < F1.card)
      have hu0U3 := hF1_U3 hu0
      have hu0_V4 : F.neighborFinset u0 ∩ V4 = V4 := by
        ext v; simp only [mem_inter, mem_neighborFinset]
        refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
        rw [hV4_eq] at hv; rcases mem_insert.mp hv with rfl | h2
        · exact ((F.mem_neighborFinset v u0).mp (mem_inter.mp hu0).1).symm
        · rw [mem_singleton.mp h2]
          exact ((F.mem_neighborFinset v2 u0).mp (mem_inter.mp (hF_eq.symm ▸ hu0)).1).symm
      have hsp0 := D.dVact_eq hVp6 (mem_filter.mp hu0U3).1
      rw [(mem_filter.mp hu0U3).2] at hsp0
      have hdisV34 : Disjoint V3 V4 := disjoint_left.mpr fun _ h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hdu0_V3 : (F.neighborFinset u0 ∩ V3).card = 1 := by
        have hsp : (F.neighborFinset u0 ∩ D.Vact).card =
            (F.neighborFinset u0 ∩ V3).card + (F.neighborFinset u0 ∩ V4).card := by
          conv_lhs => rw [← hVact_eq, inter_union_distrib_left]
          exact card_union_of_disjoint (hdisV34.mono inter_subset_right inter_subset_right)
        rw [hu0_V4, hV4_card] at hsp; omega
      obtain ⟨va, hva_eq⟩ := card_eq_one.mp hdu0_V3
      have hvaV3 : va ∈ V3 := (mem_inter.mp (hva_eq.symm ▸ mem_singleton_self va)).2
      have hE1_same : ∀ a ∈ E1, ∀ b ∈ E1, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R :=
        fun a ha b hb => (hK1 a ha).2.trans (hK1 b hb).2.symm
      have hev : (F.neighborFinset u0 ∩ E1).card = 0 ∨ (F.neighborFinset u0 ∩ E1).card = 2 :=
        D.even_deg_pair_V (inter_subset_right.trans (filter_subset _ _)) hE1_2 hE1_same
          (mem_filter.mp (mem_filter.mp hu0U3).1).1
      have hva_notE1 : va ∉ E1 := fun hvaE => by
        have hpos : 0 < (F.neighborFinset u0 ∩ E1).card :=
          card_pos.mpr ⟨va, mem_inter.mpr ⟨(mem_inter.mp (hva_eq.symm ▸ mem_singleton_self va)).1, hvaE⟩⟩
        have h2 : (F.neighborFinset u0 ∩ E1).card = 2 := hev.resolve_left (by omega)
        have hle := card_le_card (inter_subset_inter Subset.rfl hE1_V3 : F.neighborFinset u0 ∩ E1 ⊆ F.neighborFinset u0 ∩ V3)
        omega
      have hrem : ((V3 \ E1).erase va).card = 1 := by
        rw [card_erase_of_mem (mem_sdiff.mpr ⟨hvaV3, hva_notE1⟩), card_sdiff_of_subset hE1_V3, hV3_card, hE1_2]
      obtain ⟨vb, hvb_mem⟩ := card_pos.mp (by omega : 0 < ((V3 \ E1).erase va).card)
      have hvb_ne : vb ≠ va := ne_of_mem_erase hvb_mem
      have hvbV3 : vb ∈ V3 := (mem_sdiff.mp (mem_of_mem_erase hvb_mem)).1
      have hvb_notE1 : vb ∉ E1 := (mem_sdiff.mp (mem_of_mem_erase hvb_mem)).2
      have hsub_vb : F.neighborFinset vb ∩ D.Uact ⊆ U3 \ F1 := fun u hu => by
        have huA := (mem_inter.mp hu).2
        have hvbu := (F.mem_neighborFinset vb u).mp (mem_inter.mp hu).1
        rw [← hUact_eq] at huA
        rcases mem_union.mp huA with hu3 | hu4
        · refine mem_sdiff.mpr ⟨hu3, fun huF1 => ?_⟩
          have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp hu3).1).1
            (mem_filter.mp (mem_filter.mp hu0U3).1).1 ((hJ1 u huF1).trans (hJ1 u0 hu0).symm)
          have hmem : vb ∈ F.neighborFinset u0 ∩ D.Vact :=
            hsame ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u vb).mpr hvbu.symm, (mem_filter.mp hvbV3).1⟩
          have hmem3 : vb ∈ F.neighborFinset u0 ∩ V3 := mem_inter.mpr ⟨(mem_inter.mp hmem).1, hvbV3⟩
          rw [hva_eq] at hmem3; exact hvb_ne (mem_singleton.mp hmem3)
        · exfalso; rw [hU4_eq] at hu4
          rcases mem_insert.mp hu4 with rfl | h2
          · exact hvb_notE1 (mem_inter.mpr ⟨(F.mem_neighborFinset u vb).mpr hvbu.symm, (mem_filter.mp hvbV3).1⟩)
          · rw [mem_singleton.mp h2] at hvbu
            have hvbE2 : vb ∈ E2 := mem_inter.mpr ⟨(F.mem_neighborFinset u2 vb).mpr hvbu.symm, (mem_filter.mp hvbV3).1⟩
            exact hvb_notE1 (hE_eq ▸ hvbE2)
      have hsp_vb := D.dUact_eq hUp6 (mem_filter.mp hvbV3).1
      rw [D.hdegV0 h0 vb (mem_filter.mp (mem_filter.mp hvbV3).1).1, (mem_filter.mp hvbV3).2] at hsp_vb
      have hc := card_le_card hsub_vb; rw [card_sdiff_of_subset hF1_U3, hU3_card, hF1_2] at hc; omega
    · -- Case (p=1, q=2): E1 sees u1,u2 so needs 1 in U3 = F1 ⊔ F2, impossible by parity!
      change Disjoint F2 F1 at hdisF
      have hF12_eq : F1 ∪ F2 = U3 := eq_of_subset_of_card_le (union_subset hF1_U3 hF2_U3)
        (by rw [card_union_of_disjoint hdisF.symm, hF1_2, hF2_2, hU3_card])
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < E1.card)
      have hv0V3 := hE1_V3 hv0
      have hv0_U4 : F.neighborFinset v0 ∩ U4 = U4 := by
        ext u; simp only [mem_inter, mem_neighborFinset]
        refine ⟨And.right, fun hu => ⟨?_, hu⟩⟩
        rw [hU4_eq] at hu; rcases mem_insert.mp hu with rfl | h2
        · exact ((F.mem_neighborFinset u v0).mp (mem_inter.mp hv0).1).symm
        · rw [mem_singleton.mp h2]
          exact ((F.mem_neighborFinset u2 v0).mp (mem_inter.mp (hE_eq.symm ▸ hv0)).1).symm
      have hsp0 := D.dUact_eq hUp6 (mem_filter.mp hv0V3).1
      rw [D.hdegV0 h0 v0 (mem_filter.mp (mem_filter.mp hv0V3).1).1, (mem_filter.mp hv0V3).2] at hsp0
      have hdisU34 : Disjoint U3 U4 := disjoint_left.mpr fun _ h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hdv0_U3 : (F.neighborFinset v0 ∩ U3).card = 1 := by
        have hsp : (F.neighborFinset v0 ∩ D.Uact).card =
            (F.neighborFinset v0 ∩ U3).card + (F.neighborFinset v0 ∩ U4).card := by
          conv_lhs => rw [← hUact_eq, inter_union_distrib_left]
          exact card_union_of_disjoint (hdisU34.mono inter_subset_right inter_subset_right)
        rw [hv0_U4, hU4_card] at hsp; omega
      have hspF : (F.neighborFinset v0 ∩ U3).card =
          (F.neighborFinset v0 ∩ F1).card + (F.neighborFinset v0 ∩ F2).card := by
        conv_lhs => rw [← hF12_eq, inter_union_distrib_left]
        exact card_union_of_disjoint (hdisF.symm.mono inter_subset_right inter_subset_right)
      have he1 : (F.neighborFinset v0 ∩ F1).card = 0 ∨ (F.neighborFinset v0 ∩ F1).card = 2 :=
        D.even_deg_pair_U (inter_subset_right.trans (filter_subset _ _)) hF1_2
          (fun a ha b hb => (hJ1 a ha).trans (hJ1 b hb).symm) (mem_filter.mp (mem_filter.mp hv0V3).1).1
      have he2 : (F.neighborFinset v0 ∩ F2).card = 0 ∨ (F.neighborFinset v0 ∩ F2).card = 2 :=
        D.even_deg_pair_U (inter_subset_right.trans (filter_subset _ _)) hF2_2
          (fun a ha b hb => (hJ2 a ha).trans (hJ2 b hb).symm) (mem_filter.mp (mem_filter.mp hv0V3).1).1
      omega
  · change Disjoint E2 E1 at hdisE
    rcases hdichV v2 (mem_filter.mp hv2).1 (D.hdegV0 h0 v2 (mem_filter.mp (mem_filter.mp hv2).1).1)
        (mem_filter.mp hv2).2 with ⟨hF_eq, _⟩ | hdisF
    · -- Case (p=2, q=1): F1 sees v1,v2 so needs 1 in V3 = E1 ⊔ E2, impossible by parity!
      change F2 = F1 at hF_eq
      have hE12_eq : E1 ∪ E2 = V3 := eq_of_subset_of_card_le (union_subset hE1_V3 hE2_V3)
        (by rw [card_union_of_disjoint hdisE.symm, hE1_2, hE2_2, hV3_card])
      obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < F1.card)
      have hu0U3 := hF1_U3 hu0
      have hu0_V4 : F.neighborFinset u0 ∩ V4 = V4 := by
        ext v; simp only [mem_inter, mem_neighborFinset]
        refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
        rw [hV4_eq] at hv; rcases mem_insert.mp hv with rfl | h2
        · exact ((F.mem_neighborFinset v u0).mp (mem_inter.mp hu0).1).symm
        · rw [mem_singleton.mp h2]
          exact ((F.mem_neighborFinset v2 u0).mp (mem_inter.mp (hF_eq.symm ▸ hu0)).1).symm
      have hsp0 := D.dVact_eq hVp6 (mem_filter.mp hu0U3).1
      rw [(mem_filter.mp hu0U3).2] at hsp0
      have hdisV34 : Disjoint V3 V4 := disjoint_left.mpr fun _ h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hdu0_V3 : (F.neighborFinset u0 ∩ V3).card = 1 := by
        have hsp : (F.neighborFinset u0 ∩ D.Vact).card =
            (F.neighborFinset u0 ∩ V3).card + (F.neighborFinset u0 ∩ V4).card := by
          conv_lhs => rw [← hVact_eq, inter_union_distrib_left]
          exact card_union_of_disjoint (hdisV34.mono inter_subset_right inter_subset_right)
        rw [hu0_V4, hV4_card] at hsp; omega
      have hspE : (F.neighborFinset u0 ∩ V3).card =
          (F.neighborFinset u0 ∩ E1).card + (F.neighborFinset u0 ∩ E2).card := by
        conv_lhs => rw [← hE12_eq, inter_union_distrib_left]
        exact card_union_of_disjoint (hdisE.symm.mono inter_subset_right inter_subset_right)
      have he1 : (F.neighborFinset u0 ∩ E1).card = 0 ∨ (F.neighborFinset u0 ∩ E1).card = 2 :=
        D.even_deg_pair_V (inter_subset_right.trans (filter_subset _ _)) hE1_2
          (fun a ha b hb => (hK1 a ha).2.trans (hK1 b hb).2.symm) (mem_filter.mp (mem_filter.mp hu0U3).1).1
      have he2 : (F.neighborFinset u0 ∩ E2).card = 0 ∨ (F.neighborFinset u0 ∩ E2).card = 2 :=
        D.even_deg_pair_V (inter_subset_right.trans (filter_subset _ _)) hE2_2
          (fun a ha b hb => (hK2 a ha).2.trans (hK2 b hb).2.symm) (mem_filter.mp (mem_filter.mp hu0U3).1).1
      omega
    · -- Case (p=2, q=2): V3 = E1 ⊔ E2 (T1, T2), U3 = F1 ⊔ F2 (S1, S2); matching forces T1 ∩ T2 = ∅,
      -- S_b = T1, S_a = T2, and deg(y) = 2 + 2 + 0 = 4 < 6!
      change Disjoint F2 F1 at hdisF
      have hE12_eq : E1 ∪ E2 = V3 := eq_of_subset_of_card_le (union_subset hE1_V3 hE2_V3)
        (by rw [card_union_of_disjoint hdisE.symm, hE1_2, hE2_2, hV3_card])
      have hF12_eq : F1 ∪ F2 = U3 := eq_of_subset_of_card_le (union_subset hF1_U3 hF2_U3)
        (by rw [card_union_of_disjoint hdisF.symm, hF1_2, hF2_2, hU3_card])
      have hmatch : ∀ (FA FB : Finset (Fin 23)) (vA vB : Fin 23),
          FA = F.neighborFinset vA ∩ D.Uact → FB = F.neighborFinset vB ∩ D.Uact →
          vA ∈ V4 → vB ∈ V4 → vA ≠ vB → FA ∪ FB = U3 → Disjoint FA FB → FA.card = 2 → FB.card = 2 →
          (∀ v ∈ E1, FA ⊆ F.neighborFinset v) → (∀ v ∈ E2, FB ⊆ F.neighborFinset v) → False := by
        intro FA FB vA vB hFA hFB hvA hvB hvAB hFAB hdisFAB hFA2 hFB2 hE1FA hE2FB
        let T1 := D.R \ (F.neighborFinset u1 ∩ D.R)
        let T2 := D.R \ (F.neighborFinset u2 ∩ D.R)
        change T1.card = 3 at hT1_3
        change T2.card = 3 at hT2_3
        obtain ⟨ve1, hve1⟩ := card_pos.mp (by omega : 0 < E1.card)
        obtain ⟨ve2, hve2⟩ := card_pos.mp (by omega : 0 < E2.card)
        have hdisT : Disjoint T1 T2 := disjoint_left.mpr fun x hx1 hx2 => by
          have hxR := (mem_sdiff.mp hx1).1
          have h0U : (F.neighborFinset x ∩ D.U).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have xu := (F.mem_neighborFinset x u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩⟩⟩
            rw [← hUact_eq] at huA'
            rcases mem_union.mp huA' with hu3 | hu4
            · rw [← hFAB] at hu3
              rcases mem_union.mp hu3 with hfa | hfb
              · exact disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (hFAB ▸ mem_union_left FB hfa)).1).1
                  (mem_filter.mp (mem_inter.mp hve1).2).1).mp ((F.mem_neighborFinset ve1 u).mp (hE1FA ve1 hve1 hfa)).symm)
                  (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) ((hK1 ve1 hve1).2.symm ▸ hx1)
              · exact disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (hFAB ▸ mem_union_right FA hfb)).1).1
                  (mem_filter.mp (mem_inter.mp hve2).2).1).mp ((F.mem_neighborFinset ve2 u).mp (hE2FB ve2 hve2 hfb)).symm)
                  (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) ((hK2 ve2 hve2).2.symm ▸ hx2)
            · rw [hU4_eq] at hu4
              rcases mem_insert.mp hu4 with rfl | h2
              · exact (mem_sdiff.mp hx1).2 (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩)
              · rw [mem_singleton.mp h2] at xu
                exact (mem_sdiff.mp hx2).2 (mem_inter.mpr ⟨(F.mem_neighborFinset u2 x).mpr xu.symm, hxR⟩))
          have := D.dU_ge2 hxR; omega
        have hi1 : ∀ x ∈ D.R \ T1, ∀ y ∈ D.R \ T1, ¬ F.Adj x y := fun x hx y hy => by
          dsimp only [T1] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
          exact independent_neighbors F D.tf u1 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        have hi2 : ∀ x ∈ D.R \ T2, ∀ y ∈ D.R \ T2, ¬ F.Adj x y := fun x hx y hy => by
          dsimp only [T2] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
          exact independent_neighbors F D.tf u2 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hT1_3 hT2_3 hdisT hi1 hi2
        -- Check e(U, T1) >= 8 forces FB's J = T1, and e(U, T2) >= 8 forces FA's J = T2!
        have hT1_ind : ∀ x ∈ T1, ∀ y ∈ T1, ¬ F.Adj x y := fun x hx y hy => by
          have hx' : x ∈ F.neighborFinset ve1 ∩ D.R := by rw [(hK1 ve1 hve1).2]; exact hx
          have hy' : y ∈ F.neighborFinset ve1 ∩ D.R := by rw [(hK1 ve1 hve1).2]; exact hy
          exact independent_neighbors F D.tf ve1 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hT2_ind : ∀ x ∈ T2, ∀ y ∈ T2, ¬ F.Adj x y := fun x hx y hy => by
          have hx' : x ∈ F.neighborFinset ve2 ∩ D.R := by rw [(hK2 ve2 hve2).2]; exact hx
          have hy' : y ∈ F.neighborFinset ve2 ∩ D.R := by rw [(hK2 ve2 hve2).2]; exact hy
          exact independent_neighbors F D.tf ve2 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hJB_eq : ∀ u ∈ FB, F.neighborFinset u ∩ D.R = T1 := by
          obtain ⟨_, hSB3, hJB, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvB).1
            (D.hdegV0 h0 vB (mem_filter.mp (mem_filter.mp hvB).1).1) (mem_filter.mp hvB).2
          obtain ⟨ub, hub⟩ := card_pos.mp (by omega : 0 < FB.card)
          have hsub : T1 ⊆ F.neighborFinset ub ∩ D.R := by
            by_contra hnot
            have hlt3 : (F.neighborFinset ub ∩ T1).card ≤ 2 := by
              by_contra! hge3
              have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset ub ∩ T1 ⊆ T1) (by omega)
              exact hnot fun x hx => mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hx)).1, sdiff_subset hx⟩
            have hp := D.pinned_U T1 sdiff_subset hT1_ind; rw [hT1_3] at hp
            have hU_T1 : (∑ x ∈ T1, (F.neighborFinset x ∩ D.U).card) =
                ∑ u ∈ D.Uact, (F.neighborFinset u ∩ T1).card := by
              rw [sum_flip F T1 D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
              have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ T1).card) = 0 :=
                sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
                  (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
                    card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
              omega
            rw [hU_T1, ← hUact_eq, sum_union (disjoint_left.mpr fun _ h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
              ← hFAB, sum_union hdisFAB, hU4_eq, sum_pair hneU] at hp
            have h0u1 : (F.neighborFinset u1 ∩ T1).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
            have h0FA : (∑ u ∈ FA, (F.neighborFinset u ∩ T1).card) = 0 := sum_eq_zero fun u hu =>
              card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
                disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (hFAB ▸ mem_union_left FB hu)).1).1
                  (mem_filter.mp (mem_inter.mp hve1).2).1).mp ((F.mem_neighborFinset ve1 u).mp (hE1FA ve1 hve1 hu)).symm)
                  (mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩) ((hK1 ve1 hve1).2.symm ▸ (mem_inter.mp hx).2))
            have hFB4 : (∑ u ∈ FB, (F.neighborFinset u ∩ T1).card) ≤ 4 := by
              calc _ ≤ ∑ _u ∈ FB, 2 := sum_le_sum fun u hu => by
                     have hsame : F.neighborFinset u ∩ T1 = F.neighborFinset ub ∩ T1 := by
                       ext x; simp only [mem_inter]
                       have heq := (hJB u (hFB ▸ hu)).trans (hJB ub (hFB ▸ hub)).symm
                       exact ⟨fun ⟨hux, hx1⟩ => ⟨(mem_inter.mp (heq ▸ mem_inter.mpr ⟨hux, sdiff_subset hx1⟩)).1, hx1⟩,
                         fun ⟨hux, hx1⟩ => ⟨(mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hux, sdiff_subset hx1⟩)).1, hx1⟩⟩
                     rw [hsame]; exact hlt3
                   _ = 4 := by rw [sum_const, smul_eq_mul, hFB2]
            have hu2_3 : (F.neighborFinset u2 ∩ T1).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hT1_3
            omega
          intro u hu
          have heq := (hJB u (hFB ▸ hu)).trans (hJB ub (hFB ▸ hub)).symm
          rw [heq]; exact (eq_of_subset_of_card_le hsub (by rw [hJB ub (hFB ▸ hub), hSB3, hT1_3])).symm
        have hJA_eq : ∀ u ∈ FA, F.neighborFinset u ∩ D.R = T2 := by
          obtain ⟨_, hSA3, hJA, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvA).1
            (D.hdegV0 h0 vA (mem_filter.mp (mem_filter.mp hvA).1).1) (mem_filter.mp hvA).2
          obtain ⟨ua, hua⟩ := card_pos.mp (by omega : 0 < FA.card)
          have hsub : T2 ⊆ F.neighborFinset ua ∩ D.R := by
            by_contra hnot
            have hlt3 : (F.neighborFinset ua ∩ T2).card ≤ 2 := by
              by_contra! hge3
              have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset ua ∩ T2 ⊆ T2) (by omega)
              exact hnot fun x hx => mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hx)).1, sdiff_subset hx⟩
            have hp := D.pinned_U T2 sdiff_subset hT2_ind; rw [hT2_3] at hp
            have hU_T2 : (∑ x ∈ T2, (F.neighborFinset x ∩ D.U).card) =
                ∑ u ∈ D.Uact, (F.neighborFinset u ∩ T2).card := by
              rw [sum_flip F T2 D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
              have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ T2).card) = 0 :=
                sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
                  (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
                    card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
              omega
            rw [hU_T2, ← hUact_eq, sum_union (disjoint_left.mpr fun _ h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega),
              ← hFAB, sum_union hdisFAB, hU4_eq, sum_pair hneU] at hp
            have h0u2 : (F.neighborFinset u2 ∩ T2).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
            have h0FB : (∑ u ∈ FB, (F.neighborFinset u ∩ T2).card) = 0 := sum_eq_zero fun u hu =>
              card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
                disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (hFAB ▸ mem_union_right FA hu)).1).1
                  (mem_filter.mp (mem_inter.mp hve2).2).1).mp ((F.mem_neighborFinset ve2 u).mp (hE2FB ve2 hve2 hu)).symm)
                  (mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩) ((hK2 ve2 hve2).2.symm ▸ (mem_inter.mp hx).2))
            have hFA4 : (∑ u ∈ FA, (F.neighborFinset u ∩ T2).card) ≤ 4 := by
              calc _ ≤ ∑ _u ∈ FA, 2 := sum_le_sum fun u hu => by
                     have hsame : F.neighborFinset u ∩ T2 = F.neighborFinset ua ∩ T2 := by
                       ext x; simp only [mem_inter]
                       have heq := (hJA u (hFA ▸ hu)).trans (hJA ua (hFA ▸ hua)).symm
                       exact ⟨fun ⟨hux, hx2⟩ => ⟨(mem_inter.mp (heq ▸ mem_inter.mpr ⟨hux, sdiff_subset hx2⟩)).1, hx2⟩,
                         fun ⟨hux, hx2⟩ => ⟨(mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hux, sdiff_subset hx2⟩)).1, hx2⟩⟩
                     rw [hsame]; exact hlt3
                   _ = 4 := by rw [sum_const, smul_eq_mul, hFA2]
            have hu1_3 : (F.neighborFinset u1 ∩ T2).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hT2_3
            omega
          intro u hu
          have heq := (hJA u (hFA ▸ hu)).trans (hJA ua (hFA ▸ hua)).symm
          rw [heq]; exact (eq_of_subset_of_card_le hsub (by rw [hJA ua (hFA ▸ hua), hSA3, hT2_3])).symm
        -- Now deg(y) <= 2 (U4) + 2 (V4) + 0 (R) = 4 < 6!
        have hy_not12 : y ∉ T1 ∧ y ∉ T2 := by
          have hm : y ∈ D.R \ (T1 ∪ T2) := hy_eq.symm ▸ mem_singleton_self y
          exact ⟨fun h => (mem_sdiff.mp hm).2 (mem_union_left T2 h),
            fun h => (mem_sdiff.mp hm).2 (mem_union_right T1 h)⟩
        have hyU : (F.neighborFinset y ∩ D.U).card ≤ 2 := by
          have hsub : F.neighborFinset y ∩ D.U ⊆ U4 := fun u hu => by
            have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
            rw [← hUact_eq] at huA'
            refine (mem_union.mp huA').resolve_left fun hu3 => ?_
            rw [← hFAB] at hu3
            rcases mem_union.mp hu3 with hfa | hfb
            · exact hy_not12.2 ((hJA_eq u hfa) ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
            · exact hy_not12.1 ((hJB_eq u hfb) ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
          exact (card_le_card hsub).trans_eq hU4_card
        have hyV : (F.neighborFinset y ∩ D.Vp).card ≤ 2 := by
          have hsub : F.neighborFinset y ∩ D.Vp ⊆ V4 := fun v hv => by
            have yv := (F.mem_neighborFinset y v).mp (mem_inter.mp hv).1
            have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩⟩⟩
            rw [← hVact_eq] at hvA'
            refine (mem_union.mp hvA').resolve_left fun hv3 => ?_
            rw [← hE12_eq] at hv3
            rcases mem_union.mp hv3 with he1 | he2
            · exact hy_not12.1 (by dsimp only [T1]; rw [← (hK1 v he1).2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩)
            · exact hy_not12.2 (by dsimp only [T2]; rw [← (hK2 v he2).2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩)
          exact (card_le_card hsub).trans_eq hV4_card
        have hsp_y := D.deg_split y
        have hd6_y := (D.hdegR y hyR).1 h0
        omega
      -- Show E1 sees either F1 or F2, and E2 sees the other!
      have hE_side : ∀ (u0 : Fin 23) (E0 : Finset (Fin 23)),
          u0 ∈ U4 → E0 = F.neighborFinset u0 ∩ D.Vact → E0.card = 2 →
          (∀ v ∈ E0, F.neighborFinset v ∩ U4 = {u0}) →
          (∀ v ∈ E0, F1 ⊆ F.neighborFinset v) ∨ (∀ v ∈ E0, F2 ⊆ F.neighborFinset v) := by
        intro u0 E0 hu0 hE0 hE0_2 hEU4
        obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < E0.card)
        have hv0A := (mem_inter.mp (hE0 ▸ hv0)).2
        have hK0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v0 (hE0 ▸ hv0)
        have hsp := D.dUact_eq hUp6 hv0A
        rw [hK0.1, hK0.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu0).2] at hsp
        have hdisU34 : Disjoint U3 U4 := disjoint_left.mpr fun _ h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hdU3 : (F.neighborFinset v0 ∩ U3).card = 2 := by
          have h1 : (F.neighborFinset v0 ∩ D.Uact).card =
              (F.neighborFinset v0 ∩ U3).card + (F.neighborFinset v0 ∩ U4).card := by
            conv_lhs => rw [← hUact_eq, inter_union_distrib_left]
            exact card_union_of_disjoint (hdisU34.mono inter_subset_right inter_subset_right)
          rw [hEU4 v0 hv0, card_singleton] at h1; omega
        have hspF : (F.neighborFinset v0 ∩ U3).card =
            (F.neighborFinset v0 ∩ F1).card + (F.neighborFinset v0 ∩ F2).card := by
          conv_lhs => rw [← hF12_eq, inter_union_distrib_left]
          exact card_union_of_disjoint (hdisF.symm.mono inter_subset_right inter_subset_right)
        have he1 : (F.neighborFinset v0 ∩ F1).card = 0 ∨ (F.neighborFinset v0 ∩ F1).card = 2 :=
          D.even_deg_pair_U (inter_subset_right.trans (filter_subset _ _)) hF1_2
            (fun a ha b hb => (hJ1 a ha).trans (hJ1 b hb).symm) (mem_filter.mp hv0A).1
        have he2 : (F.neighborFinset v0 ∩ F2).card = 0 ∨ (F.neighborFinset v0 ∩ F2).card = 2 :=
          D.even_deg_pair_U (inter_subset_right.trans (filter_subset _ _)) hF2_2
            (fun a ha b hb => (hJ2 a ha).trans (hJ2 b hb).symm) (mem_filter.mp hv0A).1
        rcases he1 with h0' | h2'
        · right; intro v hv u huF2
          have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v (hE0 ▸ hv)
          have hsame := D.same_K_same_NU (mem_filter.mp (mem_inter.mp (hE0 ▸ hv)).2).1 (mem_filter.mp hv0A).1
            (hKv.2.trans hK0.2.symm)
          have hsub : F2 ⊆ F.neighborFinset v0 ∩ F2 := by
            rw [eq_of_subset_of_card_le inter_subset_right (by omega : F2.card ≤ (F.neighborFinset v0 ∩ F2).card)]
          have hmem : u ∈ F.neighborFinset v0 ∩ D.Uact := mem_inter.mpr ⟨(mem_inter.mp (hsub huF2)).1, (mem_inter.mp huF2).2⟩
          rw [← hsame] at hmem; exact (mem_inter.mp hmem).1
        · left; intro v hv u huF1
          have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v (hE0 ▸ hv)
          have hsame := D.same_K_same_NU (mem_filter.mp (mem_inter.mp (hE0 ▸ hv)).2).1 (mem_filter.mp hv0A).1
            (hKv.2.trans hK0.2.symm)
          have hsub : F1 ⊆ F.neighborFinset v0 ∩ F1 := by
            rw [eq_of_subset_of_card_le inter_subset_right (by omega : F1.card ≤ (F.neighborFinset v0 ∩ F1).card)]
          have hmem : u ∈ F.neighborFinset v0 ∩ D.Uact := mem_inter.mpr ⟨(mem_inter.mp (hsub huF1)).1, (mem_inter.mp huF1).2⟩
          rw [← hsame] at hmem; exact (mem_inter.mp hmem).1
      have hE1_U4 : ∀ v ∈ E1, F.neighborFinset v ∩ U4 = {u1} := fun v hv => by
        ext u; simp only [mem_inter, mem_singleton, mem_neighborFinset]
        refine ⟨fun ⟨vu, hu4⟩ => ?_, fun h => h ▸ ⟨((F.mem_neighborFinset u1 v).mp (mem_inter.mp hv).1).symm, hu1⟩⟩
        rw [hU4_eq] at hu4; rcases mem_insert.mp hu4 with h1 | h2
        · exact h1
        · rw [mem_singleton.mp h2] at vu
          exact (disjoint_left.mp hdisE (mem_inter.mpr ⟨(F.mem_neighborFinset u2 v).mpr vu.symm, (mem_inter.mp hv).2⟩) hv).elim
      have hE2_U4 : ∀ v ∈ E2, F.neighborFinset v ∩ U4 = {u2} := fun v hv => by
        ext u; simp only [mem_inter, mem_singleton, mem_neighborFinset]
        refine ⟨fun ⟨vu, hu4⟩ => ?_, fun h => h ▸ ⟨((F.mem_neighborFinset u2 v).mp (mem_inter.mp hv).1).symm, hu2⟩⟩
        rw [hU4_eq] at hu4; rcases mem_insert.mp hu4 with h1 | h2
        · rw [h1] at vu
          exact (disjoint_left.mp hdisE hv (mem_inter.mpr ⟨(F.mem_neighborFinset u1 v).mpr vu.symm, (mem_inter.mp hv).2⟩)).elim
        · exact mem_singleton.mp h2
      -- Note: F1 cannot see BOTH E1 and E2 (since u in F1 has d_{V3}(u) = 3 - 1 = 2, NOT 4!)
      have hno_both : ∀ (FP : Finset (Fin 23)), FP ⊆ U3 → FP.card = 2 →
          (∀ v ∈ E1, FP ⊆ F.neighborFinset v) → (∀ v ∈ E2, FP ⊆ F.neighborFinset v) → False := by
        intro FP hFP hFP2 h1 h2
        obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < FP.card)
        have hsub : V3 ⊆ F.neighborFinset u0 ∩ D.Vact := fun v hv => by
          rw [← hE12_eq] at hv
          rcases mem_union.mp hv with hv1' | hv2'
          · exact mem_inter.mpr ⟨(F.mem_neighborFinset u0 v).mpr ((F.mem_neighborFinset v u0).mp (h1 v hv1' hu0)).symm, (mem_inter.mp hv1').2⟩
          · exact mem_inter.mpr ⟨(F.mem_neighborFinset u0 v).mpr ((F.mem_neighborFinset v u0).mp (h2 v hv2' hu0)).symm, (mem_inter.mp hv2').2⟩
        have hsp := D.dVact_eq hVp6 (mem_filter.mp (hFP hu0)).1
        rw [(mem_filter.mp (hFP hu0)).2] at hsp
        have hc := card_le_card hsub; omega
      rcases hE_side u1 E1 hu1 rfl hE1_2 hE1_U4 with h1F1 | h1F2 <;>
        rcases hE_side u2 E2 hu2 rfl hE2_2 hE2_U4 with h2F1 | h2F2
      · exact hno_both F1 hF1_U3 hF1_2 h1F1 h2F1
      · exact hmatch F1 F2 v1 v2 rfl rfl hv1 hv2 hneV hF12_eq hdisF.symm hF1_2 hF2_2 h1F1 h2F2
      · exact hmatch F2 F1 v2 v1 rfl rfl hv2 hv1 hneV.symm (union_comm F2 F1 ▸ hF12_eq) hdisF hF2_2 hF1_2 h1F2 h2F1
      · exact hno_both F2 hF2_U3 hF2_2 h1F2 h2F2

lemma r7_66_eps0_false (D : R7Data F) (h0 : D.eps = 0) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    {dR : ℕ} (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 24)
    (hd2 : 2 ≤ dR) (hd4 : dR ≤ 4) : False := by
  -- Every u in Uact has |J u| in {3, 4, 6}, and every v in Vact has |K v| in {3, 4, 6}!
  have hU_vals : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 3 ∨
      (F.neighborFinset u ∩ D.R).card = 4 ∨ (F.neighborFinset u ∩ D.R).card = 6 := fun u hu => by
    have hge3 := (D.hU3 (mem_filter.mp hu).1).resolve_left (by have := (mem_filter.mp hu).2; omega)
    have hle6 : (F.neighborFinset u ∩ D.R).card ≤ 6 := by have := D.dVact_eq hVp6 hu; omega
    have hne5 : (F.neighborFinset u ∩ D.R).card ≠ 5 := fun h5 => by
      have hsp := D.dVact_eq hVp6 hu
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset u ∩ D.Vact).card)
      have hvA := (mem_inter.mp hv).2
      have hv3 := (D.hV3 (mem_filter.mp hvA).1 (D.hdegV0 h0 v (mem_filter.mp hvA).1)).resolve_left
        (by have := (mem_filter.mp hvA).2; omega)
      have hle7 := D.disj_sum_le7 (mem_filter.mp hu).1 (mem_filter.mp hvA).1
        ((F.mem_neighborFinset u v).mp (mem_inter.mp hv).1)
      omega
    omega
  have hV_vals : ∀ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card = 3 ∨
      (F.neighborFinset v ∩ D.R).card = 4 ∨ (F.neighborFinset v ∩ D.R).card = 6 := fun v hv => by
    have hvd8 := D.hdegV0 h0 v (mem_filter.mp hv).1
    have hge3 := (D.hV3 (mem_filter.mp hv).1 hvd8).resolve_left (by have := (mem_filter.mp hv).2; omega)
    have hle6 : (F.neighborFinset v ∩ D.R).card ≤ 6 := by have := D.dUact_eq hUp6 hv; omega
    have hne5 : (F.neighborFinset v ∩ D.R).card ≠ 5 := fun h5 => by
      have hsp := D.dUact_eq hUp6 hv
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset v ∩ D.Uact).card)
      have huA := (mem_inter.mp hu).2
      have hu3 := (D.hU3 (mem_filter.mp huA).1).resolve_left (by have := (mem_filter.mp huA).2; omega)
      have hle7 := D.disj_sum_le7 (mem_filter.mp huA).1 (mem_filter.mp hv).1
        ((F.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm
      omega
    omega
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let U6 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 6
  let V3 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 4
  let V6 := D.Vact.filter fun v => (F.neighborFinset v ∩ D.R).card = 6
  have hU_sum : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) + dR = 24 := by
    have hsp := sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _) (f := fun u => (F.neighborFinset u ∩ D.R).card)
    rw [← sum_flip F D.R D.U] at hsp
    have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ D.R).card) = 0 := sum_eq_zero fun u hu => by
      by_contra hne; exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, Nat.pos_of_ne_zero hne⟩)
    omega
  have hV_sum : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) + dR = 24 := by
    have hsp := sum_sdiff (show D.Vact ⊆ D.Vp from filter_subset _ _) (f := fun v => (F.neighborFinset v ∩ D.R).card)
    rw [← sum_flip F D.R D.Vp] at hsp
    have h0' : (∑ v ∈ D.Vp \ D.Vact, (F.neighborFinset v ∩ D.R).card) = 0 := sum_eq_zero fun v hv => by
      by_contra hne; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
    omega
  have hU_cnt : U3.card + U4.card + U6.card = 6 ∧ 3 * U3.card + 4 * U4.card + 6 * U6.card + dR = 24 := by
    have hpart : U3 ∪ U4 ∪ U6 = D.Uact := by
      ext u; simp only [U3, U4, U6, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun h' => h'.elim And.left And.left) And.left,
        fun hu => by rcases hU_vals u hu with h | h | h; exact Or.inl (Or.inl ⟨hu, h⟩); exact Or.inl (Or.inr ⟨hu, h⟩); exact Or.inr ⟨hu, h⟩⟩
    have d34 : Disjoint U3 U4 := disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have d36 : Disjoint U3 U6 := disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have d46 : Disjoint U4 U6 := disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc : U3.card + U4.card + U6.card = 6 := by
      rw [← hUp6, ← hpart, card_union_of_disjoint (disjoint_union_left.mpr ⟨d36, d46⟩), card_union_of_disjoint d34]
    have hs : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) = 3 * U3.card + 4 * U4.card + 6 * U6.card := by
      rw [← hpart, sum_union (disjoint_union_left.mpr ⟨d36, d46⟩), sum_union d34]
      have s3 : (∑ u ∈ U3, (F.neighborFinset u ∩ D.R).card) = 3 * U3.card := by
        calc _ = ∑ _u ∈ U3, 3 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
             _ = 3 * U3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s4 : (∑ u ∈ U4, (F.neighborFinset u ∩ D.R).card) = 4 * U4.card := by
        calc _ = ∑ _u ∈ U4, 4 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
             _ = 4 * U4.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s6 : (∑ u ∈ U6, (F.neighborFinset u ∩ D.R).card) = 6 * U6.card := by
        calc _ = ∑ _u ∈ U6, 6 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
             _ = 6 * U6.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    exact ⟨hc, by omega⟩
  have hV_cnt : V3.card + V4.card + V6.card = 6 ∧ 3 * V3.card + 4 * V4.card + 6 * V6.card + dR = 24 := by
    have hpart : V3 ∪ V4 ∪ V6 = D.Vact := by
      ext v; simp only [V3, V4, V6, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun h' => h'.elim And.left And.left) And.left,
        fun hv => by rcases hV_vals v hv with h | h | h; exact Or.inl (Or.inl ⟨hv, h⟩); exact Or.inl (Or.inr ⟨hv, h⟩); exact Or.inr ⟨hv, h⟩⟩
    have d34 : Disjoint V3 V4 := disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have d36 : Disjoint V3 V6 := disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have d46 : Disjoint V4 V6 := disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc : V3.card + V4.card + V6.card = 6 := by
      rw [← hVp6, ← hpart, card_union_of_disjoint (disjoint_union_left.mpr ⟨d36, d46⟩), card_union_of_disjoint d34]
    have hs : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) = 3 * V3.card + 4 * V4.card + 6 * V6.card := by
      rw [← hpart, sum_union (disjoint_union_left.mpr ⟨d36, d46⟩), sum_union d34]
      have s3 : (∑ v ∈ V3, (F.neighborFinset v ∩ D.R).card) = 3 * V3.card := by
        calc _ = ∑ _v ∈ V3, 3 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
             _ = 3 * V3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s4 : (∑ v ∈ V4, (F.neighborFinset v ∩ D.R).card) = 4 * V4.card := by
        calc _ = ∑ _v ∈ V4, 4 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
             _ = 4 * V4.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s6 : (∑ v ∈ V6, (F.neighborFinset v ∩ D.R).card) = 6 * V6.card := by
        calc _ = ∑ _v ∈ V6, 6 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
             _ = 6 * V6.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    exact ⟨hc, by omega⟩
  rcases show dR = 2 ∨ dR = 3 ∨ dR = 4 by omega with hd | hd | hd
  · -- dR = 2: (U4, U6) in {(4,0), (1,1)} and (V4, V6) in {(4,0), (1,1)}
    rw [hd] at hdR heV heU hU_cnt hV_cnt
    by_cases hU6_0 : U6.card = 0
    · by_cases hV6_0 : V6.card = 0
      · -- (4,0), (4,0): U4.card = 4 => V3.card >= 4, contradicting V3.card = 2!
        have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
            ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 :=
          fun _ _ _ v hv => D.hdegV0 h0 v (mem_filter.mp (mem_inter.mp hv).2).1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV3_4, _⟩ :=
          D.u4_ge4_split hUp6 hVp6 hnoz U4 rfl (by omega)
        have hV3_le : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card ≤ V3.card :=
          card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
        omega
      · dsimp only [U3, U4, U6, V3, V4, V6] at hU_cnt hV_cnt hU6_0 hV6_0
        exact D.eps0_dR2_411_false h0 hUp6 hVp6 hdR (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hV6_0 : V6.card = 0
      · -- Swap U <-> V and call eps0_dR2_411_false!
        have hRsw := D.swap_R h0
        have hUsw := D.swap_Uact h0
        have hVsw := D.swap_Vact h0
        dsimp only [U3, U4, U6, V3, V4, V6] at hU_cnt hV_cnt hU6_0 hV6_0
        exact (D.swap h0).eps0_dR2_411_false rfl (by rw [hUsw]; exact hVp6) (by rw [hVsw]; exact hUp6)
          (by rw [hRsw]; exact hdR)
          (by rw [hUsw, hRsw]; omega) (by rw [hUsw, hRsw]; omega)
          (by rw [hVsw, hRsw]; omega) (by rw [hVsw, hRsw]; omega) (by rw [hVsw, hRsw]; omega)
      · -- Both U6 and V6 nonempty at dR = 2: star center a has d_R(a) = 2, d_U(a) = 2 or d_V(a) = 2 -> gain_V/U kills!
        obtain ⟨u6, hu6⟩ := card_pos.mp (by omega : 0 < U6.card)
        obtain ⟨v6, hv6⟩ := card_pos.mp (by omega : 0 < V6.card)
        obtain ⟨a, haR, ha_eq, ha_dR2⟩ := D.six_set_star (dR := 2) hdR inter_subset_right (mem_filter.mp hu6).2
          (fun x hx y hy => independent_neighbors F D.tf u6 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
        obtain ⟨b, hbR, hb_eq, hb_dR2⟩ := D.six_set_star (dR := 2) hdR inter_subset_right (mem_filter.mp hv6).2
          (fun x hx y hy => independent_neighbors F D.tf v6 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
        -- Since dR = 2 and both a and b have d_R = 2, wait: a = b (or even simpler: use a for u6 and b for v6!
        -- Wait: a might != b ONLY if R = K_{1,2} has NO two vertices of deg 2! Indeed: if a != b and both have d_R = 2,
        -- since d_R(a) + d_R(b) = 4 = 2*dR, ALL edges hit a or b; wait if a ~ b, then d_R(a)=2, d_R(b)=2 => >= 3 edges, impossible!
        -- If a !~ b, then d_R(a)=2, d_R(b)=2 => 4 edges >= 4 > 2, impossible! So a = b!!
        have hab : a = b := by
          by_contra hne
          have hsub : ({a, b} : Finset (Fin 23)) ⊆ D.R := insert_subset haR (singleton_subset_iff.mpr hbR)
          have hsp := sum_sdiff hsub (f := fun x => (F.neighborFinset x ∩ D.R).card)
          rw [sum_pair hne, ha_dR2, hb_dR2, hdR] at hsp
          have h0rest : (∑ x ∈ D.R \ {a, b}, (F.neighborFinset x ∩ D.R).card) = 0 := by omega
          have hno_out : ∀ x ∈ D.R \ {a, b}, ∀ y ∈ D.R, ¬ F.Adj x y := fun x hx y hy xy => by
            have hp : 0 < (F.neighborFinset x ∩ D.R).card :=
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr xy, hy⟩⟩
            have hle := single_le_sum (f := fun z => (F.neighborFinset z ∩ D.R).card) (fun _ _ => Nat.zero_le _) hx
            omega
          have ha_sub : F.neighborFinset a ∩ D.R ⊆ {b} := fun y hy => by
            by_contra hnot
            have hy_ne_a : y ≠ a := ((F.mem_neighborFinset a y).mp (mem_inter.mp hy).1).ne.symm
            exact hno_out y (mem_sdiff.mpr ⟨(mem_inter.mp hy).2, by simp [mem_insert, hy_ne_a, hnot]⟩)
              a haR ((F.mem_neighborFinset a y).mp (mem_inter.mp hy).1).symm
          have hc := card_le_card ha_sub; rw [card_singleton] at hc; omega
        subst hab
        have hsp := D.deg_split a; have hd6 := (D.hdegR a haR).1 h0; have hd7 := (D.hdegR a haR).2.2
        have hdU := D.dU_ge2 haR; have hdV := D.dV_ge2 haR
        by_cases hU2 : (F.neighborFinset a ∩ D.U).card = 2
        · have hv6_not : v6 ∈ D.Vp \ F.neighborFinset a := mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hv6).1).1,
            fun h => (mem_sdiff.mp (hb_eq.symm ▸ mem_singleton_self a)).2
              (mem_inter.mpr ⟨(F.mem_neighborFinset v6 a).mpr ((F.mem_neighborFinset a v6).mp h).symm, haR⟩)⟩
          have hg := D.gain_V hdR heV haR
          have h1 := single_le_sum (f := fun w => 2 * (F.neighborFinset w ∩ D.R).card - F.degree w)
            (fun _ _ => Nat.zero_le _) hv6_not
          rw [D.hdegV0 h0 v6 (mem_filter.mp (mem_filter.mp hv6).1).1, (mem_filter.mp hv6).2] at h1
          omega
        · have hV2 : (F.neighborFinset a ∩ D.Vp).card = 2 := by omega
          have hu6_not : u6 ∈ D.U \ F.neighborFinset a := mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hu6).1).1,
            fun h => (mem_sdiff.mp (ha_eq.symm ▸ mem_singleton_self a)).2
              (mem_inter.mpr ⟨(F.mem_neighborFinset u6 a).mpr ((F.mem_neighborFinset a u6).mp h).symm, haR⟩)⟩
          have hg := D.gain_U hdR (by rw [h0, add_zero]; exact heU) haR
          have h1 := single_le_sum (f := fun w => 2 * (F.neighborFinset w ∩ D.R).card - 8)
            (fun _ _ => Nat.zero_le _) hu6_not
          rw [(mem_filter.mp hu6).2] at h1; rw [h0] at hg
          omega
  · -- dR = 3: no 6-set => (3,3,0), (3,3,0)
    rw [hd] at hdR heV heU hU_cnt hV_cnt
    obtain ⟨hUle5, hVle5⟩ := D.no_six_set_dR3 hdR heV (by rw [h0, add_zero]; exact heU) (by decide)
    have hU6_0 : U6.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
      have := hUle5 u (mem_filter.mp hu).1; have := (mem_filter.mp hu).2; omega)
    have hV6_0 : V6.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := hVle5 v (mem_filter.mp hv).1 (D.hdegV0 h0 v (mem_filter.mp (mem_filter.mp hv).1).1)
      have := (mem_filter.mp hv).2; omega)
    dsimp only [U3, U4, U6, V3, V4, V6] at hU_cnt hV_cnt hU6_0 hV6_0
    exact D.eps0_dR3_false h0 hUp6 hVp6 (by omega) (by omega) (by omega) (by omega)
  · -- dR = 4: no 6-set => (4,2,0), (4,2,0)
    rw [hd] at hdR heV heU hU_cnt hV_cnt
    obtain ⟨hUle5, hVle5⟩ := D.no_six_set_dR3 hdR heV (by rw [h0, add_zero]; exact heU) (by decide)
    have hU6_0 : U6.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
      have := hUle5 u (mem_filter.mp hu).1; have := (mem_filter.mp hu).2; omega)
    have hV6_0 : V6.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := hVle5 v (mem_filter.mp hv).1 (D.hdegV0 h0 v (mem_filter.mp (mem_filter.mp hv).1).1)
      have := (mem_filter.mp hv).2; omega)
    dsimp only [U3, U4, U6, V3, V4, V6] at hU_cnt hV_cnt hU6_0 hV6_0
    exact D.eps0_dR4_false h0 hUp6 hVp6 (by omega) (by omega) (by omega) (by omega)


/- Section 4C: Regime 2 (eps = 1, |Uact| = 6, |Vact| = 6, dR in {3, 4}) -/

/- Lemma 4C-1: kills all 3 Regime 2 tuples with |V4| >= 4:
   (dR=3, kz=1, U5=2, V4=5), (dR=3, kz=2, U5=2, V4=4), (dR=4, kz=1, U5=1, U4=1, V4=4) -/
lemma eps1_v4_ge4_false (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    {dR : ℕ} (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (hU_vals : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 3 ∨
      (F.neighborFinset u ∩ D.R).card = 4 ∨ (F.neighborFinset u ∩ D.R).card = 5)
    (hV_vals : ∀ v ∈ D.Vact, v ≠ D.z → (F.neighborFinset v ∩ D.R).card = 3 ∨ (F.neighborFinset v ∩ D.R).card = 4)
    (hU5_z : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 5 → F.neighborFinset u ∩ D.Vact = {D.z})
    (hd34 : dR = 3 ∨ dR = 4)
    (hV4_ge4 : 4 ≤ (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card)
    (hU_bal : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card +
      2 * (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 5).card + dR = 7)
    (hV_bal : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card +
      (F.neighborFinset D.z ∩ D.R).card + dR = 9) : False := by
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let U5 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 5
  let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4
  change 4 ≤ V4.card at hV4_ge4
  change U4.card + 2 * U5.card + dR = 7 at hU_bal
  change V4.card + (F.neighborFinset D.z ∩ D.R).card + dR = 9 at hV_bal
  have hU_part : U3 ∪ U4 ∪ U5 = D.Uact := by
    ext u; simp only [U3, U4, U5, mem_union, mem_filter]
    exact ⟨fun h => h.elim (fun h' => h'.elim And.left And.left) And.left,
      fun hu => by rcases hU_vals u hu with h | h | h; exact Or.inl (Or.inl ⟨hu, h⟩); exact Or.inl (Or.inr ⟨hu, h⟩); exact Or.inr ⟨hu, h⟩⟩
  have d34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have d35 : Disjoint U3 U5 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have d45 : Disjoint U4 U5 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have hU_tot : U3.card + U4.card + U5.card = 6 := by
    rw [← hUp6, ← hU_part, card_union_of_disjoint (disjoint_union_left.mpr ⟨d35, d45⟩), card_union_of_disjoint d34]
  have hV_part : V3 ∪ V4 ∪ {D.z} = D.Vact := by
    ext v; simp only [V3, V4, mem_union, mem_filter, mem_singleton]
    constructor
    · rintro ((⟨hv, _, _⟩ | ⟨hv, _, _⟩) | rfl); exact hv; exact hv; exact hzA
    · intro hv; by_cases eq : v = D.z
      · exact Or.inr eq
      · rcases hV_vals v hv eq with h3 | h4
        · exact Or.inl (Or.inl ⟨hv, hrest v (mem_filter.mp hv).1 eq, h3⟩)
        · exact Or.inl (Or.inr ⟨hv, hrest v (mem_filter.mp hv).1 eq, h4⟩)
  have dV34 : Disjoint V3 V4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2.2; have := (mem_filter.mp h2').2.2; omega
  have dV3z : Disjoint V3 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have dV4z : Disjoint V4 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have hV_tot : V3.card + V4.card = 5 := by
    have hc : (V3 ∪ V4 ∪ {D.z}).card = 6 := by rw [hV_part, hVp6]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), card_union_of_disjoint dV34, card_singleton] at hc; omega
  obtain ⟨v1, v2, F1, F2, G1, G2, hv1, hv2, hF1_def, hF2_def, hF1U3, hF2U3, hdisF, hF1_2, hF2_2, hU3_ge4,
    hG1_def, hG2_def, hdisG, hG1_1, hG1_3, hG2_1, hG2_3, hG12_eq⟩ :=
    D.v4_ge4_split hUp6 hVp6 V4 rfl hV4_ge4
  change F1 ⊆ U3 at hF1U3; change F2 ⊆ U3 at hF2U3; change 4 ≤ U3.card at hU3_ge4; change U3.card = 4 → G1 ∪ G2 = V4 at hG12_eq
  have hU3_eq4 : U3.card = 4 := by omega
  have hG12_all : G1 ∪ G2 = V4 := hG12_eq hU3_eq4
  have hF12_all : F1 ∪ F2 = U3 := eq_of_subset_of_card_le (union_subset hF1U3 hF2U3)
    (by rw [card_union_of_disjoint hdisF, hF1_2, hF2_2, hU3_eq4])
  have hG_sum : G1.card + G2.card = V4.card := by rw [← card_union_of_disjoint hdisG, hG12_all]
  have hJ1 := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv1).1 (mem_filter.mp hv1).2.1 (mem_filter.mp hv1).2.2).2.2.1
  have hJ2 := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv2).1 (mem_filter.mp hv2).2.1 (mem_filter.mp hv2).2.2).2.2.1
  have hF1_same : ∀ a ∈ F1, ∀ b ∈ F1, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R :=
    fun a ha b hb => (hJ1 a (hF1_def ▸ ha)).trans (hJ1 b (hF1_def ▸ hb)).symm
  have hF2_same : ∀ a ∈ F2, ∀ b ∈ F2, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R :=
    fun a ha b hb => (hJ2 a (hF2_def ▸ ha)).trans (hJ2 b (hF2_def ▸ hb)).symm
  have hdz_Uact := D.dUact_eq hUp6 hzA; rw [hz7] at hdz_Uact
  have hU5_sub_z : U5 ⊆ F.neighborFinset D.z ∩ D.Uact := fun u hu => by
    have hz_in : D.z ∈ F.neighborFinset u ∩ D.Vact := by rw [hU5_z u (mem_filter.mp hu).1 (mem_filter.mp hu).2]; exact mem_singleton_self D.z
    exact mem_inter.mpr ⟨(F.mem_neighborFinset D.z u).mpr ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hz_in).1).symm, (mem_filter.mp hu).1⟩
  have hz_F1 : (F.neighborFinset D.z ∩ F1).card = 0 ∨ (F.neighborFinset D.z ∩ F1).card = 2 :=
    D.even_deg_pair_U (hF1U3.trans (filter_subset _ _ |>.trans (filter_subset _ _))) hF1_2 hF1_same hzV
  have hz_F2 : (F.neighborFinset D.z ∩ F2).card = 0 ∨ (F.neighborFinset D.z ∩ F2).card = 2 :=
    D.even_deg_pair_U (hF2U3.trans (filter_subset _ _ |>.trans (filter_subset _ _))) hF2_2 hF2_same hzV
  rcases hd34 with rfl | rfl
  · -- dR = 3: U4 = 0, U5 = 2, U3 = 4, kz in {1, 2}, V4 in {5, 4}
    have hU4_0 : U4.card = 0 := by omega
    have hU5_2 : U5.card = 2 := by omega
    have hU35 : U3 ∪ U5 = D.Uact := by
      have hU4e : U4 = ∅ := card_eq_zero.mp hU4_0; rw [← hU_part, hU4e, union_empty]
    have hz_split : (F.neighborFinset D.z ∩ D.Uact).card =
        (F.neighborFinset D.z ∩ F1).card + (F.neighborFinset D.z ∩ F2).card + U5.card := by
      conv_lhs => rw [← hU35, ← hF12_all, inter_union_distrib_left, inter_union_distrib_left]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(d35.mono_left hF1U3).mono inter_subset_right inter_subset_right,
            (d35.mono_left hF2U3).mono inter_subset_right inter_subset_right⟩),
        card_union_of_disjoint (hdisF.mono inter_subset_right inter_subset_right),
        inter_eq_right.mpr fun u hu => (mem_inter.mp (hU5_sub_z hu)).1]
    by_cases hkz2 : (F.neighborFinset D.z ∩ D.R).card = 2
    · -- kz = 2: d_{Uact}(z) = 3, U5 = 2 => d_{U3}(z) = 1, impossible by parity!
      omega
    · -- kz = 1, V4 = 5, V3 = 0: {G1, G2} = {2, 3}, WLOG G1 = 2, G2 = 3, F1 ~ z, S1 ∩ S2 = ∅, e(U5, S2 \ {a}) = 5 <= 4!
      have hkz1 : (F.neighborFinset D.z ∩ D.R).card = 1 := by omega
      have hV4_5 : V4.card = 5 := by omega
      have hV3_0 : V3.card = 0 := by omega
      have hV4z_all : V4 ∪ {D.z} = D.Vact := by
        have hV3e : V3 = ∅ := card_eq_zero.mp hV3_0; rw [← hV_part, hV3e, empty_union]
      have hkill_kz1 : ∀ (vA vB : Fin 23) (FA FB GA GB : Finset (Fin 23)),
          vA ∈ V4 → vB ∈ V4 → FA = F.neighborFinset vA ∩ D.Uact → FB = F.neighborFinset vB ∩ D.Uact →
          FA ⊆ U3 → FB ⊆ U3 → Disjoint FA FB → FA.card = 2 → FB.card = 2 → FA ∪ FB = U3 →
          GA = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset vA ∩ D.R) →
          GB = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset vB ∩ D.R) →
          Disjoint GA GB → GA ∪ GB = V4 → GA.card = 2 → GB.card = 3 →
          (F.neighborFinset D.z ∩ FA).card = 2 → False := by
        intro vA vB FA FB GA GB hvA hvB hFA hFB hFAU hFBU hdisF' hFA2 hFB2 hFAB hGA hGB hdisG' hGAB hGA2 hGB3 hzFA2
        let SA := D.R \ (F.neighborFinset vA ∩ D.R)
        let SB := D.R \ (F.neighborFinset vB ∩ D.R)
        have hSA3 : SA.card = 3 := by dsimp only [SA]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hvA).2.2]
        have hSB3 : SB.card = 3 := by dsimp only [SB]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hvB).2.2]
        have hJA := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvA).1 (mem_filter.mp hvA).2.1 (mem_filter.mp hvA).2.2).2.2.1
        have hJB := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvB).1 (mem_filter.mp hvB).2.1 (mem_filter.mp hvB).2.2).2.2.1
        obtain ⟨uA, huA⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ FA).card)
        have huAFA := (mem_inter.mp huA).2
        have hzuA := (F.mem_neighborFinset D.z uA).mp (mem_inter.mp huA).1
        have hSA_dis_Kz : Disjoint SA (F.neighborFinset D.z ∩ D.R) := by
          dsimp only [SA]; rw [← hJA uA (hFA ▸ huAFA)]
          exact (D.adj_disj_R (mem_filter.mp (mem_inter.mp (hFA ▸ huAFA)).2).1 hzV).mp hzuA.symm
        have hdisS : Disjoint SA SB := Finset.disjoint_left.mpr fun x hxA hxB => by
          have hxR := (mem_sdiff.mp hxA).1
          have h0V : (F.neighborFinset x ∩ D.Vp).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
            have xv := (F.mem_neighborFinset x v).mp (mem_inter.mp hv).1
            have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
              card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩⟩⟩
            rw [← hV4z_all] at hvA'
            rcases mem_union.mp hvA' with hv4 | hvz
            · rw [← hGAB] at hv4
              rcases mem_union.mp hv4 with h1' | h2'
              · rw [hGA] at h1'; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp h1').2 ▸
                  mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
              · rw [hGB] at h2'; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp h2').2 ▸
                  mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
            · rw [mem_singleton.mp hvz] at xv
              exact Finset.disjoint_left.mp hSA_dis_Kz hxA (mem_inter.mpr ⟨(F.mem_neighborFinset D.z x).mpr xv.symm, hxR⟩))
          have := D.dV_ge2 hxR; omega
        have hiA : ∀ x ∈ D.R \ SA, ∀ y ∈ D.R \ SA, ¬ F.Adj x y := fun x hx y hy => by
          dsimp only [SA] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
          exact independent_neighbors F D.tf vA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        have hiB : ∀ x ∈ D.R \ SB, ∀ y ∈ D.R \ SB, ¬ F.Adj x y := fun x hx y hy => by
          dsimp only [SB] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
          exact independent_neighbors F D.tf vB x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hSA3 hSB3 hdisS hiA hiB
        have hy_notAB : y ∉ SA ∧ y ∉ SB := by
          have hm : y ∈ D.R \ (SA ∪ SB) := hy_eq.symm ▸ mem_singleton_self y
          exact ⟨fun h => (mem_sdiff.mp hm).2 (mem_union_left SB h),
            fun h => (mem_sdiff.mp hm).2 (mem_union_right SA h)⟩
        have hy_U5 : F.neighborFinset y ∩ D.U = U5 := by
          have hsub : F.neighborFinset y ∩ D.U ⊆ U5 := fun u hu => by
            have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
            rw [← hU35] at huA'
            refine (mem_union.mp huA').resolve_left fun hu3 => ?_
            rw [← hFAB] at hu3
            rcases mem_union.mp hu3 with ha | hb
            · exact hy_notAB.1 (by dsimp only [SA]; rw [← hJA u (hFA ▸ ha)]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
            · exact hy_notAB.2 (by dsimp only [SB]; rw [← hJB u (hFB ▸ hb)]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
          exact eq_of_subset_of_card_le hsub (by have := D.dU_ge2 hyR; omega)
        obtain ⟨a, ha_eq⟩ := card_eq_one.mp hkz1
        have haR : a ∈ D.R := (mem_inter.mp (ha_eq.symm ▸ mem_singleton_self a)).2
        have ha_notA : a ∉ SA := fun haA => Finset.disjoint_left.mp hSA_dis_Kz haA (ha_eq.symm ▸ mem_singleton_self a)
        have ha_ne_y : a ≠ y := fun eq => by
          obtain ⟨u5, hu5⟩ := card_pos.mp (by omega : 0 < U5.card)
          have hu5y : y ∈ F.neighborFinset u5 ∩ D.R := mem_inter.mpr
            ⟨(F.mem_neighborFinset u5 y).mpr ((F.mem_neighborFinset y u5).mp (mem_inter.mp (hy_U5.symm ▸ hu5)).1).symm, hyR⟩
          have hu5z : F.Adj u5 D.z := (F.mem_neighborFinset D.z u5).mp (mem_inter.mp (hU5_sub_z hu5)).1 |>.symm
          exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu5).1).1 hzV).mp hu5z)
            hu5y (eq ▸ (ha_eq.symm ▸ mem_singleton_self a))
        have ha_in_SB : a ∈ SB := by
          by_contra hnot
          have hm : a ∈ D.R \ (SA ∪ SB) := mem_sdiff.mpr ⟨haR, fun h => (mem_union.mp h).elim ha_notA hnot⟩
          rw [hy_eq] at hm; exact ha_ne_y (mem_singleton.mp hm)
        -- Compute ∑_{x ∈ SA} d_V(x) = 3 * 3 = 9 (GB only!), ∑_{x ∈ SA} d_R(x) = 3 (all dR = 3 edges go SA <-> SB!)
        have hSA_V : ∀ x ∈ SA, (F.neighborFinset x ∩ D.Vp).card = 3 := fun x hx => by
          have heq : F.neighborFinset x ∩ D.Vp = GB := by
            ext v; simp only [mem_inter, mem_neighborFinset]
            constructor
            · rintro ⟨xv, hvV⟩
              have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨hvV,
                card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, sdiff_subset hx⟩⟩⟩
              rw [← hV4z_all] at hvA'
              rcases mem_union.mp hvA' with hv4 | hvz
              · rw [← hGAB] at hv4
                refine (mem_union.mp hv4).resolve_left fun hga => ?_
                rw [hGA] at hga
                exact (mem_sdiff.mp hx).2 ((mem_filter.mp hga).2 ▸
                  mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, sdiff_subset hx⟩)
              · rw [mem_singleton.mp hvz] at xv
                exact (Finset.disjoint_left.mp hSA_dis_Kz hx
                  (mem_inter.mpr ⟨(F.mem_neighborFinset D.z x).mpr xv.symm, sdiff_subset hx⟩)).elim
            · intro hgb; rw [hGB] at hgb
              have hx_notB : x ∉ SB := fun h => Finset.disjoint_left.mp hdisS hx h
              have hm : x ∈ F.neighborFinset vB ∩ D.R := by by_contra hn; exact hx_notB (mem_sdiff.mpr ⟨sdiff_subset hx, hn⟩)
              rw [← (mem_filter.mp hgb).2] at hm
              exact ⟨((F.mem_neighborFinset v x).mp (mem_inter.mp hm).1).symm,
                (mem_filter.mp (mem_filter.mp (mem_filter.mp hgb).1).1).1⟩
          rw [heq, hGB3]
        have hSA_ind : ∀ x ∈ SA, ∀ y ∈ SA, ¬ F.Adj x y := fun x hx y hy => by
          have hx' : x ∈ F.neighborFinset uA ∩ D.R := by rw [hJA uA (hFA ▸ huAFA)]; exact hx
          have hy' : y ∈ F.neighborFinset uA ∩ D.R := by rw [hJA uA (hFA ▸ huAFA)]; exact hy
          exact independent_neighbors F D.tf uA x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hSB_ind : ∀ x ∈ SB, ∀ y ∈ SB, ¬ F.Adj x y := by
          obtain ⟨uB, huB⟩ := card_pos.mp (by omega : 0 < FB.card)
          exact fun x hx y hy => by
            have hx' : x ∈ F.neighborFinset uB ∩ D.R := by rw [hJB uB (hFB ▸ huB)]; exact hx
            have hy' : y ∈ F.neighborFinset uB ∩ D.R := by rw [hJB uB (hFB ▸ huB)]; exact hy
            exact independent_neighbors F D.tf uB x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hSA_dR : (∑ x ∈ SA, (F.neighborFinset x ∩ D.R).card) = 3 := by
          have hR_eq : D.R = SA ∪ SB ∪ {y} := by
            rw [← hy_eq, union_sdiff_of_subset (union_subset sdiff_subset sdiff_subset)]
          have dAy : Disjoint SA {y} := Finset.disjoint_left.mpr fun _ h1' h2' => hy_notAB.1 (mem_singleton.mp h2' ▸ h1')
          have dBy : Disjoint SB {y} := Finset.disjoint_left.mpr fun _ h1' h2' => hy_notAB.2 (mem_singleton.mp h2' ▸ h1')
          have heqA : ∀ x ∈ SA, F.neighborFinset x ∩ D.R = F.neighborFinset x ∩ SB := fun x hx => by
            ext w; simp only [mem_inter, mem_neighborFinset]
            refine ⟨fun ⟨xw, hwR⟩ => ⟨xw, ?_⟩, fun ⟨xw, hwB⟩ => ⟨xw, sdiff_subset hwB⟩⟩
            rw [hR_eq] at hwR; rcases mem_union.mp hwR with hAB | hy'
            · exact (mem_union.mp hAB).resolve_left fun hwA => hSA_ind x hx w hwA xw
            · rw [mem_singleton.mp hy'] at xw
              have := card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr xw.symm, sdiff_subset hx⟩⟩; omega
          have heqB : ∀ x ∈ SB, F.neighborFinset x ∩ D.R = F.neighborFinset x ∩ SA := fun x hx => by
            ext w; simp only [mem_inter, mem_neighborFinset]
            refine ⟨fun ⟨xw, hwR⟩ => ⟨xw, ?_⟩, fun ⟨xw, hwA⟩ => ⟨xw, sdiff_subset hwA⟩⟩
            rw [hR_eq] at hwR; rcases mem_union.mp hwR with hAB | hy'
            · exact (mem_union.mp hAB).resolve_right fun hwB => hSB_ind x hx w hwB xw
            · rw [mem_singleton.mp hy'] at xw
              have := card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr xw.symm, sdiff_subset hx⟩⟩; omega
          have htot : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) =
              (∑ x ∈ SA, (F.neighborFinset x ∩ D.R).card) + (∑ x ∈ SB, (F.neighborFinset x ∩ D.R).card) +
              (F.neighborFinset y ∩ D.R).card := by
            rw [show (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) =
                ∑ x ∈ SA ∪ SB ∪ {y}, (F.neighborFinset x ∩ D.R).card by rw [hR_eq]]
            rw [sum_union (disjoint_union_left.mpr ⟨dAy, dBy⟩), sum_union hdisS, sum_singleton]
          have hflip : (∑ x ∈ SB, (F.neighborFinset x ∩ D.R).card) = ∑ x ∈ SA, (F.neighborFinset x ∩ D.R).card := by
            rw [sum_congr rfl fun x hx => congrArg card (heqB x hx), sum_flip F SB SA]
            exact (sum_congr rfl fun x hx => congrArg card (heqA x hx)).symm
          rw [hdR, hflip, hy_dR0] at htot; omega
        -- Thus ∑_{x ∈ SA} d_U(x) = 21 - 9 - 3 = 9, so e(U5, SA) = 9 - 6 = 3;
        -- yet e(U5, R) = 10, e(U5, {y}) = 2, e(U5, {a}) = 0 => e(U5, SB \ {a}) = 5 <= 2 * 2 = 4!
        have hSA_U : (∑ x ∈ SA, (F.neighborFinset x ∩ D.U).card) = 9 := by
          have hs : (∑ x ∈ SA, (F.neighborFinset x ∩ D.U).card) + (∑ x ∈ SA, (F.neighborFinset x ∩ D.Vp).card) +
              (∑ x ∈ SA, (F.neighborFinset x ∩ D.R).card) = 21 := by
            rw [← sum_add_distrib, ← sum_add_distrib]
            calc _ = ∑ _x ∈ SA, 7 := sum_congr rfl fun x hx => by
                     have := D.deg_split x; have := (D.hdegR x (sdiff_subset hx)).2.1 h1; omega
                 _ = 21 := by rw [sum_const, smul_eq_mul, hSA3]
          have hV9 : (∑ x ∈ SA, (F.neighborFinset x ∩ D.Vp).card) = 9 := by
            calc _ = ∑ _x ∈ SA, 3 := sum_congr rfl hSA_V
                 _ = 9 := by rw [sum_const, smul_eq_mul, hSA3]
          omega
        have heU5_SA : (∑ u ∈ U5, (F.neighborFinset u ∩ SA).card) = 3 := by
          have h1' : (∑ x ∈ SA, (F.neighborFinset x ∩ D.U).card) =
              (∑ u ∈ FA, (F.neighborFinset u ∩ SA).card) + (∑ u ∈ FB, (F.neighborFinset u ∩ SA).card) +
              (∑ u ∈ U5, (F.neighborFinset u ∩ SA).card) := by
            rw [sum_flip F SA D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
            have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ SA).card) = 0 :=
              sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
                (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
                  card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
            rw [h0', zero_add, ← hU35, ← hFAB,
              sum_union (disjoint_union_left.mpr ⟨d35.mono_left hFAU, d35.mono_left hFBU⟩),
              sum_union hdisF']
          have hFA6 : (∑ u ∈ FA, (F.neighborFinset u ∩ SA).card) = 6 := by
            calc _ = ∑ _u ∈ FA, 3 := sum_congr rfl fun u hu => by
                     have heq : F.neighborFinset u ∩ SA = SA := inter_eq_right.mpr fun x hx => by
                       have hx' : x ∈ F.neighborFinset u ∩ D.R := by rw [hJA u (hFA ▸ hu)]; exact hx
                       exact (mem_inter.mp hx').1
                     rw [heq, hSA3]
                 _ = 6 := by rw [sum_const, smul_eq_mul, hFA2]
          have hFB0 : (∑ u ∈ FB, (F.neighborFinset u ∩ SA).card) = 0 := sum_eq_zero fun u hu =>
            card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              Finset.disjoint_left.mp hdisS (mem_inter.mp hx).2 (by
                dsimp only [SB]; rw [← hJB u (hFB ▸ hu)]
                exact mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
          omega
        have heU5_tot : (∑ u ∈ U5, (F.neighborFinset u ∩ D.R).card) = 10 := by
          calc _ = ∑ _u ∈ U5, 5 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
               _ = 10 := by rw [sum_const, smul_eq_mul, hU5_2]
        have heU5_le9 : (∑ u ∈ U5, (F.neighborFinset u ∩ D.R).card) ≤ 9 := by
          have hR_eq : D.R = SA ∪ (SB.erase a) ∪ {a, y} := by
            ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton]
            constructor
            · intro hxR
              by_cases hxA : x ∈ SA
              · exact Or.inl (Or.inl hxA)
              · by_cases hxB : x ∈ SB
                · by_cases hxa : x = a
                  · exact Or.inr (Or.inl hxa)
                  · exact Or.inl (Or.inr ⟨hxa, hxB⟩)
                · have hm : x ∈ D.R \ (SA ∪ SB) := mem_sdiff.mpr ⟨hxR, fun h => (mem_union.mp h).elim hxA hxB⟩
                  rw [hy_eq] at hm; exact Or.inr (Or.inr (mem_singleton.mp hm))
            · rintro ((hxA | ⟨_, hxB⟩) | (rfl | rfl))
              exact sdiff_subset hxA; exact sdiff_subset hxB; exact haR; exact hyR
          have hsplit : (∑ u ∈ U5, (F.neighborFinset u ∩ D.R).card) ≤
              (∑ u ∈ U5, (F.neighborFinset u ∩ SA).card) +
              (∑ u ∈ U5, (F.neighborFinset u ∩ SB.erase a).card) +
              (∑ u ∈ U5, (F.neighborFinset u ∩ {a, y}).card) := by
            rw [← sum_add_distrib, ← sum_add_distrib]
            refine sum_le_sum fun u _ => ?_
            conv_lhs => rw [hR_eq, inter_union_distrib_left, inter_union_distrib_left]
            exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
          have hSB4 : (∑ u ∈ U5, (F.neighborFinset u ∩ SB.erase a).card) ≤ 4 := by
            calc _ ≤ ∑ _u ∈ U5, 2 := sum_le_sum fun _ _ => (card_le_card inter_subset_right).trans
                     (by rw [card_erase_of_mem ha_in_SB, hSB3])
                 _ = 4 := by rw [sum_const, smul_eq_mul, hU5_2]
          have hay2 : (∑ u ∈ U5, (F.neighborFinset u ∩ {a, y}).card) ≤ 2 := by
            calc _ ≤ ∑ _u ∈ U5, 1 := sum_le_sum fun u hu => by
                     have hsub1 : F.neighborFinset u ∩ {a, y} ⊆ {y} := fun w hw => by
                       rcases mem_insert.mp (mem_inter.mp hw).2 with hwa | h2'
                       · exfalso; rw [hwa] at hw
                         have huz := ((F.mem_neighborFinset D.z u).mp (mem_inter.mp (hU5_sub_z hu)).1).symm
                         exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu).1).1 hzV).mp huz)
                           (mem_inter.mpr ⟨(mem_inter.mp hw).1, haR⟩) (ha_eq.symm ▸ mem_singleton_self a)
                       · exact h2'
                     exact (card_le_card hsub1).trans_eq (card_singleton y)
                 _ = 2 := by rw [sum_const, smul_eq_mul, hU5_2, mul_one]
          omega
        omega
      -- Dispatch {G1, G2} = {2, 3} and which of F1, F2 sees z!
      rcases show (G1.card = 2 ∧ G2.card = 3) ∨ (G1.card = 3 ∧ G2.card = 2) by omega with ⟨h2, h3⟩ | ⟨h3, h2⟩
      · have hzF1 : (F.neighborFinset D.z ∩ F1).card = 2 := by
          rcases hz_F1 with h0' | h2'
          · exfalso
            have hzF2 : (F.neighborFinset D.z ∩ F2).card = 2 := by omega
            obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ F2).card)
            have hu0F2 := (mem_inter.mp hu0).2
            have hsub : insert D.z G2 ⊆ F.neighborFinset u0 ∩ D.Vact := insert_subset
              (mem_inter.mpr ⟨(F.mem_neighborFinset u0 D.z).mpr ((F.mem_neighborFinset D.z u0).mp (mem_inter.mp hu0).1).symm, hzA⟩)
              (fun v hv => by
                have hv' : v ∈ V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v2 ∩ D.R) := hG2_def ▸ hv
                have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp (mem_filter.mp hv').1).1).1
                  (mem_filter.mp (mem_filter.mp hv2).1).1 (mem_filter.mp hv').2
                have hm : u0 ∈ F.neighborFinset v ∩ D.Uact := hsame.symm ▸ (hF2_def ▸ hu0F2)
                exact mem_inter.mpr ⟨(F.mem_neighborFinset u0 v).mpr ((F.mem_neighborFinset v u0).mp (mem_inter.mp hm).1).symm,
                  (mem_filter.mp (mem_filter.mp hv').1).1⟩)
            have hz_not : D.z ∉ G2 := fun h => by have := (mem_filter.mp (mem_filter.mp (hG2_def ▸ h)).1).2.1; omega
            have hc := card_le_card hsub; rw [card_insert_of_notMem hz_not, h3] at hc
            have hsp := D.dVact_eq hVp6 (mem_filter.mp (hF2U3 hu0F2)).1; rw [(mem_filter.mp (hF2U3 hu0F2)).2] at hsp; omega
          · exact h2'
        exact hkill_kz1 v1 v2 F1 F2 G1 G2 hv1 hv2 hF1_def hF2_def hF1U3 hF2U3 hdisF hF1_2 hF2_2 hF12_all
          hG1_def hG2_def hdisG hG12_all h2 h3 hzF1
      · have hzF2 : (F.neighborFinset D.z ∩ F2).card = 2 := by
          rcases hz_F2 with h0' | h2'
          · exfalso
            have hzF1 : (F.neighborFinset D.z ∩ F1).card = 2 := by omega
            obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ F1).card)
            have hu0F1 := (mem_inter.mp hu0).2
            have hsub : insert D.z G1 ⊆ F.neighborFinset u0 ∩ D.Vact := insert_subset
              (mem_inter.mpr ⟨(F.mem_neighborFinset u0 D.z).mpr ((F.mem_neighborFinset D.z u0).mp (mem_inter.mp hu0).1).symm, hzA⟩)
              (fun v hv => by
                have hv' : v ∈ V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v1 ∩ D.R) := hG1_def ▸ hv
                have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp (mem_filter.mp hv').1).1).1
                  (mem_filter.mp (mem_filter.mp hv1).1).1 (mem_filter.mp hv').2
                have hm : u0 ∈ F.neighborFinset v ∩ D.Uact := hsame.symm ▸ (hF1_def ▸ hu0F1)
                exact mem_inter.mpr ⟨(F.mem_neighborFinset u0 v).mpr ((F.mem_neighborFinset v u0).mp (mem_inter.mp hm).1).symm,
                  (mem_filter.mp (mem_filter.mp hv').1).1⟩)
            have hz_not : D.z ∉ G1 := fun h => by have := (mem_filter.mp (mem_filter.mp (hG1_def ▸ h)).1).2.1; omega
            have hc := card_le_card hsub; rw [card_insert_of_notMem hz_not, h3] at hc
            have hsp := D.dVact_eq hVp6 (mem_filter.mp (hF1U3 hu0F1)).1; rw [(mem_filter.mp (hF1U3 hu0F1)).2] at hsp; omega
          · exact h2'
        exact hkill_kz1 v2 v1 F2 F1 G2 G1 hv2 hv1 hF2_def hF1_def hF2U3 hF1U3 hdisF.symm hF2_2 hF1_2
          (union_comm F2 F1 ▸ hF12_all) hG2_def hG1_def hdisG.symm (union_comm G2 G1 ▸ hG12_all) h2 h3 hzF2
  · -- dR = 4: kz = 1, V4 = 4, V3 = 1 ({v0}), U5 = 1 ({u5}), U4 = 1 ({u4}), U3 = 4 (F1 ⊔ F2)
    have hzposR : 1 ≤ (F.neighborFinset D.z ∩ D.R).card := hzpos
    have hkz1 : (F.neighborFinset D.z ∩ D.R).card = 1 := by omega
    have hV4_4 : V4.card = 4 := by omega
    have hV3_1 : V3.card = 1 := by omega
    have hU4_1 : U4.card = 1 := by omega
    have hU5_1 : U5.card = 1 := by omega
    obtain ⟨v0, hv0_eq⟩ := card_eq_one.mp hV3_1
    obtain ⟨u4, hu4_eq⟩ := card_eq_one.mp hU4_1
    obtain ⟨u5, hu5_eq⟩ := card_eq_one.mp hU5_1
    have hv0 : v0 ∈ V3 := hv0_eq.symm ▸ mem_singleton_self v0
    have hu4 : u4 ∈ U4 := hu4_eq.symm ▸ mem_singleton_self u4
    have hu5 : u5 ∈ U5 := hu5_eq.symm ▸ mem_singleton_self u5
    -- u4 sees v0 and z (its only 2 possible neighbors in Vact, since V4 only sees U3)!
    have hu4_N : F.neighborFinset u4 ∩ D.Vact = {v0, D.z} := by
      have hsub : F.neighborFinset u4 ∩ D.Vact ⊆ {v0, D.z} := fun v hv => by
        have hvA := (mem_inter.mp hv).2
        have huv := (F.mem_neighborFinset u4 v).mp (mem_inter.mp hv).1
        rw [← hV_part] at hvA
        rcases mem_union.mp hvA with h34 | hz'
        · rcases mem_union.mp h34 with hv3 | hv4
          · rw [hv0_eq] at hv3; exact mem_insert.mpr (Or.inl (mem_singleton.mp hv3))
          · exfalso
            have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp hv4).1).1 huv
            have := (mem_filter.mp hu4).2; have := (mem_filter.mp hv4).2.2; omega
        · exact mem_insert_of_mem hz'
      have hsp := D.dVact_eq hVp6 (mem_filter.mp hu4).1; rw [(mem_filter.mp hu4).2] at hsp
      have hne : v0 ≠ D.z := fun eq => by rw [eq] at hv0; have := (mem_filter.mp hv0).2.1; omega
      exact eq_of_subset_of_card_le hsub (by rw [card_pair hne]; omega)
    have hv0_u4 : F.Adj u4 v0 := (F.mem_neighborFinset u4 v0).mp (mem_inter.mp (hu4_N.symm ▸ mem_insert_self v0 {D.z})).1
    have hz_u4 : F.Adj u4 D.z := (F.mem_neighborFinset u4 D.z).mp (mem_inter.mp (hu4_N.symm ▸ mem_insert_of_mem (mem_singleton_self D.z))).1
    have hKv0_eq : F.neighborFinset v0 ∩ D.R = D.R \ (F.neighborFinset u4 ∩ D.R) :=
      (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp hv0).1).1 hv0_u4
        (by rw [(mem_filter.mp hu4).2, (mem_filter.mp hv0).2.2])).1
    have hKz_sub : F.neighborFinset D.z ∩ D.R ⊆ F.neighborFinset v0 ∩ D.R := fun x hx => by
      rw [hKv0_eq]
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxu =>
        Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu4).1).1 hzV).mp hz_u4) hxu hx⟩
    -- v0 has d_{Uact}(v0) = 3: sees u4 (1), misses u5 (since 3+5=8>7), so sees 2 of U3 = F1 ⊔ F2 (either F1 or F2)!
    have hv0_U3 : (F.neighborFinset v0 ∩ F1).card + (F.neighborFinset v0 ∩ F2).card = 2 := by
      have hsp := D.dUact_eq hUp6 (mem_filter.mp hv0).1
      rw [(mem_filter.mp hv0).2.1, (mem_filter.mp hv0).2.2] at hsp
      have hspU : (F.neighborFinset v0 ∩ D.Uact).card =
          (F.neighborFinset v0 ∩ F1).card + (F.neighborFinset v0 ∩ F2).card +
          (F.neighborFinset v0 ∩ U4).card + (F.neighborFinset v0 ∩ U5).card := by
        conv_lhs => rw [← hU_part, ← hF12_all, inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left]
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
              ⟨(d35.mono_left hF1U3).mono inter_subset_right inter_subset_right,
               (d35.mono_left hF2U3).mono inter_subset_right inter_subset_right⟩,
              d45.mono inter_subset_right inter_subset_right⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨(d34.mono_left hF1U3).mono inter_subset_right inter_subset_right,
            (d34.mono_left hF2U3).mono inter_subset_right inter_subset_right⟩),
          card_union_of_disjoint (hdisF.mono inter_subset_right inter_subset_right)]
      have hU4_1' : (F.neighborFinset v0 ∩ U4).card = 1 := by
        rw [hu4_eq, inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset v0 u4).mpr hv0_u4.symm)), card_singleton]
      have hU5_0' : (F.neighborFinset v0 ∩ U5).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
        have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp (mem_inter.mp hu).2).1).1
          (mem_filter.mp (mem_filter.mp hv0).1).1 ((F.mem_neighborFinset v0 u).mp (mem_inter.mp hu).1).symm
        have := (mem_filter.mp (mem_inter.mp hu).2).2; have := (mem_filter.mp hv0).2.2; omega)
      omega
    have hv0_F1 : (F.neighborFinset v0 ∩ F1).card = 0 ∨ (F.neighborFinset v0 ∩ F1).card = 2 :=
      D.even_deg_pair_U (hF1U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hF1_2 hF1_same
        (mem_filter.mp (mem_filter.mp hv0).1).1
    have hkill_C : ∀ (vA vB : Fin 23) (FA FB GA GB : Finset (Fin 23)),
        vA ∈ V4 → vB ∈ V4 → FA = F.neighborFinset vA ∩ D.Uact → FB = F.neighborFinset vB ∩ D.Uact →
        FA ⊆ U3 → FB ⊆ U3 → Disjoint FA FB → FA.card = 2 → FB.card = 2 → FA ∪ FB = U3 →
        GA = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset vA ∩ D.R) →
        GB = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset vB ∩ D.R) →
        Disjoint GA GB → GA ∪ GB = V4 → (F.neighborFinset v0 ∩ FA).card = 2 → False := by
      intro vA vB FA FB GA GB hvA hvB hFA hFB hFAU hFBU hdisF' hFA2 hFB2 hFAB hGA hGB hdisG' hGAB hv0FA2
      let SA := D.R \ (F.neighborFinset vA ∩ D.R)
      let SB := D.R \ (F.neighborFinset vB ∩ D.R)
      have hSA3 : SA.card = 3 := by dsimp only [SA]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hvA).2.2]
      have hSB3 : SB.card = 3 := by dsimp only [SB]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hvB).2.2]
      have hJA := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvA).1 (mem_filter.mp hvA).2.1 (mem_filter.mp hvA).2.2).2.2.1
      have hJB := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvB).1 (mem_filter.mp hvB).2.1 (mem_filter.mp hvB).2.2).2.2.1
      obtain ⟨uA, huA⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset v0 ∩ FA).card)
      have huAFA := (mem_inter.mp huA).2
      have hSA_dis_Kv0 : Disjoint SA (F.neighborFinset v0 ∩ D.R) := by
        dsimp only [SA]; rw [← hJA uA (hFA ▸ huAFA)]
        exact (D.adj_disj_R (mem_filter.mp (mem_inter.mp (hFA ▸ huAFA)).2).1 (mem_filter.mp (mem_filter.mp hv0).1).1).mp
          ((F.mem_neighborFinset v0 uA).mp (mem_inter.mp huA).1).symm
      have hSA_dis_Kz : Disjoint SA (F.neighborFinset D.z ∩ D.R) := hSA_dis_Kv0.mono_right hKz_sub
      have hdisS : Disjoint SA SB := Finset.disjoint_left.mpr fun x hxA hxB => by
        have hxR := (mem_sdiff.mp hxA).1
        have h0V : (F.neighborFinset x ∩ D.Vp).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have xv := (F.mem_neighborFinset x v).mp (mem_inter.mp hv).1
          have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
            card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩⟩⟩
          rw [← hV_part] at hvA'
          rcases mem_union.mp hvA' with h34 | hvz
          · rcases mem_union.mp h34 with hv3 | hv4
            · rw [hv0_eq] at hv3; rw [mem_singleton.mp hv3] at xv
              exact Finset.disjoint_left.mp hSA_dis_Kv0 hxA (mem_inter.mpr ⟨(F.mem_neighborFinset v0 x).mpr xv.symm, hxR⟩)
            · rw [← hGAB] at hv4
              rcases mem_union.mp hv4 with h1' | h2'
              · rw [hGA] at h1'; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp h1').2 ▸
                  mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
              · rw [hGB] at h2'; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp h2').2 ▸
                  mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
          · rw [mem_singleton.mp hvz] at xv
            exact Finset.disjoint_left.mp hSA_dis_Kz hxA (mem_inter.mpr ⟨(F.mem_neighborFinset D.z x).mpr xv.symm, hxR⟩))
        have := D.dV_ge2 hxR; omega
      have hiA : ∀ x ∈ D.R \ SA, ∀ y ∈ D.R \ SA, ¬ F.Adj x y := fun x hx y hy => by
        dsimp only [SA] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
        exact independent_neighbors F D.tf vA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      have hiB : ∀ x ∈ D.R \ SB, ∀ y ∈ D.R \ SB, ¬ F.Adj x y := fun x hx y hy => by
        dsimp only [SB] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
        exact independent_neighbors F D.tf vB x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hSA3 hSB3 hdisS hiA hiB
      have hy_notAB : y ∉ SA ∧ y ∉ SB := by
        have hm : y ∈ D.R \ (SA ∪ SB) := hy_eq.symm ▸ mem_singleton_self y
        exact ⟨fun h => (mem_sdiff.mp hm).2 (mem_union_left SB h),
          fun h => (mem_sdiff.mp hm).2 (mem_union_right SA h)⟩
      -- y is ONLY hit by u4 and u5 in U (so d_U(y) = 2, y in J(u4) and y in J(u5))!
      have hy_U : F.neighborFinset y ∩ D.U = {u4, u5} := by
        have hsub : F.neighborFinset y ∩ D.U ⊆ {u4, u5} := fun u hu => by
          have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
          have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
            card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
          rw [← hU_part] at huA'
          rcases mem_union.mp huA' with h34 | h5'
          · rcases mem_union.mp h34 with hu3 | hu4'
            · exfalso; rw [← hFAB] at hu3
              rcases mem_union.mp hu3 with ha | hb
              · exact hy_notAB.1 (by dsimp only [SA]; rw [← hJA u (hFA ▸ ha)]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
              · exact hy_notAB.2 (by dsimp only [SB]; rw [← hJB u (hFB ▸ hb)]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
            · rw [hu4_eq] at hu4'; exact mem_insert.mpr (Or.inl (mem_singleton.mp hu4'))
          · rw [hu5_eq] at h5'; exact mem_insert_of_mem h5'
        have hne : u4 ≠ u5 := fun eq => by rw [eq] at hu4; have := (mem_filter.mp hu4).2; have := (mem_filter.mp hu5).2; omega
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact D.dU_ge2 hyR)
      -- Since y in J(u4), y not in K(v0) and y not in K(z); so d_V(y) <= |V4| = 4 -> deg(y) <= 2 + 4 + 0 = 6 < 7!
      have hy_u4 : F.Adj u4 y := ((F.mem_neighborFinset y u4).mp (mem_inter.mp (hy_U.symm ▸ mem_insert_self u4 {u5})).1).symm
      have hy_V : (F.neighborFinset y ∩ D.Vp).card ≤ 4 := by
        have hsub : F.neighborFinset y ∩ D.Vp ⊆ V4 := fun v hv => by
          have yv := (F.mem_neighborFinset y v).mp (mem_inter.mp hv).1
          have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
            card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩⟩⟩
          rw [← hV_part] at hvA'
          rcases mem_union.mp hvA' with h34 | hvz
          · refine (mem_union.mp h34).resolve_left fun hv3 => ?_
            rw [hv0_eq] at hv3; rw [mem_singleton.mp hv3] at yv
            exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu4).1).1
              (mem_filter.mp (mem_filter.mp hv0).1).1).mp hv0_u4)
              (mem_inter.mpr ⟨(F.mem_neighborFinset u4 y).mpr hy_u4, hyR⟩)
              (mem_inter.mpr ⟨(F.mem_neighborFinset v0 y).mpr yv.symm, hyR⟩)
          · exfalso; rw [mem_singleton.mp hvz] at yv
            exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu4).1).1 hzV).mp hz_u4)
              (mem_inter.mpr ⟨(F.mem_neighborFinset u4 y).mpr hy_u4, hyR⟩)
              (mem_inter.mpr ⟨(F.mem_neighborFinset D.z y).mpr yv.symm, hyR⟩)
        exact (card_le_card hsub).trans_eq hV4_4
      have hsp_y := D.deg_split y
      have hd7_y := (D.hdegR y hyR).2.1 h1
      have hne : u4 ≠ u5 := fun eq => by rw [eq] at hu4; have := (mem_filter.mp hu4).2; have := (mem_filter.mp hu5).2; omega
      rw [hy_U, card_pair hne] at hsp_y
      omega
    rcases hv0_F1 with h0' | h2'
    · exact hkill_C v2 v1 F2 F1 G2 G1 hv2 hv1 hF2_def hF1_def hF2U3 hF1U3 hdisF.symm hF2_2 hF1_2
        (union_comm F2 F1 ▸ hF12_all) hG2_def hG1_def hdisG.symm (union_comm G2 G1 ▸ hG12_all) (by omega)
    · exact hkill_C v1 v2 F1 F2 G1 G2 hv1 hv2 hF1_def hF2_def hF1U3 hF2U3 hdisF hF1_2 hF2_2
        hF12_all hG1_def hG2_def hdisG hG12_all h2'

/- Lemma 4C-2: Tuple B (dR=3, kz=5, U4=4, U3=2, V4=1, V3=4) -/
lemma eps1_dR3_B_false (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hkz5 : (F.neighborFinset D.z ∩ D.R).card = 5)
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 2)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 4)
    (hV3_card : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card = 4)
    (hV4_card : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card = 1) : False := by
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4
  change U3.card = 2 at hU3_card; change U4.card = 4 at hU4_card
  change V3.card = 4 at hV3_card; change V4.card = 1 at hV4_card
  have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 := fun u hu hu4 v hv => by
    have hvA := (mem_inter.mp hv).2
    by_cases eq : v = D.z
    · subst eq
      have := D.disj_sum_le7 (mem_filter.mp hu).1 hzV ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hv).1); omega
    · exact hrest v (mem_filter.mp hvA).1 eq
  obtain ⟨u1, u2, E1, E2, H1, H2, hu1, hu2, hE1_def, hE2_def, hE1V3, hE2V3, hdisE, hE1_2, hE2_2, _,
    hH1_def, hH2_def, hdisH, hH1_1, hH1_3, hH2_1, hH2_3, hH12_eq⟩ :=
    D.u4_ge4_split hUp6 hVp6 hnoz U4 rfl (by omega)
  change E1 ⊆ V3 at hE1V3; change E2 ⊆ V3 at hE2V3; change V3.card = 4 → H1 ∪ H2 = U4 at hH12_eq
  have hH12_all : H1 ∪ H2 = U4 := hH12_eq hV3_card
  have hE12_all : E1 ∪ E2 = V3 := eq_of_subset_of_card_le (union_subset hE1V3 hE2V3)
    (by rw [card_union_of_disjoint hdisE, hE1_2, hE2_2, hV3_card])
  obtain ⟨vs, hvs_eq⟩ := card_eq_one.mp hV4_card
  have hvs : vs ∈ V4 := hvs_eq.symm ▸ mem_singleton_self vs
  obtain ⟨hFs2, hS3, hJs, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvs).1 (mem_filter.mp hvs).2.1 (mem_filter.mp hvs).2.2
  have hU3_eq_Nvs : F.neighborFinset vs ∩ D.Uact = U3 := eq_of_subset_of_card_le
    (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJs u hu, hS3]⟩) (by omega)
  have hU3_same : ∀ a ∈ U3, ∀ b ∈ U3, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R := fun a ha b hb => by
    rw [hJs a (hU3_eq_Nvs.symm ▸ ha), hJs b (hU3_eq_Nvs.symm ▸ hb)]
  have hUact_eq : U3 ∪ U4 = D.Uact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1' h2' => by
          have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega),
      hU3_card, hU4_card, hUp6])
  have hVact_eq : V3 ∪ V4 ∪ {D.z} = D.Vact := by
    have d34 : Disjoint V3 V4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2.2; have := (mem_filter.mp h2').2.2; omega
    have d3z : Disjoint V3 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
    have d4z : Disjoint V4 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
    exact eq_of_subset_of_card_le (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (singleton_subset_iff.mpr hzA))
      (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d3z, d4z⟩), card_union_of_disjoint d34,
          hV3_card, hV4_card, card_singleton, hVp6])
  have hH_sum : H1.card + H2.card = 4 := by rw [← card_union_of_disjoint hdisH, hH12_all, hU4_card]
  have hH_parity : ∀ (u0 : Fin 23) (E0 H0 : Finset (Fin 23)),
      u0 ∈ U4 → E0 = F.neighborFinset u0 ∩ D.Vact → E0.card = 2 →
      H0 = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u0 ∩ D.R) →
      (∀ v ∈ E0, F.neighborFinset v ∩ U4 = H0) →
      (H0.card = 1 ∧ ∀ v ∈ E0, U3 ⊆ F.neighborFinset v) ∨ H0.card = 3 := by
    intro u0 E0 H0 hu0 hE0 hE0_2 hH0 hE0U4
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < E0.card)
    have hv0A := (mem_inter.mp (hE0 ▸ hv0)).2
    have hK0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v0 (hE0 ▸ hv0)
    have hsp := D.dUact_eq hUp6 hv0A
    rw [hK0.1, hK0.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu0).2] at hsp
    have hdisU34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun _ h1' h2' => by
      have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
    have hsplit : (F.neighborFinset v0 ∩ D.Uact).card = (F.neighborFinset v0 ∩ U3).card + H0.card := by
      conv_lhs => rw [← hUact_eq, inter_union_distrib_left]
      rw [card_union_of_disjoint (hdisU34.mono inter_subset_right inter_subset_right), hE0U4 v0 hv0]
    have hev : (F.neighborFinset v0 ∩ U3).card = 0 ∨ (F.neighborFinset v0 ∩ U3).card = 2 :=
      D.even_deg_pair_U ((filter_subset _ _).trans (filter_subset _ _)) hU3_card hU3_same (mem_filter.mp hv0A).1
    rcases hev with hzero | htwo
    · right; omega
    · left; refine ⟨by omega, fun v hv u huU3 => ?_⟩
      have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu0).1 (mem_filter.mp hu0).2).2.2.1 v (hE0 ▸ hv)
      have hsame := D.same_K_same_NU (mem_filter.mp (mem_inter.mp (hE0 ▸ hv)).2).1 (mem_filter.mp hv0A).1
        (hKv.2.trans hK0.2.symm)
      have hsub : U3 ⊆ F.neighborFinset v0 ∩ U3 := by
        rw [eq_of_subset_of_card_le inter_subset_right (by omega : U3.card ≤ (F.neighborFinset v0 ∩ U3).card)]
      have hm : u ∈ F.neighborFinset v0 ∩ D.Uact := mem_inter.mpr ⟨(mem_inter.mp (hsub huU3)).1, (mem_filter.mp huU3).1⟩
      rw [← hsame] at hm; exact (mem_inter.mp hm).1
  have hE1_U4 : ∀ v ∈ E1, F.neighborFinset v ∩ U4 = H1 := fun v hv => by
    have hK1 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu1).1 (mem_filter.mp hu1).2).2.2.1 v (hE1_def ▸ hv)
    ext u; simp only [hH1_def, mem_inter, mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨vu, huU4⟩
      have hJu := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_inter.mp (hE1_def ▸ hv)).2).1
        vu.symm (by rw [hK1.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu1).2, (mem_filter.mp huU4).2])).2
      rw [hK1.2, Finset.sdiff_sdiff_eq_self inter_subset_right] at hJu; exact ⟨huU4, hJu⟩
    · rintro ⟨huU4, heq⟩
      have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_filter.mp hu1).1).1 heq
      have hm : v ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ (hE1_def ▸ hv)
      exact ⟨((F.mem_neighborFinset u v).mp (mem_inter.mp hm).1).symm, huU4⟩
  have hE2_U4 : ∀ v ∈ E2, F.neighborFinset v ∩ U4 = H2 := fun v hv => by
    have hK2 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu2).1 (mem_filter.mp hu2).2).2.2.1 v (hE2_def ▸ hv)
    ext u; simp only [hH2_def, mem_inter, mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨vu, huU4⟩
      have hJu := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_inter.mp (hE2_def ▸ hv)).2).1
        vu.symm (by rw [hK2.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu2).2, (mem_filter.mp huU4).2])).2
      rw [hK2.2, Finset.sdiff_sdiff_eq_self inter_subset_right] at hJu; exact ⟨huU4, hJu⟩
    · rintro ⟨huU4, heq⟩
      have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp huU4).1).1 (mem_filter.mp (mem_filter.mp hu2).1).1 heq
      have hm : v ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ (hE2_def ▸ hv)
      exact ⟨((F.mem_neighborFinset u v).mp (mem_inter.mp hm).1).symm, huU4⟩
  have hkill : ∀ (uA uB : Fin 23) (EA EB HA HB : Finset (Fin 23)),
      uA ∈ U4 → uB ∈ U4 → EA = F.neighborFinset uA ∩ D.Vact → EB = F.neighborFinset uB ∩ D.Vact →
      EA.card = 2 → EB.card = 2 → EA ∪ EB = V3 →
      HA = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset uA ∩ D.R) →
      HB = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset uB ∩ D.R) →
      Disjoint HA HB → HA ∪ HB = U4 → HA.card = 3 → HB.card = 1 →
      (∀ v ∈ EB, U3 ⊆ F.neighborFinset v) → False := by
    intro uA uB EA EB HA HB huA huB hEA hEB hEA2 hEB2 hEAB hHA hHB hdisH' hHAB hHA3 hHB1 hEB_U3
    let TA := D.R \ (F.neighborFinset uA ∩ D.R)
    let TB := D.R \ (F.neighborFinset uB ∩ D.R)
    have hTA3 : TA.card = 3 := by dsimp only [TA]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huA).2]
    have hTB3 : TB.card = 3 := by dsimp only [TB]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huB).2]
    obtain ⟨vB0, hvB0⟩ := card_pos.mp (by omega : 0 < EB.card)
    have hKvB0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 vB0 (hEB ▸ hvB0)
    have hdisT : Disjoint TA TB := Finset.disjoint_left.mpr fun x hxA hxB => by
      have hxR := (mem_sdiff.mp hxA).1
      have h0U : (F.neighborFinset x ∩ D.U).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
        have xu := (F.mem_neighborFinset x u).mp (mem_inter.mp hu).1
        have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
          card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩⟩⟩
        rw [← hUact_eq] at huA'
        rcases mem_union.mp huA' with hu3 | hu4
        · exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu3).1).1
            (mem_filter.mp (mem_inter.mp (hEB ▸ hvB0)).2).1).mp ((F.mem_neighborFinset vB0 u).mp (hEB_U3 vB0 hvB0 hu3)).symm)
            (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) (by rw [hKvB0.2]; exact hxB)
        · rw [← hHAB] at hu4
          rcases mem_union.mp hu4 with h1' | h2'
          · rw [hHA] at h1'; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp h1').2 ▸
              mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩)
          · rw [hHB] at h2'; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp h2').2 ▸
              mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩))
      have := D.dU_ge2 hxR; omega
    have hiA : ∀ x ∈ D.R \ TA, ∀ y ∈ D.R \ TA, ¬ F.Adj x y := fun x hx y hy => by
      dsimp only [TA] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
      exact independent_neighbors F D.tf uA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    have hiB : ∀ x ∈ D.R \ TB, ∀ y ∈ D.R \ TB, ¬ F.Adj x y := fun x hx y hy => by
      dsimp only [TB] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
      exact independent_neighbors F D.tf uB x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hTA3 hTB3 hdisT hiA hiB
    -- e(U, TA) >= 8 forces S = TA, so y not in S => d_U(y) = 4, d_V(y) <= 2 (vs, z), deg(y) <= 6 < 7!
    have hTA_ind : ∀ x ∈ TA, ∀ y ∈ TA, ¬ F.Adj x y := by
      obtain ⟨vA0, hvA0⟩ := card_pos.mp (by omega : 0 < EA.card)
      have hKvA0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huA).1 (mem_filter.mp huA).2).2.2.1 vA0 (hEA ▸ hvA0)
      intro x hx y hy
      have hx' : x ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hx
      have hy' : y ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hy
      exact independent_neighbors F D.tf vA0 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
    have hS_eq_TA : D.R \ (F.neighborFinset vs ∩ D.R) = TA := by
      obtain ⟨u30, hu30⟩ := card_pos.mp (by omega : 0 < U3.card)
      have hJ30 := hJs u30 (hU3_eq_Nvs.symm ▸ hu30)
      have hsub : TA ⊆ F.neighborFinset u30 ∩ D.R := by
        by_contra hnot
        have hlt3 : (F.neighborFinset u30 ∩ TA).card ≤ 2 := by
          by_contra! hge3
          have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset u30 ∩ TA ⊆ TA) (by omega)
          exact hnot fun x hx => mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hx)).1, sdiff_subset hx⟩
        have hp := D.pinned_U TA sdiff_subset hTA_ind; rw [hTA3] at hp
        have hU_TA : (∑ x ∈ TA, (F.neighborFinset x ∩ D.U).card) = ∑ u ∈ D.Uact, (F.neighborFinset u ∩ TA).card := by
          rw [sum_flip F TA D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
          have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ TA).card) = 0 :=
            sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
                card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
          omega
        rw [hU_TA, ← hUact_eq, sum_union (Finset.disjoint_left.mpr fun _ h1' h2' => by
          have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega), ← hHAB, sum_union hdisH'] at hp
        have hHA0 : (∑ u ∈ HA, (F.neighborFinset u ∩ TA).card) = 0 := sum_eq_zero fun u hu =>
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
            rw [hHA] at hu; exact (mem_sdiff.mp (mem_inter.mp hx).2).2 ((mem_filter.mp hu).2 ▸
              mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
        have hHB3 : (∑ u ∈ HB, (F.neighborFinset u ∩ TA).card) ≤ 3 := by
          calc _ ≤ ∑ _u ∈ HB, 3 := sum_le_sum fun _ _ => (card_le_card inter_subset_right).trans_eq hTA3
               _ = 3 := by rw [sum_const, smul_eq_mul, hHB1, one_mul]
        have hU3_4 : (∑ u ∈ U3, (F.neighborFinset u ∩ TA).card) ≤ 4 := by
          calc _ ≤ ∑ _u ∈ U3, 2 := sum_le_sum fun u hu => by
                 have hsame : F.neighborFinset u ∩ TA = F.neighborFinset u30 ∩ TA := by
                   ext x; simp only [mem_inter]
                   exact ⟨fun ⟨hux, hxA⟩ => ⟨(mem_inter.mp ((hU3_same u hu u30 hu30) ▸
                       mem_inter.mpr ⟨hux, sdiff_subset hxA⟩)).1, hxA⟩,
                     fun ⟨hux, hxA⟩ => ⟨(mem_inter.mp ((hU3_same u hu u30 hu30).symm ▸
                       mem_inter.mpr ⟨hux, sdiff_subset hxA⟩)).1, hxA⟩⟩
                 rw [hsame]; exact hlt3
               _ = 4 := by rw [sum_const, smul_eq_mul, hU3_card]
        omega
      rw [← hJ30]; exact (eq_of_subset_of_card_le hsub (by rw [hJ30, hS3, hTA3])).symm
    have hy_notAB : y ∉ TA ∧ y ∉ TB := by
      have hm : y ∈ D.R \ (TA ∪ TB) := hy_eq.symm ▸ mem_singleton_self y
      exact ⟨fun h => (mem_sdiff.mp hm).2 (mem_union_left TB h),
        fun h => (mem_sdiff.mp hm).2 (mem_union_right TA h)⟩
    have hyU : (F.neighborFinset y ∩ D.U).card ≤ 4 := by
      have hsub : F.neighborFinset y ∩ D.U ⊆ U4 := fun u hu => by
        have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
        have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
          card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
        rw [← hUact_eq] at huA'
        refine (mem_union.mp huA').resolve_left fun hu3 => ?_
        have hmem : y ∈ F.neighborFinset u ∩ D.R := mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩
        rw [hJs u (hU3_eq_Nvs.symm ▸ hu3), hS_eq_TA] at hmem; exact hy_notAB.1 hmem
      exact (card_le_card hsub).trans_eq hU4_card
    have hyV : (F.neighborFinset y ∩ D.Vp).card ≤ 2 := by
      have hsub : F.neighborFinset y ∩ D.Vp ⊆ V4 ∪ {D.z} := fun v hv => by
        have yv := (F.mem_neighborFinset y v).mp (mem_inter.mp hv).1
        have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
          card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩⟩⟩
        rw [← hVact_eq] at hvA'
        rcases mem_union.mp hvA' with h34 | hz'
        · rcases mem_union.mp h34 with hv3 | hv4
          · exfalso; rw [← hEAB] at hv3
            rcases mem_union.mp hv3 with ha | hb
            · have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huA).1 (mem_filter.mp huA).2).2.2.1 v (hEA ▸ ha)
              exact hy_notAB.1 (by dsimp only [TA]; rw [← hKv.2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩)
            · have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 v (hEB ▸ hb)
              exact hy_notAB.2 (by dsimp only [TB]; rw [← hKv.2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩)
          · exact mem_union_left {D.z} hv4
        · exact mem_union_right V4 hz'
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hV4_card, card_singleton]))
    have hsp_y := D.deg_split y; have hd7_y := (D.hdegR y hyR).2.1 h1; omega
  rcases hH_parity u1 E1 H1 hu1 hE1_def hE1_2 hH1_def hE1_U4 with ⟨h1_1, h1_U3⟩ | h1_3
  · rcases hH_parity u2 E2 H2 hu2 hE2_def hE2_2 hH2_def hE2_U4 with ⟨h2_1, _⟩ | h2_3
    · omega
    · exact hkill u2 u1 E2 E1 H2 H1 hu2 hu1 hE2_def hE1_def hE2_2 hE1_2 (union_comm E2 E1 ▸ hE12_all)
        hH2_def hH1_def hdisH.symm (union_comm H2 H1 ▸ hH12_all) h2_3 h1_1 h1_U3
  · rcases hH_parity u2 E2 H2 hu2 hE2_def hE2_2 hH2_def hE2_U4 with ⟨h2_1, h2_U3⟩ | h2_3
    · exact hkill u1 u2 E1 E2 H1 H2 hu1 hu2 hE1_def hE2_def hE1_2 hE2_2 hE12_all
        hH1_def hH2_def hdisH hH12_all h1_3 h2_1 h2_U3
    · omega

/- Lemma 4C-3: Tuple D (dR=4, kz=2, U5=1, U4=1, U3=4, V4=3, V3=2) -/
lemma eps1_dR4_D_false (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hkz2 : (F.neighborFinset D.z ∩ D.R).card = 2)
    (hU5_z : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 5 → F.neighborFinset u ∩ D.Vact = {D.z})
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 4)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 1)
    (hU5_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 5).card = 1)
    (hV3_card : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card = 2)
    (hV4_card : (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card = 3) : False := by
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let U5 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 5
  let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4
  change U3.card = 4 at hU3_card; change U4.card = 1 at hU4_card; change U5.card = 1 at hU5_card
  change V3.card = 2 at hV3_card; change V4.card = 3 at hV4_card
  have d34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have d35 : Disjoint U3 U5 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have d45 : Disjoint U4 U5 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have hU_part : U3 ∪ U4 ∪ U5 = D.Uact := eq_of_subset_of_card_le
    (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
    (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d35, d45⟩), card_union_of_disjoint d34,
        hU3_card, hU4_card, hU5_card, hUp6])
  have dV34 : Disjoint V3 V4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2.2; have := (mem_filter.mp h2').2.2; omega
  have dV3z : Disjoint V3 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have dV4z : Disjoint V4 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have hV_part : V3 ∪ V4 ∪ {D.z} = D.Vact := eq_of_subset_of_card_le
    (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (singleton_subset_iff.mpr hzA))
    (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), card_union_of_disjoint dV34,
        hV3_card, hV4_card, card_singleton, hVp6])
  obtain ⟨u4, hu4_eq⟩ := card_eq_one.mp hU4_card
  obtain ⟨u5, hu5_eq⟩ := card_eq_one.mp hU5_card
  have hu4 : u4 ∈ U4 := hu4_eq.symm ▸ mem_singleton_self u4
  have hu5 : u5 ∈ U5 := hu5_eq.symm ▸ mem_singleton_self u5
  have hu5z : F.Adj u5 D.z := (F.mem_neighborFinset u5 D.z).mp
    (mem_inter.mp ((hU5_z u5 (mem_filter.mp hu5).1 (mem_filter.mp hu5).2).symm ▸ mem_singleton_self D.z)).1
  have hJu5_eq : F.neighborFinset u5 ∩ D.R = D.R \ (F.neighborFinset D.z ∩ D.R) :=
    (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu5).1).1 hzV hu5z (by rw [(mem_filter.mp hu5).2, hkz2])).2
  obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < V4.card)
  obtain ⟨hF1_2, hS1_3, hJ1, hdich1, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv1).1 (mem_filter.mp hv1).2.1 (mem_filter.mp hv1).2.2
  let F1 := F.neighborFinset v1 ∩ D.Uact
  change F1.card = 2 at hF1_2
  have hF1_U3 : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ1 u hu, hS1_3]⟩
  let G1 := V4.filter fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v1 ∩ D.R
  by_cases hG1_all : G1 = V4
  · -- Case 1: ALL 3 of V4 share F1 (S1)! Then F1 misses V3 ∪ {z}, so every v in V3 sees {u4} ∪ (U3 \ F1)!
    have hF1_noV3z : ∀ u ∈ F1, ∀ v ∈ V3 ∪ {D.z}, ¬ F.Adj u v := fun u hu v hv huv => by
      have hV4_sub : V4 ⊆ F.neighborFinset u ∩ D.Vact := fun w hw => by
        rw [← hG1_all] at hw
        have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).1
          (mem_filter.mp (mem_filter.mp hv1).1).1 (mem_filter.mp hw).2
        have hm : u ∈ F.neighborFinset w ∩ D.Uact := hsame.symm ▸ hu
        exact mem_inter.mpr ⟨(F.mem_neighborFinset u w).mpr ((F.mem_neighborFinset w u).mp (mem_inter.mp hm).1).symm,
          (mem_filter.mp (mem_filter.mp hw).1).1⟩
      have hsp := D.dVact_eq hVp6 (mem_filter.mp (hF1_U3 hu)).1; rw [(mem_filter.mp (hF1_U3 hu)).2] at hsp
      have heq := eq_of_subset_of_card_le hV4_sub (by omega)
      have hvA : v ∈ D.Vact := by
        rcases mem_union.mp hv with hv3 | hvz
        · exact (mem_filter.mp hv3).1
        · rw [mem_singleton.mp hvz]; exact hzA
      have hvV4 : v ∈ V4 := heq ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u v).mpr huv, hvA⟩
      rcases mem_union.mp hv with hv3 | hvz
      · exact Finset.disjoint_left.mp dV34 hv3 hvV4
      · exact Finset.disjoint_left.mp dV4z hvV4 hvz
    have hV3_all : ∀ v ∈ V3, F.neighborFinset v ∩ D.Uact = insert u4 (U3 \ F1) := fun v hv => by
      have hsub : F.neighborFinset v ∩ D.Uact ⊆ insert u4 (U3 \ F1) := fun u hu => by
        have huA := (mem_inter.mp hu).2
        have hvu := (F.mem_neighborFinset v u).mp (mem_inter.mp hu).1
        rw [← hU_part] at huA
        rcases mem_union.mp huA with h34 | h5'
        · rcases mem_union.mp h34 with hu3 | hu4'
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hu3, fun huF => hF1_noV3z u huF v (mem_union_left {D.z} hv) hvu.symm⟩)
          · rw [hu4_eq] at hu4'; exact mem_insert.mpr (Or.inl (mem_singleton.mp hu4'))
        · exfalso
          have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp h5').1).1 (mem_filter.mp (mem_filter.mp hv).1).1 hvu.symm
          have := (mem_filter.mp h5').2; have := (mem_filter.mp hv).2.2; omega
      have hsp := D.dUact_eq hUp6 (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2] at hsp
      have hu4_not : u4 ∉ U3 \ F1 := fun h => Finset.disjoint_left.mp d34 (mem_sdiff.mp h).1 hu4
      exact eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hu4_not, card_sdiff_of_subset hF1_U3, hU3_card, hF1_2]; omega)
    -- Thus u4 sees BOTH of V3 (so u4 misses z!), and z sees {u5} ∪ (U3 \ F1)!
    have hu4_N : F.neighborFinset u4 ∩ D.Vact = V3 := by
      have hsub : V3 ⊆ F.neighborFinset u4 ∩ D.Vact := fun v hv =>
        mem_inter.mpr ⟨(F.mem_neighborFinset u4 v).mpr
          ((F.mem_neighborFinset v u4).mp (mem_inter.mp ((hV3_all v hv).symm ▸ mem_insert_self u4 _)).1).symm,
          (mem_filter.mp hv).1⟩
      have hsp := D.dVact_eq hVp6 (mem_filter.mp hu4).1; rw [(mem_filter.mp hu4).2] at hsp
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    have hu4_not_z : ¬ F.Adj u4 D.z := fun h => by
      have hm : D.z ∈ V3 := hu4_N ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u4 D.z).mpr h, hzA⟩
      have := (mem_filter.mp hm).2.1; omega
    have hz_N : F.neighborFinset D.z ∩ D.Uact = insert u5 (U3 \ F1) := by
      have hsub : F.neighborFinset D.z ∩ D.Uact ⊆ insert u5 (U3 \ F1) := fun u hu => by
        have huA := (mem_inter.mp hu).2
        have hzu := (F.mem_neighborFinset D.z u).mp (mem_inter.mp hu).1
        rw [← hU_part] at huA
        rcases mem_union.mp huA with h34 | h5'
        · rcases mem_union.mp h34 with hu3 | hu4'
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hu3, fun huF => hF1_noV3z u huF D.z (mem_union_right V3 (mem_singleton_self D.z)) hzu.symm⟩)
          · rw [hu4_eq] at hu4'; exact (hu4_not_z (mem_singleton.mp hu4' ▸ hzu.symm)).elim
        · rw [hu5_eq] at h5'; exact mem_insert.mpr (Or.inl (mem_singleton.mp h5'))
      have hsp := D.dUact_eq hUp6 hzA; rw [hz7, hkz2] at hsp
      have hu5_not : u5 ∉ U3 \ F1 := fun h => Finset.disjoint_left.mp d35 (mem_sdiff.mp h).1 hu5
      exact eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hu5_not, card_sdiff_of_subset hF1_U3, hU3_card, hF1_2]; omega)
    -- Every u in U3 \ F1 sees V3 (K = T := R \ J(u4)) AND z (K(z)), so J(u) ⊆ R \ (T ∪ K(z))!
    -- Since u4 !~ z, K(z) ∩ J(u4) ≠ ∅, so |T ∪ K(z)| >= 4; since |J(u)| = 3, |T ∪ K(z)| = 4 and J(u) = S2 := R \ (T ∪ K(z))!
    let T := D.R \ (F.neighborFinset u4 ∩ D.R)
    have hV3_K : ∀ v ∈ V3, F.neighborFinset v ∩ D.R = T := fun v hv =>
      (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp hv).1).1
        ((F.mem_neighborFinset u4 v).mp (mem_inter.mp (hu4_N.symm ▸ hv)).1)
        (by rw [(mem_filter.mp hu4).2, (mem_filter.mp hv).2.2])).1
    have hT3 : T.card = 3 := by dsimp only [T]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hu4).2]
    have hTKz_ge4 : 4 ≤ (T ∪ (F.neighborFinset D.z ∩ D.R)).card := by
      have hne : ((F.neighborFinset u4 ∩ D.R) ∩ (F.neighborFinset D.z ∩ D.R)).Nonempty :=
        not_disjoint_iff_nonempty_inter.mp fun hdis =>
          hu4_not_z ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu4).1).1 hzV).mpr hdis)
      obtain ⟨w, hw⟩ := hne
      have hw_notT : w ∉ T := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hw).1
      have hsub : insert w T ⊆ T ∪ (F.neighborFinset D.z ∩ D.R) :=
        insert_subset (mem_union_right T (mem_inter.mp hw).2) subset_union_left
      have hc := card_le_card hsub; rw [card_insert_of_notMem hw_notT, hT3] at hc; exact hc
    let S2 := D.R \ (T ∪ (F.neighborFinset D.z ∩ D.R))
    have hS2_sub : ∀ u ∈ U3 \ F1, F.neighborFinset u ∩ D.R = S2 := fun u hu => by
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < V3.card)
      have huv0 : F.Adj u v0 := ((F.mem_neighborFinset v0 u).mp (mem_inter.mp ((hV3_all v0 hv0).symm ▸ mem_insert_of_mem hu)).1).symm
      have huz : F.Adj u D.z := ((F.mem_neighborFinset D.z u).mp (mem_inter.mp (hz_N.symm ▸ mem_insert_of_mem hu)).1).symm
      have hsub : F.neighborFinset u ∩ D.R ⊆ S2 := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hU => by
        rcases mem_union.mp hU with hxT | hxKz
        · exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hu).1).1).1
            (mem_filter.mp (mem_filter.mp hv0).1).1).mp huv0) hx ((hV3_K v0 hv0).symm ▸ hxT)
        · exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hu).1).1).1 hzV).mp huz) hx hxKz⟩
      have hS2_le3 : S2.card ≤ 3 := by
        have hTsub : T ⊆ D.R := sdiff_subset
        dsimp only [S2]; rw [card_sdiff_of_subset (union_subset hTsub inter_subset_right), D.hR]; omega
      exact eq_of_subset_of_card_le hsub (by rw [(mem_filter.mp (mem_sdiff.mp hu).1).2]; omega)
    obtain ⟨u20, hu20⟩ := card_pos.mp (by rw [card_sdiff_of_subset hF1_U3, hU3_card, hF1_2]; decide : 0 < (U3 \ F1).card)
    have hS2_3 : S2.card = 3 := by rw [← hS2_sub u20 hu20, (mem_filter.mp (mem_sdiff.mp hu20).1).2]
    let S1 := D.R \ (F.neighborFinset v1 ∩ D.R)
    change S1.card = 3 at hS1_3
    have hdisS : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have hxR := (mem_sdiff.mp hx1).1
      have h0V : (F.neighborFinset x ∩ D.Vp).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have xv := (F.mem_neighborFinset x v).mp (mem_inter.mp hv).1
        have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
          card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩⟩⟩
        rw [← hV_part] at hvA'
        rcases mem_union.mp hvA' with h34 | hvz
        · rcases mem_union.mp h34 with hv3 | hv4
          · exact (mem_sdiff.mp hx2).2 (mem_union_left _ (by rw [← hV3_K v hv3]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩))
          · rw [← hG1_all] at hv4
            exact (mem_sdiff.mp hx1).2 ((mem_filter.mp hv4).2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
        · rw [mem_singleton.mp hvz] at xv
          exact (mem_sdiff.mp hx2).2 (mem_union_right _ (mem_inter.mpr ⟨(F.mem_neighborFinset D.z x).mpr xv.symm, hxR⟩)))
      have := D.dV_ge2 hxR; omega
    have hy_card : (D.R \ (S1 ∪ S2)).card = 1 := by
      rw [card_sdiff_of_subset (union_subset sdiff_subset sdiff_subset), card_union_of_disjoint hdisS, D.hR, hS1_3, hS2_3]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hy_card
    have hy_mem : y ∈ D.R \ (S1 ∪ S2) := hy_eq.symm ▸ mem_singleton_self y
    have hyR : y ∈ D.R := (mem_sdiff.mp hy_mem).1
    have hy_not1 : y ∉ S1 := fun h => (mem_sdiff.mp hy_mem).2 (mem_union_left S2 h)
    have hy_not2 : y ∉ S2 := fun h => (mem_sdiff.mp hy_mem).2 (mem_union_right S1 h)
    -- y is NOT in S1 (F1) and NOT in S2 (U3 \ F1), so ONLY u4 and u5 hit y => y in J(u4) and y in J(u5) => y not in T ∪ K(z) => y in S2!
    have hy_U : F.neighborFinset y ∩ D.U = {u4, u5} := by
      have hsub : F.neighborFinset y ∩ D.U ⊆ {u4, u5} := fun u hu => by
        have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
        have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
          card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
        rw [← hU_part] at huA'
        rcases mem_union.mp huA' with h34 | h5'
        · rcases mem_union.mp h34 with hu3 | hu4'
          · exfalso
            by_cases huF1 : u ∈ F1
            · exact hy_not1 (by dsimp only [S1]; rw [← hJ1 u huF1]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
            · exact hy_not2 ((hS2_sub u (mem_sdiff.mpr ⟨hu3, huF1⟩)) ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
          · rw [hu4_eq] at hu4'; exact mem_insert.mpr (Or.inl (mem_singleton.mp hu4'))
        · rw [hu5_eq] at h5'; exact mem_insert_of_mem h5'
      have hne : u4 ≠ u5 := fun eq => by rw [eq] at hu4; have := (mem_filter.mp hu4).2; have := (mem_filter.mp hu5).2; omega
      exact eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact D.dU_ge2 hyR)
    have hy_u4 : y ∈ F.neighborFinset u4 ∩ D.R := mem_inter.mpr
      ⟨(F.mem_neighborFinset u4 y).mpr ((F.mem_neighborFinset y u4).mp (mem_inter.mp (hy_U.symm ▸ mem_insert_self u4 {u5})).1).symm, hyR⟩
    have hy_u5 : y ∈ F.neighborFinset u5 ∩ D.R := mem_inter.mpr
      ⟨(F.mem_neighborFinset u5 y).mpr ((F.mem_neighborFinset y u5).mp (mem_inter.mp (hy_U.symm ▸ mem_insert_of_mem (mem_singleton_self u5))).1).symm, hyR⟩
    rw [hJu5_eq] at hy_u5
    exact hy_not2 (mem_sdiff.mpr ⟨hyR, fun h => (mem_union.mp h).elim (fun hT => (mem_sdiff.mp hT).2 hy_u4) (mem_sdiff.mp hy_u5).2⟩)
  · -- Case 2: V4 splits into 2 classes G1 (F1, S1) and G2 (F2, S2) with U3 = F1 ⊔ F2!
    have hrem_pos : 0 < (V4 \ G1).card := by
      have hG1sub : G1 ⊆ V4 := filter_subset _ _
      by_contra! h0; have heq := eq_of_subset_of_card_le hG1sub (by
        have := card_sdiff_of_subset hG1sub; have := card_le_card hG1sub; omega)
      exact hG1_all heq
    obtain ⟨v2, hv2s⟩ := card_pos.mp hrem_pos
    have hv2 := (mem_sdiff.mp hv2s).1
    have hv2_ne : F.neighborFinset v2 ∩ D.R ≠ F.neighborFinset v1 ∩ D.R := fun eq =>
      (mem_sdiff.mp hv2s).2 (mem_filter.mpr ⟨hv2, eq⟩)
    obtain ⟨hF2_2, hS2_3, hJ2, hdich2, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv2).1 (mem_filter.mp hv2).2.1 (mem_filter.mp hv2).2.2
    let F2 := F.neighborFinset v2 ∩ D.Uact
    change F2.card = 2 at hF2_2
    have hdisF : Disjoint F1 F2 := ((hdich1 v2 (mem_filter.mp hv2).1 (mem_filter.mp hv2).2.1 (mem_filter.mp hv2).2.2).resolve_left
      fun h => hv2_ne h.2).symm
    have hF2_U3 : F2 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ2 u hu, hS2_3]⟩
    have hF12_all : F1 ∪ F2 = U3 := eq_of_subset_of_card_le (union_subset hF1_U3 hF2_U3)
      (by rw [card_union_of_disjoint hdisF, hF1_2, hF2_2, hU3_card])
    let G2 := V4.filter fun v => F.neighborFinset v ∩ D.R = F.neighborFinset v2 ∩ D.R
    have hdisG : Disjoint G1 G2 := Finset.disjoint_left.mpr fun w h1' h2' =>
      hv2_ne ((mem_filter.mp h2').2.symm.trans (mem_filter.mp h1').2)
    have hG12_all : G1 ∪ G2 = V4 := by
      ext v; simp only [G1, G2, mem_union, mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
      obtain ⟨hFv2, _, hJv, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset v ∩ D.Uact).card)
      have huU3 : u ∈ U3 := mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJv u hu, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hv).2.2]⟩
      rw [← hF12_all] at huU3
      rcases mem_union.mp huU3 with hu1 | hu2
      · left; exact ⟨hv, ((hdich1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2).resolve_right
          fun hd => Finset.disjoint_left.mp hd hu hu1).2⟩
      · right; exact ⟨hv, ((hdich2 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2).resolve_right
          fun hd => Finset.disjoint_left.mp hd hu hu2).2⟩
    have hF1_same : ∀ a ∈ F1, ∀ b ∈ F1, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R :=
      fun a ha b hb => (hJ1 a ha).trans (hJ1 b hb).symm
    have hF2_same : ∀ a ∈ F2, ∀ b ∈ F2, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R :=
      fun a ha b hb => (hJ2 a ha).trans (hJ2 b hb).symm
    have hz_F1 : (F.neighborFinset D.z ∩ F1).card = 0 ∨ (F.neighborFinset D.z ∩ F1).card = 2 :=
      D.even_deg_pair_U (hF1_U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hF1_2 hF1_same hzV
    have hz_F2 : (F.neighborFinset D.z ∩ F2).card = 0 ∨ (F.neighborFinset D.z ∩ F2).card = 2 :=
      D.even_deg_pair_U (hF2_U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hF2_2 hF2_same hzV
    -- Check z's neighbors in Uact (count = 3): u5 (1) + U4 (0 or 1) + F1 (0 or 2) + F2 (0 or 2) => u4 !~ z!
    have hz_split : (F.neighborFinset D.z ∩ D.Uact).card =
        (F.neighborFinset D.z ∩ F1).card + (F.neighborFinset D.z ∩ F2).card +
        (F.neighborFinset D.z ∩ U4).card + 1 := by
      conv_lhs => rw [← hU_part, ← hF12_all, inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨(d35.mono_left hF1_U3).mono inter_subset_right inter_subset_right,
             (d35.mono_left hF2_U3).mono inter_subset_right inter_subset_right⟩,
            d45.mono inter_subset_right inter_subset_right⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨(d34.mono_left hF1_U3).mono inter_subset_right inter_subset_right,
          (d34.mono_left hF2_U3).mono inter_subset_right inter_subset_right⟩),
        card_union_of_disjoint (hdisF.mono inter_subset_right inter_subset_right),
        hu5_eq, inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset D.z u5).mpr hu5z.symm)), card_singleton]
    have hspz := D.dUact_eq hUp6 hzA; rw [hz7, hkz2] at hspz
    have hz_U4_le1 : (F.neighborFinset D.z ∩ U4).card ≤ 1 := (card_le_card inter_subset_right).trans_eq hU4_card
    have hz_U4_0 : (F.neighborFinset D.z ∩ U4).card = 0 := by omega
    -- Thus u4 misses z and misses V4, so u4 sees ALL of V3 (size 2)!
    have hu4_N : F.neighborFinset u4 ∩ D.Vact = V3 := by
      have hsub : F.neighborFinset u4 ∩ D.Vact ⊆ V3 := fun v hv => by
        have hvA := (mem_inter.mp hv).2
        have huv := (F.mem_neighborFinset u4 v).mp (mem_inter.mp hv).1
        rw [← hV_part] at hvA
        rcases mem_union.mp hvA with h34 | hvz
        · refine (mem_union.mp h34).resolve_right fun hv4 => ?_
          have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp hv4).1).1 huv
          have := (mem_filter.mp hu4).2; have := (mem_filter.mp hv4).2.2; omega
        · exfalso; rw [mem_singleton.mp hvz] at huv
          have := card_pos.mpr ⟨u4, mem_inter.mpr ⟨(F.mem_neighborFinset D.z u4).mpr huv.symm, hu4⟩⟩; omega
      have hsp := D.dVact_eq hVp6 (mem_filter.mp hu4).1; rw [(mem_filter.mp hu4).2] at hsp
      exact eq_of_subset_of_card_le hsub (by omega)
    let T := D.R \ (F.neighborFinset u4 ∩ D.R)
    have hV3_K : ∀ v ∈ V3, F.neighborFinset v ∩ D.R = T := fun v hv =>
      (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp hv).1).1
        ((F.mem_neighborFinset u4 v).mp (mem_inter.mp (hu4_N.symm ▸ hv)).1)
        (by rw [(mem_filter.mp hu4).2, (mem_filter.mp hv).2.2])).1
    -- Pick v0 in V3: sees u4 (1), misses u5 (0), so sees 2 of U3 = F1 ⊔ F2 (either F1 or F2);
    -- meanwhile z sees 2 of U3 (either F1 or F2)!
    -- Actually, whichever of F1, F2 sees G_i of size 1 needs 2 in V3 ∪ {z}, and whichever sees G_j of size 2 needs 1 in V3 ∪ {z} (must be z, NOT V3 since V3 has identical K = T!)!
    have hG_sum : G1.card + G2.card = 3 := by rw [← card_union_of_disjoint hdisG, hG12_all, hV4_card]
    have hG1_pos : 1 ≤ G1.card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨hv1, rfl⟩⟩
    have hG2_pos : 1 ≤ G2.card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨hv2, rfl⟩⟩
    have hkill_D : ∀ (vA vB : Fin 23) (FA FB GA GB : Finset (Fin 23)),
        vA ∈ V4 → vB ∈ V4 → FA = F.neighborFinset vA ∩ D.Uact → FB = F.neighborFinset vB ∩ D.Uact →
        FA ⊆ U3 → FB ⊆ U3 → Disjoint FA FB → FA.card = 2 → FB.card = 2 → FA ∪ FB = U3 →
        GA = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset vA ∩ D.R) →
        GB = V4.filter (fun v => F.neighborFinset v ∩ D.R = F.neighborFinset vB ∩ D.R) →
        GA ∪ GB = V4 → GA.card = 1 → GB.card = 2 → False := by
      intro vA vB FA FB GA GB hvA hvB hFA hFB hFAU hFBU hdisF' hFA2 hFB2 hFAB hGA hGB hGAB hGA1 hGB2
      let SA := D.R \ (F.neighborFinset vA ∩ D.R)
      let SB := D.R \ (F.neighborFinset vB ∩ D.R)
      have hSA3 : SA.card = 3 := by dsimp only [SA]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hvA).2.2]
      have hSB3 : SB.card = 3 := by dsimp only [SB]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp hvB).2.2]
      have hJA := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvA).1 (mem_filter.mp hvA).2.1 (mem_filter.mp hvA).2.2).2.2.1
      have hJB := (D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvB).1 (mem_filter.mp hvB).2.1 (mem_filter.mp hvB).2.2).2.2.1
      -- Pick uB in FB: sees GB (2), misses GA (0), so sees 1 in V3 ∪ {z}; V3 has identical K = T (0 or 2), so uB sees z (and misses V3)!
      obtain ⟨uB, huB⟩ := card_pos.mp (by omega : 0 < FB.card)
      have huB_V4 : F.neighborFinset uB ∩ V4 = GB := by
        ext v; simp only [hGB, mem_inter, mem_filter, mem_neighborFinset]
        constructor
        · rintro ⟨uv, hv4⟩
          rw [← hGAB] at hv4
          rcases mem_union.mp hv4 with hga | hgb
          · exfalso; rw [hGA] at hga
            have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp (mem_filter.mp hga).1).1).1
              (mem_filter.mp (mem_filter.mp hvA).1).1 (mem_filter.mp hga).2
            have hm : uB ∈ FA := hFA.symm ▸ (hsame ▸ mem_inter.mpr ⟨(F.mem_neighborFinset v uB).mpr uv.symm, (mem_filter.mp (hFBU huB)).1⟩)
            exact Finset.disjoint_left.mp hdisF' hm huB
          · rw [hGB] at hgb; exact mem_filter.mp hgb
        · rintro ⟨hv4, heq⟩
          have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp hv4).1).1 (mem_filter.mp (mem_filter.mp hvB).1).1 heq
          have hm : uB ∈ F.neighborFinset v ∩ D.Uact := hsame.symm ▸ (hFB ▸ huB)
          exact ⟨((F.mem_neighborFinset v uB).mp (mem_inter.mp hm).1).symm, hv4⟩
      have hspB := D.dVact_eq hVp6 (mem_filter.mp (hFBU huB)).1; rw [(mem_filter.mp (hFBU huB)).2] at hspB
      have huB_split : (F.neighborFinset uB ∩ D.Vact).card =
          (F.neighborFinset uB ∩ V3).card + GB.card + (F.neighborFinset uB ∩ {D.z}).card := by
        conv_lhs => rw [← hV_part, inter_union_distrib_left, inter_union_distrib_left]
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z.mono inter_subset_right inter_subset_right,
            dV4z.mono inter_subset_right inter_subset_right⟩),
          card_union_of_disjoint (dV34.mono inter_subset_right inter_subset_right), huB_V4]
      have hevB : (F.neighborFinset uB ∩ V3).card = 0 ∨ (F.neighborFinset uB ∩ V3).card = 2 :=
        D.even_deg_pair_V ((filter_subset _ _).trans (filter_subset _ _)) hV3_card
          (fun a ha b hb => (hV3_K a ha).trans (hV3_K b hb).symm) (mem_filter.mp (mem_filter.mp (hFBU huB)).1).1
      have huB_z : F.Adj uB D.z := by
        have h1' : (F.neighborFinset uB ∩ {D.z}).card = 1 := by
          have := (card_le_card (inter_subset_right : F.neighborFinset uB ∩ {D.z} ⊆ {D.z})).trans_eq (card_singleton D.z)
          omega
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset uB ∩ {D.z}).card)
        rw [mem_singleton.mp (mem_inter.mp hw).2] at hw
        exact (F.mem_neighborFinset uB D.z).mp (mem_inter.mp hw).1
      have hSB_dis_Kz : Disjoint SB (F.neighborFinset D.z ∩ D.R) := by
        dsimp only [SB]; rw [← hJB uB (hFB ▸ huB)]
        exact (D.adj_disj_R (mem_filter.mp (mem_filter.mp (hFBU huB)).1).1 hzV).mp huB_z
      -- Meanwhile pick uA in FA: sees GA (1), misses GB (0), so sees 2 in V3 ∪ {z}!
      -- Since z ALREADY sees u5 (1) + FB (2) = 3, z misses FA! So uA sees V3 (K = T)!
      have hz_FB : FB ⊆ F.neighborFinset D.z := fun u hu => by
        have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp (hFBU hu)).1).1
          (mem_filter.mp (mem_filter.mp (hFBU huB)).1).1 ((hJB u (hFB ▸ hu)).trans (hJB uB (hFB ▸ huB)).symm)
        have hm : D.z ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ mem_inter.mpr ⟨(F.mem_neighborFinset uB D.z).mpr huB_z, hzA⟩
        exact (F.mem_neighborFinset D.z u).mpr ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hm).1).symm
      obtain ⟨uA, huA⟩ := card_pos.mp (by omega : 0 < FA.card)
      have huA_notz : ¬ F.Adj uA D.z := fun h => by
        have hsub : insert u5 (insert uA FB) ⊆ F.neighborFinset D.z ∩ D.Uact :=
          insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset D.z u5).mpr hu5z.symm, (mem_filter.mp hu5).1⟩)
            (insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset D.z uA).mpr h.symm, (mem_filter.mp (hFAU huA)).1⟩)
              (fun u hu => mem_inter.mpr ⟨hz_FB hu, (mem_filter.mp (hFBU hu)).1⟩))
        have huA_notFB : uA ∉ FB := fun hm => Finset.disjoint_left.mp hdisF' huA hm
        have hu5_not : u5 ∉ insert uA FB := fun hm => by
          rcases mem_insert.mp hm with rfl | hb
          · exact Finset.disjoint_left.mp d35 (hFAU huA) hu5
          · exact Finset.disjoint_left.mp d35 (hFBU hb) hu5
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hu5_not, card_insert_of_notMem huA_notFB, hFB2] at hc; omega
      have huA_V4 : F.neighborFinset uA ∩ V4 = GA := by
        ext v; simp only [hGA, mem_inter, mem_filter, mem_neighborFinset]
        constructor
        · rintro ⟨uv, hv4⟩
          rw [← hGAB] at hv4
          rcases mem_union.mp hv4 with hga | hgb
          · rw [hGA] at hga; exact mem_filter.mp hga
          · exfalso; rw [hGB] at hgb
            have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp (mem_filter.mp hgb).1).1).1
              (mem_filter.mp (mem_filter.mp hvB).1).1 (mem_filter.mp hgb).2
            have hm : uA ∈ FB := hFB.symm ▸ (hsame ▸ mem_inter.mpr ⟨(F.mem_neighborFinset v uA).mpr uv.symm, (mem_filter.mp (hFAU huA)).1⟩)
            exact Finset.disjoint_left.mp hdisF' huA hm
        · rintro ⟨hv4, heq⟩
          have hsame := D.same_K_same_NU (mem_filter.mp (mem_filter.mp hv4).1).1 (mem_filter.mp (mem_filter.mp hvA).1).1 heq
          have hm : uA ∈ F.neighborFinset v ∩ D.Uact := hsame.symm ▸ (hFA ▸ huA)
          exact ⟨((F.mem_neighborFinset v uA).mp (mem_inter.mp hm).1).symm, hv4⟩
      have hspA := D.dVact_eq hVp6 (mem_filter.mp (hFAU huA)).1; rw [(mem_filter.mp (hFAU huA)).2] at hspA
      have huA_V3_pos : 0 < (F.neighborFinset uA ∩ V3).card := by
        have hsp : (F.neighborFinset uA ∩ D.Vact).card =
            (F.neighborFinset uA ∩ V3).card + GA.card + (F.neighborFinset uA ∩ {D.z}).card := by
          conv_lhs => rw [← hV_part, inter_union_distrib_left, inter_union_distrib_left]
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z.mono inter_subset_right inter_subset_right,
              dV4z.mono inter_subset_right inter_subset_right⟩),
            card_union_of_disjoint (dV34.mono inter_subset_right inter_subset_right), huA_V4]
        have h0z : (F.neighborFinset uA ∩ {D.z}).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw =>
          huA_notz (mem_singleton.mp (mem_inter.mp hw).2 ▸ (F.mem_neighborFinset uA w).mp (mem_inter.mp hw).1))
        omega
      obtain ⟨v0, hv0⟩ := card_pos.mp huA_V3_pos
      have hSA_dis_T : Disjoint SA T := by
        dsimp only [SA]; rw [← hJA uA (hFA ▸ huA), ← hV3_K v0 (mem_inter.mp hv0).2]
        exact (D.adj_disj_R (mem_filter.mp (mem_filter.mp (hFAU huA)).1).1
          (mem_filter.mp (mem_filter.mp (mem_inter.mp hv0).2).1).1).mp ((F.mem_neighborFinset uA v0).mp (mem_inter.mp hv0).1)
      have hdisS : Disjoint SA SB := Finset.disjoint_left.mpr fun x hxA hxB => by
        have hxR := (mem_sdiff.mp hxA).1
        have h0V : (F.neighborFinset x ∩ D.Vp).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have xv := (F.mem_neighborFinset x v).mp (mem_inter.mp hv).1
          have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
            card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩⟩⟩
          rw [← hV_part] at hvA'
          rcases mem_union.mp hvA' with h34 | hvz
          · rcases mem_union.mp h34 with hv3 | hv4
            · exact Finset.disjoint_left.mp hSA_dis_T hxA (by rw [← hV3_K v hv3]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
            · rw [← hGAB] at hv4
              rcases mem_union.mp hv4 with hga | hgb
              · rw [hGA] at hga; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp hga).2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
              · rw [hGB] at hgb; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp hgb).2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, hxR⟩)
          · rw [mem_singleton.mp hvz] at xv
            exact Finset.disjoint_left.mp hSB_dis_Kz hxB (mem_inter.mpr ⟨(F.mem_neighborFinset D.z x).mpr xv.symm, hxR⟩))
        have := D.dV_ge2 hxR; omega
      have hiA : ∀ x ∈ D.R \ SA, ∀ y ∈ D.R \ SA, ¬ F.Adj x y := fun x hx y hy => by
        dsimp only [SA] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
        exact independent_neighbors F D.tf vA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      have hiB : ∀ x ∈ D.R \ SB, ∀ y ∈ D.R \ SB, ¬ F.Adj x y := fun x hx y hy => by
        dsimp only [SB] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
        exact independent_neighbors F D.tf vB x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hSA3 hSB3 hdisS hiA hiB
      have hy_notAB : y ∉ SA ∧ y ∉ SB := by
        have hm : y ∈ D.R \ (SA ∪ SB) := hy_eq.symm ▸ mem_singleton_self y
        exact ⟨fun h => (mem_sdiff.mp hm).2 (mem_union_left SB h),
          fun h => (mem_sdiff.mp hm).2 (mem_union_right SA h)⟩
      -- y is ONLY hit by u4 and u5 in U => y in J(u4) and y in J(u5) => y not in T (V3) and y not in K(z) => d_V(y) <= 3, deg(y) <= 5 < 7!
      have hy_U : F.neighborFinset y ∩ D.U = {u4, u5} := by
        have hsub : F.neighborFinset y ∩ D.U ⊆ {u4, u5} := fun u hu => by
          have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
          have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
            card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
          rw [← hU_part] at huA'
          rcases mem_union.mp huA' with h34 | h5'
          · rcases mem_union.mp h34 with hu3 | hu4'
            · exfalso; rw [← hFAB] at hu3
              rcases mem_union.mp hu3 with ha | hb
              · exact hy_notAB.1 (by dsimp only [SA]; rw [← hJA u (hFA ▸ ha)]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
              · exact hy_notAB.2 (by dsimp only [SB]; rw [← hJB u (hFB ▸ hb)]; exact mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩)
            · rw [hu4_eq] at hu4'; exact mem_insert.mpr (Or.inl (mem_singleton.mp hu4'))
          · rw [hu5_eq] at h5'; exact mem_insert_of_mem h5'
        have hne : u4 ≠ u5 := fun eq => by rw [eq] at hu4; have := (mem_filter.mp hu4).2; have := (mem_filter.mp hu5).2; omega
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact D.dU_ge2 hyR)
      have hy_u4 : y ∈ F.neighborFinset u4 ∩ D.R := mem_inter.mpr
        ⟨(F.mem_neighborFinset u4 y).mpr ((F.mem_neighborFinset y u4).mp (mem_inter.mp (hy_U.symm ▸ mem_insert_self u4 {u5})).1).symm, hyR⟩
      have hy_u5 : y ∈ F.neighborFinset u5 ∩ D.R := mem_inter.mpr
        ⟨(F.mem_neighborFinset u5 y).mpr ((F.mem_neighborFinset y u5).mp (mem_inter.mp (hy_U.symm ▸ mem_insert_of_mem (mem_singleton_self u5))).1).symm, hyR⟩
      rw [hJu5_eq] at hy_u5
      have hy_V : (F.neighborFinset y ∩ D.Vp).card ≤ 3 := by
        have hsub : F.neighborFinset y ∩ D.Vp ⊆ V4 := fun v hv => by
          have yv := (F.mem_neighborFinset y v).mp (mem_inter.mp hv).1
          have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
            card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩⟩⟩
          rw [← hV_part] at hvA'
          rcases mem_union.mp hvA' with h34 | hvz
          · refine (mem_union.mp h34).resolve_left fun hv3 => ?_
            have hyT : y ∈ T := by rw [← hV3_K v hv3]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩
            exact (mem_sdiff.mp hyT).2 hy_u4
          · exfalso; rw [mem_singleton.mp hvz] at yv
            exact (mem_sdiff.mp hy_u5).2 (mem_inter.mpr ⟨(F.mem_neighborFinset D.z y).mpr yv.symm, hyR⟩)
        exact (card_le_card hsub).trans_eq hV4_card
      have hsp_y := D.deg_split y; have hd7_y := (D.hdegR y hyR).2.1 h1
      have hne : u4 ≠ u5 := fun eq => by rw [eq] at hu4; have := (mem_filter.mp hu4).2; have := (mem_filter.mp hu5).2; omega
      rw [hy_U, card_pair hne] at hsp_y; omega
    rcases show (G1.card = 1 ∧ G2.card = 2) ∨ (G1.card = 2 ∧ G2.card = 1) by omega with ⟨h1', h2'⟩ | ⟨h2', h1'⟩
    · exact hkill_D v1 v2 F1 F2 G1 G2 hv1 hv2 rfl rfl hF1_U3 hF2_U3 hdisF hF1_2 hF2_2 hF12_all rfl rfl hG12_all h1' h2'
    · exact hkill_D v2 v1 F2 F1 G2 G1 hv2 hv1 rfl rfl hF2_U3 hF1_U3 hdisF.symm hF2_2 hF1_2 (union_comm F2 F1 ▸ hF12_all)
        rfl rfl (union_comm G2 G1 ▸ hG12_all) h1' h2'

/- Lemma 4C-4: Tuples #6 (kz=2, U4=3, U3=3, V4=3, V3=2) and #7 (kz=3, U4=3, U3=3, V4=2, V3=3) -/
lemma eps1_dR4_67_false (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 3)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 3)
    (hcases : ((F.neighborFinset D.z ∩ D.R).card = 2 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card = 2 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card = 3) ∨
      ((F.neighborFinset D.z ∩ D.R).card = 3 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card = 3 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card = 2)) : False := by
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4
  change U3.card = 3 at hU3_card; change U4.card = 3 at hU4_card
  have dU34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have hU_part : U3 ∪ U4 = D.Uact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint dU34, hU3_card, hU4_card, hUp6])
  have dV34 : Disjoint V3 V4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2.2; have := (mem_filter.mp h2').2.2; omega
  have dV3z : Disjoint V3 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have dV4z : Disjoint V4 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  rcases hcases with ⟨hkz2, hV3_2, hV4_3⟩ | ⟨hkz3, hV3_3, hV4_2⟩
  · -- #6: kz = 2, V3 = 2, V4 = 3! All 3 of V4 share F1 ⊆ U3 (size 2), so F1 misses V3 ∪ {z}!
    change V3.card = 2 at hV3_2; change V4.card = 3 at hV4_3
    have hV_part : V3 ∪ V4 ∪ {D.z} = D.Vact := eq_of_subset_of_card_le
      (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (singleton_subset_iff.mpr hzA))
      (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), card_union_of_disjoint dV34,
          hV3_2, hV4_3, card_singleton, hVp6])
    obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < V4.card)
    obtain ⟨hF1_2, hS1_3, hJ1, hdich1, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv1).1 (mem_filter.mp hv1).2.1 (mem_filter.mp hv1).2.2
    let F1 := F.neighborFinset v1 ∩ D.Uact; change F1.card = 2 at hF1_2
    have hF1_U3 : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ1 u hu, hS1_3]⟩
    have hall_V4 : ∀ v ∈ V4, F.neighborFinset v ∩ D.Uact = F1 := fun v hv => by
      rcases hdich1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2 with ⟨heq, _⟩ | hdis
      · exact heq
      · obtain ⟨hF2, hS2, hJ2, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
        have hsub : (F.neighborFinset v ∩ D.Uact) ∪ F1 ⊆ U3 := union_subset
          (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ2 u hu, hS2]⟩) hF1_U3
        have hc := card_le_card hsub; rw [card_union_of_disjoint hdis, hF2, hF1_2, hU3_card] at hc; omega
    have hF1_noV3z : ∀ u ∈ F1, ∀ v ∈ V3 ∪ {D.z}, ¬ F.Adj u v := fun u hu v hv huv => by
      have hV4_sub : V4 ⊆ F.neighborFinset u ∩ D.Vact := fun w hw => by
        have hm : u ∈ F.neighborFinset w ∩ D.Uact := (hall_V4 w hw).symm ▸ hu
        exact mem_inter.mpr ⟨(F.mem_neighborFinset u w).mpr ((F.mem_neighborFinset w u).mp (mem_inter.mp hm).1).symm, (mem_filter.mp hw).1⟩
      have hsp := D.dVact_eq hVp6 (mem_filter.mp (hF1_U3 hu)).1; rw [(mem_filter.mp (hF1_U3 hu)).2] at hsp
      have heq := eq_of_subset_of_card_le hV4_sub (by omega)
      have hvA : v ∈ D.Vact := by rcases mem_union.mp hv with hv3 | hvz; exact (mem_filter.mp hv3).1; rw [mem_singleton.mp hvz]; exact hzA
      have hvV4 : v ∈ V4 := heq ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u v).mpr huv, hvA⟩
      rcases mem_union.mp hv with hv3 | hvz
      · exact Finset.disjoint_left.mp dV34 hv3 hvV4
      · exact Finset.disjoint_left.mp dV4z hvV4 hvz
    -- Double count e(V3, U4) >= 2 * (3 - 1) = 4, while z sees >= 3 - 1 = 2 of U4, so e(V3, U4) <= 2*1 + 1*2 = 4!
    have hrem1 : (U3 \ F1).card = 1 := by rw [card_sdiff_of_subset hF1_U3, hU3_card, hF1_2]
    have hV3_U4_ge4 : 4 ≤ ∑ v ∈ V3, (F.neighborFinset v ∩ U4).card := by
      calc 4 = ∑ _v ∈ V3, 2 := by rw [sum_const, smul_eq_mul, hV3_2]
           _ ≤ _ := sum_le_sum fun v hv => by
             have hsp := D.dUact_eq hUp6 (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2] at hsp
             have hsub : F.neighborFinset v ∩ U3 ⊆ U3 \ F1 := fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).2,
               fun hF => hF1_noV3z u hF v (mem_union_left {D.z} hv) ((F.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm⟩
             have hle1 := (card_le_card hsub).trans_eq hrem1
             have hspU : (F.neighborFinset v ∩ D.Uact).card = (F.neighborFinset v ∩ U3).card + (F.neighborFinset v ∩ U4).card := by
               conv_lhs => rw [← hU_part, inter_union_distrib_left]
               exact card_union_of_disjoint (dU34.mono inter_subset_right inter_subset_right)
             omega
    have hz_U4_ge2 : 2 ≤ (F.neighborFinset D.z ∩ U4).card := by
      have hsp := D.dUact_eq hUp6 hzA; rw [hz7, hkz2] at hsp
      have hsub : F.neighborFinset D.z ∩ U3 ⊆ U3 \ F1 := fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).2,
        fun hF => hF1_noV3z u hF D.z (mem_union_right V3 (mem_singleton_self D.z)) ((F.mem_neighborFinset D.z u).mp (mem_inter.mp hu).1).symm⟩
      have hle1 := (card_le_card hsub).trans_eq hrem1
      have hspU : (F.neighborFinset D.z ∩ D.Uact).card = (F.neighborFinset D.z ∩ U3).card + (F.neighborFinset D.z ∩ U4).card := by
        conv_lhs => rw [← hU_part, inter_union_distrib_left]
        exact card_union_of_disjoint (dU34.mono inter_subset_right inter_subset_right)
      omega
    -- Every u in U4 has d_{V3}(u) + [u ~ z] = 2 (since u misses V4!), so ∑_{U4} d_{V3}(u) = 6 - d_{U4}(z) <= 4!
    have hU4_sp : ∀ u ∈ U4, (F.neighborFinset u ∩ V3).card + (if F.Adj u D.z then 1 else 0) = 2 := fun u hu => by
      have hsp := D.dVact_eq hVp6 (mem_filter.mp hu).1; rw [(mem_filter.mp hu).2] at hsp
      have hspV : (F.neighborFinset u ∩ D.Vact).card =
          (F.neighborFinset u ∩ V3).card + (F.neighborFinset u ∩ V4).card + (F.neighborFinset u ∩ {D.z}).card := by
        conv_lhs => rw [← hV_part, inter_union_distrib_left, inter_union_distrib_left]
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z.mono inter_subset_right inter_subset_right,
            dV4z.mono inter_subset_right inter_subset_right⟩),
          card_union_of_disjoint (dV34.mono inter_subset_right inter_subset_right)]
      have h0V4 : (F.neighborFinset u ∩ V4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu).1).1 (mem_filter.mp (mem_filter.mp (mem_inter.mp hv).2).1).1
          ((F.mem_neighborFinset u v).mp (mem_inter.mp hv).1)
        have := (mem_filter.mp hu).2; have := (mem_filter.mp (mem_inter.mp hv).2).2.2; omega)
      have hzd : (F.neighborFinset u ∩ {D.z}).card = if F.Adj u D.z then 1 else 0 := by
        split_ifs with h
        · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset u D.z).mpr h)), card_singleton]
        · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => h (mem_singleton.mp (mem_inter.mp hw).2 ▸
            (F.mem_neighborFinset u w).mp (mem_inter.mp hw).1))
      omega
    have hsum_U4 : (∑ u ∈ U4, (F.neighborFinset u ∩ V3).card) + (F.neighborFinset D.z ∩ U4).card = 6 := by
      have hz_cnt : (∑ u ∈ U4, if F.Adj u D.z then 1 else 0) = (F.neighborFinset D.z ∩ U4).card := by
        rw [← card_filter]; refine congrArg card ?_; ext u; simp only [mem_filter, mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨hu, h⟩ => ⟨h.symm, hu⟩, fun ⟨h, hu⟩ => ⟨hu, h.symm⟩⟩
      rw [← hz_cnt, ← sum_add_distrib]
      calc _ = ∑ _u ∈ U4, 2 := sum_congr rfl hU4_sp
           _ = 6 := by rw [sum_const, smul_eq_mul, hU4_card]
    rw [sum_flip F V3 U4] at hV3_U4_ge4
    have hz_U4_eq2 : (F.neighborFinset D.z ∩ U4).card = 2 := by omega
    -- Hence ∃ u3 ∈ U4 \ N(z) seeing ALL 2 of V3 (so both v in V3 have K(v) = R \ J(u3)),
    -- AND ∃ u1 ∈ U4 ∩ N(z) seeing 1 vertex v0 of V3 => J(u1) = R \ K(v0) = J(u3) => u1 sees BOTH of V3 AND z (3 > 2)!
    have hu3_pos : 0 < (U4 \ F.neighborFinset D.z).card := by
      have hc := card_sdiff_add_card_inter U4 (F.neighborFinset D.z); rw [inter_comm] at hc; omega
    obtain ⟨u3, hu3s⟩ := card_pos.mp hu3_pos
    have hu3 := (mem_sdiff.mp hu3s).1
    have hu3_notz : ¬ F.Adj u3 D.z := fun h => (mem_sdiff.mp hu3s).2 ((F.mem_neighborFinset D.z u3).mpr h.symm)
    have hu3_V3 : F.neighborFinset u3 ∩ V3 = V3 := eq_of_subset_of_card_le inter_subset_right
      (by have := hU4_sp u3 hu3; rw [if_neg hu3_notz] at this; omega)
    obtain ⟨u1, hu1s⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ U4).card)
    have hu1 := (mem_inter.mp hu1s).2
    have hu1z : F.Adj u1 D.z := ((F.mem_neighborFinset D.z u1).mp (mem_inter.mp hu1s).1).symm
    have hu1_V3_pos : 0 < (F.neighborFinset u1 ∩ V3).card := by
      have := hU4_sp u1 hu1; rw [if_pos hu1z] at this; omega
    obtain ⟨v0, hv0⟩ := card_pos.mp hu1_V3_pos
    have hv0V3 := (mem_inter.mp hv0).2
    have hKv0 : F.neighborFinset v0 ∩ D.R = D.R \ (F.neighborFinset u3 ∩ D.R) :=
      (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu3).1).1 (mem_filter.mp (mem_filter.mp hv0V3).1).1
        ((F.mem_neighborFinset u3 v0).mp (mem_inter.mp (hu3_V3.symm ▸ hv0V3)).1)
        (by rw [(mem_filter.mp hu3).2, (mem_filter.mp hv0V3).2.2])).1
    have hJu1 : F.neighborFinset u1 ∩ D.R = F.neighborFinset u3 ∩ D.R := by
      have h := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu1).1).1 (mem_filter.mp (mem_filter.mp hv0V3).1).1
        ((F.mem_neighborFinset u1 v0).mp (mem_inter.mp hv0).1)
        (by rw [(mem_filter.mp hu1).2, (mem_filter.mp hv0V3).2.2])).2
      rwa [hKv0, Finset.sdiff_sdiff_eq_self inter_subset_right] at h
    have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp hu1).1).1 (mem_filter.mp (mem_filter.mp hu3).1).1 hJu1
    have hu3z : D.z ∈ F.neighborFinset u3 ∩ D.Vact := hsame ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u1 D.z).mpr hu1z, hzA⟩
    exact hu3_notz ((F.mem_neighborFinset u3 D.z).mp (mem_inter.mp hu3z).1)
  · -- #7: kz = 3, V3 = 3, V4 = 2! By no_u4_adj_z_kz3, U4 shares E1 ⊆ V3 (size 2), V4 shares F1 ⊆ U3 (size 2),
    -- z (d = 2) misses U4 => sees F1; then v0 ∈ V3 \ E1 misses U4 and F1, leaving <= 1 < 3!
    change V3.card = 3 at hV3_3; change V4.card = 2 at hV4_2
    have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
        ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 := fun u hu hu4 v hv => by
      by_cases eq : v = D.z
      · subst eq; exact (D.no_u4_adj_z_kz3 h1 hUp6 hVp6 hkz3 hu hu4 ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hv).1)).elim
      · exact hrest v (mem_filter.mp (mem_inter.mp hv).2).1 eq
    obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < U4.card)
    obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < V4.card)
    obtain ⟨hE1_2, hT1_3, hK1, hdichU, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu1).1 (mem_filter.mp hu1).2
    obtain ⟨hF1_2, hS1_3, hJ1, hdichV, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv1).1 (mem_filter.mp hv1).2.1 (mem_filter.mp hv1).2.2
    let E1 := F.neighborFinset u1 ∩ D.Vact; let F1 := F.neighborFinset v1 ∩ D.Uact
    change E1.card = 2 at hE1_2; change F1.card = 2 at hF1_2
    have hE1_V3 : E1 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK1 v hv).1, by rw [(hK1 v hv).2, hT1_3]⟩
    have hF1_U3 : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ1 u hu, hS1_3]⟩
    have hall_U4 : ∀ u ∈ U4, F.neighborFinset u ∩ D.Vact = E1 := fun u hu => by
      rcases hdichU u (mem_filter.mp hu).1 (mem_filter.mp hu).2 with ⟨heq, _⟩ | hdis
      · exact heq
      · obtain ⟨hE2, hT2, hK2, _, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu).1 (mem_filter.mp hu).2
        have hsub : (F.neighborFinset u ∩ D.Vact) ∪ E1 ⊆ V3 := union_subset
          (fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK2 v hv).1, by rw [(hK2 v hv).2, hT2]⟩) hE1_V3
        have hc := card_le_card hsub; rw [card_union_of_disjoint hdis, hE2, hE1_2, hV3_3] at hc; omega
    have hall_V4 : ∀ v ∈ V4, F.neighborFinset v ∩ D.Uact = F1 := fun v hv => by
      rcases hdichV v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2 with ⟨heq, _⟩ | hdis
      · exact heq
      · obtain ⟨hF2, hS2, hJ2, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
        have hsub : (F.neighborFinset v ∩ D.Uact) ∪ F1 ⊆ U3 := union_subset
          (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJ2 u hu, hS2]⟩) hF1_U3
        have hc := card_le_card hsub; rw [card_union_of_disjoint hdis, hF2, hF1_2, hU3_card] at hc; omega
    -- z sees 2 of U3 (misses U4 by no_u4_adj_z_kz3), and F1 has identical J => z MUST see ALL of F1!
    have hz_in_U3 : F.neighborFinset D.z ∩ D.Uact ⊆ U3 := fun u hu => by
      have huA := (mem_inter.mp hu).2; rw [← hU_part] at huA
      refine (mem_union.mp huA).resolve_right fun hu4 =>
        D.no_u4_adj_z_kz3 h1 hUp6 hVp6 hkz3 (mem_filter.mp hu4).1 (mem_filter.mp hu4).2
          ((F.mem_neighborFinset D.z u).mp (mem_inter.mp hu).1).symm
    have hspz := D.dUact_eq hUp6 hzA; rw [hz7, hkz3] at hspz
    have hz_F1_2 : (F.neighborFinset D.z ∩ F1).card = 2 := by
      have hev : (F.neighborFinset D.z ∩ F1).card = 0 ∨ (F.neighborFinset D.z ∩ F1).card = 2 :=
        D.even_deg_pair_U (hF1_U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hF1_2
          (fun a ha b hb => (hJ1 a ha).trans (hJ1 b hb).symm) hzV
      refine hev.resolve_left fun h0' => ?_
      have hsub : F.neighborFinset D.z ∩ D.Uact ⊆ U3 \ F1 := fun u hu =>
        mem_sdiff.mpr ⟨hz_in_U3 hu, fun hF => by have := card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, hF⟩⟩; omega⟩
      have hc := card_le_card hsub; rw [card_sdiff_of_subset hF1_U3, hU3_card, hF1_2] at hc; omega
    have hz_F1 : F1 ⊆ F.neighborFinset D.z := by
      have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset D.z ∩ F1 ⊆ F1) (by omega)
      rw [← heq]; exact inter_subset_left
    -- Pick v0 in V3 \ E1: misses U4 (3) AND misses F1 (since every u in F1 already sees V4 (2) + z (1) = 3!), leaving <= 1 < 3!
    obtain ⟨v0, hv0s⟩ := card_pos.mp (by rw [card_sdiff_of_subset hE1_V3, hV3_3, hE1_2]; decide : 0 < (V3 \ E1).card)
    have hv0 := (mem_sdiff.mp hv0s).1; have hv0_notE1 := (mem_sdiff.mp hv0s).2
    have hsub1 : F.neighborFinset v0 ∩ D.Uact ⊆ U3 \ F1 := fun u hu => by
      have huA := (mem_inter.mp hu).2; have hvu := (F.mem_neighborFinset v0 u).mp (mem_inter.mp hu).1
      rw [← hU_part] at huA
      rcases mem_union.mp huA with hu3 | hu4
      · refine mem_sdiff.mpr ⟨hu3, fun huF1 => ?_⟩
        have hsub3 : insert D.z V4 ⊆ F.neighborFinset u ∩ D.Vact := insert_subset
          (mem_inter.mpr ⟨(F.mem_neighborFinset u D.z).mpr ((F.mem_neighborFinset D.z u).mp (hz_F1 huF1)).symm, hzA⟩)
          (fun w hw => mem_inter.mpr ⟨(F.mem_neighborFinset u w).mpr
            ((F.mem_neighborFinset w u).mp (mem_inter.mp ((hall_V4 w hw).symm ▸ huF1)).1).symm, (mem_filter.mp hw).1⟩)
        have hspu := D.dVact_eq hVp6 (mem_filter.mp hu3).1; rw [(mem_filter.mp hu3).2] at hspu
        have hz_notV4 : D.z ∉ V4 := fun h => by have := (mem_filter.mp h).2.1; omega
        have heq := eq_of_subset_of_card_le hsub3 (by rw [card_insert_of_notMem hz_notV4, hV4_2]; omega)
        have hv0_in : v0 ∈ insert D.z V4 := heq ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u v0).mpr hvu.symm, (mem_filter.mp hv0).1⟩
        rcases mem_insert.mp hv0_in with rfl | hv4
        · have := (mem_filter.mp hv0).2.1; omega
        · exact Finset.disjoint_left.mp dV34 hv0 hv4
      · exfalso
        have hm : v0 ∈ E1 := (hall_U4 u hu4) ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u v0).mpr hvu.symm, (mem_filter.mp hv0).1⟩
        exact hv0_notE1 hm
    have hsp0 := D.dUact_eq hUp6 (mem_filter.mp hv0).1; rw [(mem_filter.mp hv0).2.1, (mem_filter.mp hv0).2.2] at hsp0
    have hc := card_le_card hsub1; rw [card_sdiff_of_subset hF1_U3, hU3_card, hF1_2] at hc; omega

/- Lemma 4C-5: Tuples E (dR=4, kz=4, U4=3, U3=3, V4=1, V3=4) and F (dR=4, kz=5, U4=3, U3=3, V4=0, V3=5) -/
lemma eps1_dR4_EF_false (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 8)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + 4 = 24)
    (hU3_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3).card = 3)
    (hU4_card : (D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4).card = 3)
    (hcases : ((F.neighborFinset D.z ∩ D.R).card = 4 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card = 4 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card = 1) ∨
      ((F.neighborFinset D.z ∩ D.R).card = 5 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3).card = 5 ∧
      (D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4).card = 0)) : False := by
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4
  change U3.card = 3 at hU3_card; change U4.card = 3 at hU4_card
  have dU34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have hU_part : U3 ∪ U4 = D.Uact := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint dU34, hU3_card, hU4_card, hUp6])
  have dV34 : Disjoint V3 V4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2.2; have := (mem_filter.mp h2').2.2; omega
  have dV3z : Disjoint V3 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have dV4z : Disjoint V4 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have hkz45 : 4 ≤ (F.neighborFinset D.z ∩ D.R).card := by rcases hcases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
      ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 := fun u hu hu4 v hv => by
    by_cases eq : v = D.z
    · subst eq
      have := D.disj_sum_le7 (mem_filter.mp hu).1 hzV ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hv).1); omega
    · exact hrest v (mem_filter.mp (mem_inter.mp hv).2).1 eq
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < U4.card)
  obtain ⟨hE1_2, hT1_3, hK1, hdich1, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu1).1 (mem_filter.mp hu1).2
  let E1 := F.neighborFinset u1 ∩ D.Vact; change E1.card = 2 at hE1_2
  let H1 := U4.filter fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u1 ∩ D.R
  have hE1_V3 : E1 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK1 v hv).1, by rw [(hK1 v hv).2, hT1_3]⟩
  by_cases hH1_all : H1 = U4
  · -- Case 1 (for BOTH E and F!): ALL 3 of U4 share E1 (K = T := R \ J(u1))!
    -- Then E1 misses U3, so EVERY v in V3 \ E1 sees ALL 3 of U3!
    let T := D.R \ (F.neighborFinset u1 ∩ D.R); change T.card = 3 at hT1_3
    have hV_part : V3 ∪ V4 ∪ {D.z} = D.Vact := eq_of_subset_of_card_le
      (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (singleton_subset_iff.mpr hzA))
      (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), card_union_of_disjoint dV34, card_singleton]
          rcases hcases with ⟨_, h4, h1'⟩ | ⟨_, h5, h0'⟩
          · change V3.card = 4 at h4; change V4.card = 1 at h1'; omega
          · change V3.card = 5 at h5; change V4.card = 0 at h0'; omega)
    have hV3_rem_U3 : ∀ v ∈ V3 \ E1, F.neighborFinset v ∩ D.Uact = U3 := fun v hv => by
      have hv3 := (mem_sdiff.mp hv).1; have hv_notE := (mem_sdiff.mp hv).2
      have hsub : F.neighborFinset v ∩ D.Uact ⊆ U3 := fun u hu => by
        have huA := (mem_inter.mp hu).2; rw [← hU_part] at huA
        refine (mem_union.mp huA).resolve_right fun hu4 => ?_
        rw [← hH1_all] at hu4
        have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp (mem_filter.mp hu4).1).1).1
          (mem_filter.mp (mem_filter.mp hu1).1).1 (mem_filter.mp hu4).2
        exact hv_notE (by
          dsimp only [E1]; rw [← hsame]
          exact mem_inter.mpr ⟨(F.mem_neighborFinset u v).mpr ((F.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm,
            (mem_filter.mp hv3).1⟩)
      have hsp := D.dUact_eq hUp6 (mem_filter.mp hv3).1; rw [(mem_filter.mp hv3).2.1, (mem_filter.mp hv3).2.2] at hsp
      exact eq_of_subset_of_card_le hsub (by omega)
    have hT_ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := by
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < E1.card)
      exact fun x hx y hy => by
        have hx' : x ∈ F.neighborFinset v0 ∩ D.R := by rw [(hK1 v0 hv0).2]; exact hx
        have hy' : y ∈ F.neighborFinset v0 ∩ D.R := by rw [(hK1 v0 hv0).2]; exact hy
        exact independent_neighbors F D.tf v0 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
    have hpT := D.pinned_U T sdiff_subset hT_ind; rw [hT1_3] at hpT
    have heU3_T : 8 ≤ ∑ u ∈ U3, (F.neighborFinset u ∩ T).card := by
      have h1' : (∑ x ∈ T, (F.neighborFinset x ∩ D.U).card) = ∑ u ∈ U3, (F.neighborFinset u ∩ T).card := by
        rw [sum_flip F T D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
        have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ T).card) = 0 := sum_eq_zero fun u hu =>
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => (mem_sdiff.mp hu).2
            (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
        rw [h0', zero_add, ← hU_part, sum_union dU34]
        have h0U4 : (∑ u ∈ U4, (F.neighborFinset u ∩ T).card) = 0 := sum_eq_zero fun u hu =>
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
            rw [← hH1_all] at hu
            exact (mem_sdiff.mp (mem_inter.mp hx).2).2 ((mem_filter.mp hu).2 ▸
              mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
        omega
      omega
    -- Split: either ∃ u3 ∈ U3 with J(u3) ≠ T (then |⋃ J(U3)| = 4, forcing K(v) = T2 for all V3 \ E1, and w ∈ J(u3) \ T has d_V(w) <= 1!),
    -- OR ∀ u ∈ U3, J(u) = T!
    by_cases hallT : ∀ u ∈ U3, F.neighborFinset u ∩ D.R = T
    · -- ALL 3 of U3 have J = T, and ALL 3 of U4 have J = R \ T!
      rcases hcases with ⟨hkz4, hV3_4, hV4_1⟩ | ⟨hkz5, hV3_5, hV4_0⟩
      · -- E: vs ∈ V4 sees 2 of U3 (so K(vs) = R \ T), AND z sees 1 of U3 (so K(z) = R \ T) => K(vs) = K(z), contradiction!
        change V4.card = 1 at hV4_1
        obtain ⟨vs, hvs_eq⟩ := card_eq_one.mp hV4_1
        have hvs : vs ∈ V4 := hvs_eq.symm ▸ mem_singleton_self vs
        obtain ⟨hFs2, _, _, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvs).1 (mem_filter.mp hvs).2.1 (mem_filter.mp hvs).2.2
        obtain ⟨ua, hua⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset vs ∩ D.Uact).card)
        have huaU3 : ua ∈ U3 := by
          have ha := (mem_inter.mp hua).2; rw [← hU_part] at ha
          refine (mem_union.mp ha).resolve_right fun hu4 => ?_
          have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp hvs).1).1
            ((F.mem_neighborFinset vs ua).mp (mem_inter.mp hua).1).symm
          have := (mem_filter.mp hu4).2; have := (mem_filter.mp hvs).2.2; omega
        have hKvs : F.neighborFinset vs ∩ D.R = D.R \ T := by
          rw [← hallT ua huaU3]
          exact (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp huaU3).1).1 (mem_filter.mp (mem_filter.mp hvs).1).1
            ((F.mem_neighborFinset vs ua).mp (mem_inter.mp hua).1).symm (by rw [(mem_filter.mp huaU3).2, (mem_filter.mp hvs).2.2])).1
        have hspz := D.dUact_eq hUp6 hzA; rw [hz7, hkz4] at hspz
        obtain ⟨ub, hub⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ D.Uact).card)
        have hubU3 : ub ∈ U3 := by
          have hb := (mem_inter.mp hub).2; rw [← hU_part] at hb
          refine (mem_union.mp hb).resolve_right fun hu4 => ?_
          have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu4).1).1 hzV
            ((F.mem_neighborFinset D.z ub).mp (mem_inter.mp hub).1).symm
          have := (mem_filter.mp hu4).2; omega
        have hKz : F.neighborFinset D.z ∩ D.R = D.R \ T := by
          rw [← hallT ub hubU3]
          exact (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hubU3).1).1 hzV
            ((F.mem_neighborFinset D.z ub).mp (mem_inter.mp hub).1).symm (by rw [(mem_filter.mp hubU3).2, hkz4])).1
        have hne : vs ≠ D.z := fun eq => by rw [eq] at hvs; have := (mem_filter.mp hvs).2.1; omega
        exact D.no_K_eq_Kz h1 hUp6 (mem_filter.mp hvs).1 hne (hKvs.trans hKz.symm)
      · -- F: d_U(x) = 3 for ALL x ∈ R! On T (size 3): d_V(x) = 2 + [x ∈ K(z)], d_R(x) = 2 - [x ∈ K(z)],
        -- sum over T is dR = 4 => |T \ K(z)| = 1 ({t0}), |(R \ T) \ K(z)| = 1 ({w}),
        -- t1,t2 ∈ T ∩ K(z) force t1 ~ w and t2 ~ w => t0 !~ w (else d_R(w) >= 3 => deg(w) >= 8),
        -- then cut_move_BT with B = {z}, T = {t0, w} gives 56 <= 54!
        change V3.card = 5 at hV3_5; change V4.card = 0 at hV4_0
        have hdU3_all : ∀ x ∈ D.R, (F.neighborFinset x ∩ D.U).card = 3 := fun x hx => by
          by_cases hxT : x ∈ T
          · have heq : F.neighborFinset x ∩ D.U = U3 := by
              ext u; simp only [mem_inter, mem_neighborFinset]
              constructor
              · rintro ⟨xu, huU⟩
                have huA' : u ∈ D.Uact := mem_filter.mpr ⟨huU, card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hx⟩⟩⟩
                rw [← hU_part] at huA'
                refine (mem_union.mp huA').resolve_right fun hu4 => ?_
                rw [← hH1_all] at hu4
                exact (mem_sdiff.mp hxT).2 ((mem_filter.mp hu4).2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hx⟩)
              · intro hu3
                have hm : x ∈ F.neighborFinset u ∩ D.R := by rw [hallT u hu3]; exact hxT
                exact ⟨((F.mem_neighborFinset u x).mp (mem_inter.mp hm).1).symm, (mem_filter.mp (mem_filter.mp hu3).1).1⟩
            rw [heq, hU3_card]
          · have heq : F.neighborFinset x ∩ D.U = U4 := by
              ext u; simp only [mem_inter, mem_neighborFinset]
              constructor
              · rintro ⟨xu, huU⟩
                have huA' : u ∈ D.Uact := mem_filter.mpr ⟨huU, card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hx⟩⟩⟩
                rw [← hU_part] at huA'
                refine (mem_union.mp huA').resolve_left fun hu3 =>
                  hxT ((hallT u hu3) ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hx⟩)
              · intro hu4; rw [← hH1_all] at hu4
                have hm : x ∈ F.neighborFinset u1 ∩ D.R := by by_contra hn; exact hxT (mem_sdiff.mpr ⟨hx, hn⟩)
                rw [← (mem_filter.mp hu4).2] at hm
                exact ⟨((F.mem_neighborFinset u x).mp (mem_inter.mp hm).1).symm,
                  (mem_filter.mp (mem_filter.mp (mem_filter.mp hu4).1).1).1⟩
            rw [heq, hU4_card]
        have hV3z_all : V3 ∪ {D.z} = D.Vact := by
          have h4e : V4 = ∅ := card_eq_zero.mp hV4_0; rw [← hV_part, h4e, union_empty]
        have hdV_T : ∀ x ∈ T, (F.neighborFinset x ∩ D.Vp).card = 2 + if F.Adj D.z x then 1 else 0 := fun x hx => by
          have hV3_eq : F.neighborFinset x ∩ V3 = E1 := by
            ext v; simp only [mem_inter, mem_neighborFinset]
            constructor
            · rintro ⟨xv, hv3⟩
              by_contra hv_notE
              obtain ⟨u30, hu30⟩ := card_pos.mp (by omega : 0 < U3.card)
              have hvu : F.Adj v u30 := (F.mem_neighborFinset v u30).mp (mem_inter.mp ((hV3_rem_U3 v (mem_sdiff.mpr ⟨hv3, hv_notE⟩)).symm ▸ hu30)).1
              exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu30).1).1
                (mem_filter.mp (mem_filter.mp hv3).1).1).mp hvu.symm)
                (by rw [hallT u30 hu30]; exact hx) (mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, sdiff_subset hx⟩)
            · intro hvE
              have hm : x ∈ F.neighborFinset v ∩ D.R := by rw [(hK1 v hvE).2]; exact hx
              exact ⟨((F.mem_neighborFinset v x).mp (mem_inter.mp hm).1).symm, hE1_V3 hvE⟩
          have hsp : (F.neighborFinset x ∩ D.Vp).card = (F.neighborFinset x ∩ D.Vact).card := by
            refine congrArg card ?_; ext v; simp only [R7Data.Vact, mem_inter, mem_filter, mem_neighborFinset]
            exact ⟨fun ⟨xv, hvV⟩ => ⟨xv, hvV, card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset v x).mpr xv.symm, sdiff_subset hx⟩⟩⟩,
              fun ⟨xv, hvV, _⟩ => ⟨xv, hvV⟩⟩
          rw [hsp, ← hV3z_all, inter_union_distrib_left,
            card_union_of_disjoint (dV3z.mono inter_subset_right inter_subset_right), hV3_eq, hE1_2]
          congr 1; split_ifs with h
          · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset x D.z).mpr h.symm)), card_singleton]
          · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => h (mem_singleton.mp (mem_inter.mp hw).2 ▸
              ((F.mem_neighborFinset x w).mp (mem_inter.mp hw).1).symm))
        have hT_dR4 : (∑ x ∈ T, (F.neighborFinset x ∩ D.R).card) = 4 := by
          have hiRT : ∀ x ∈ D.R \ T, ∀ y ∈ D.R \ T, ¬ F.Adj x y := fun x hx y hy => by
            dsimp only [T] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
            exact independent_neighbors F D.tf u1 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
          have heq1 : ∀ x ∈ T, F.neighborFinset x ∩ D.R = F.neighborFinset x ∩ (D.R \ T) := fun x hx => by
            ext w; simp only [mem_inter, mem_sdiff, mem_neighborFinset]
            exact ⟨fun ⟨xw, hwR⟩ => ⟨xw, hwR, fun hwT => hT_ind x hx w hwT xw⟩, fun ⟨xw, hwR, _⟩ => ⟨xw, hwR⟩⟩
          have heq2 : ∀ x ∈ D.R \ T, F.neighborFinset x ∩ D.R = F.neighborFinset x ∩ T := fun x hx => by
            ext w; simp only [mem_inter, mem_neighborFinset]
            exact ⟨fun ⟨xw, hwR⟩ => ⟨xw, by by_contra hn; exact hiRT x hx w (mem_sdiff.mpr ⟨hwR, hn⟩) xw⟩,
              fun ⟨xw, hwT⟩ => ⟨xw, sdiff_subset hwT⟩⟩
          have hTsub : T ⊆ D.R := sdiff_subset
          have hsp := sum_sdiff hTsub (f := fun x => (F.neighborFinset x ∩ D.R).card)
          have hflip : (∑ x ∈ D.R \ T, (F.neighborFinset x ∩ D.R).card) = ∑ x ∈ T, (F.neighborFinset x ∩ D.R).card := by
            rw [sum_congr rfl fun x hx => congrArg card (heq2 x hx), sum_flip F (D.R \ T) T]
            exact (sum_congr rfl fun x hx => congrArg card (heq1 x hx)).symm
          rw [hflip, hdR] at hsp; omega
        have hTKz2 : (T ∩ F.neighborFinset D.z).card = 2 := by
          have hs : (∑ x ∈ T, (F.neighborFinset x ∩ D.R).card) =
              ∑ x ∈ T, (2 - if F.Adj D.z x then 1 else 0) := sum_congr rfl fun x hx => by
            have := D.deg_split x; have := (D.hdegR x (sdiff_subset hx)).2.1 h1
            have := hdU3_all x (sdiff_subset hx); have := hdV_T x hx; omega
          have hsum2 : (∑ x ∈ T, (2 - if F.Adj D.z x then 1 else 0)) + (T ∩ F.neighborFinset D.z).card = 6 := by
            have hcnt : (T ∩ F.neighborFinset D.z).card = ∑ x ∈ T, if F.Adj D.z x then 1 else 0 := by
              rw [← card_filter]; refine congrArg card ?_; ext x; simp only [mem_inter, mem_filter, mem_neighborFinset]
            rw [hcnt, ← sum_add_distrib]
            calc _ = ∑ _x ∈ T, 2 := sum_congr rfl fun x _ => by split_ifs <;> omega
                 _ = 6 := by rw [sum_const, smul_eq_mul, hT1_3]
          omega
        have hT_noKz1 : (T \ F.neighborFinset D.z).card = 1 := by
          have := card_sdiff_add_card_inter T (F.neighborFinset D.z); omega
        obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hT_noKz1
        have ht0T : t0 ∈ T := (mem_sdiff.mp (ht0_eq.symm ▸ mem_singleton_self t0)).1
        have ht0_notz : ¬ F.Adj D.z t0 := fun h =>
          (mem_sdiff.mp (ht0_eq.symm ▸ mem_singleton_self t0)).2 ((F.mem_neighborFinset D.z t0).mpr h)
        have hR_noKz2 : (D.R \ (F.neighborFinset D.z ∩ D.R)).card = 2 := by
          rw [card_sdiff_of_subset inter_subset_right, D.hR, hkz5]
        have ht0_mem : t0 ∈ D.R \ (F.neighborFinset D.z ∩ D.R) :=
          mem_sdiff.mpr ⟨sdiff_subset ht0T, fun h => ht0_notz ((F.mem_neighborFinset D.z t0).mp (mem_inter.mp h).1)⟩
        have hw_card : ((D.R \ (F.neighborFinset D.z ∩ D.R)).erase t0).card = 1 := by
          rw [card_erase_of_mem ht0_mem, hR_noKz2]
        obtain ⟨w, hw_eq⟩ := card_eq_one.mp hw_card
        have hw_mem : w ∈ (D.R \ (F.neighborFinset D.z ∩ D.R)).erase t0 := hw_eq.symm ▸ mem_singleton_self w
        have hw_ne_t0 : w ≠ t0 := ne_of_mem_erase hw_mem
        have hwR : w ∈ D.R := (mem_sdiff.mp (mem_of_mem_erase hw_mem)).1
        have hw_notz : ¬ F.Adj D.z w := fun h => (mem_sdiff.mp (mem_of_mem_erase hw_mem)).2
          (mem_inter.mpr ⟨(F.mem_neighborFinset D.z w).mpr h, hwR⟩)
        have hpair_eq : D.R \ (F.neighborFinset D.z ∩ D.R) = {t0, w} := by
          rw [← insert_erase ht0_mem, hw_eq]
        -- Both vertices of T ∩ K(z) (size 2) have d_R = 1, and cannot touch T (ind) or K(z) (ind), so BOTH touch w!
        have hTKz_to_w : T ∩ F.neighborFinset D.z ⊆ F.neighborFinset w ∩ D.R := fun x hx => by
          have hxT := (mem_inter.mp hx).1; have hzx := (F.mem_neighborFinset D.z x).mp (mem_inter.mp hx).2
          have hdR1 : (F.neighborFinset x ∩ D.R).card = 1 := by
            have := D.deg_split x; have := (D.hdegR x (sdiff_subset hxT)).2.1 h1
            have := hdU3_all x (sdiff_subset hxT); have := hdV_T x hxT; rw [if_pos hzx] at this; omega
          obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset x ∩ D.R).card)
          have hxq := (F.mem_neighborFinset x q).mp (mem_inter.mp hq).1
          have hqR := (mem_inter.mp hq).2
          have hq_notT : q ∉ T := fun h => hT_ind x hxT q h hxq
          have hq_notKz : q ∉ F.neighborFinset D.z ∩ D.R := fun h =>
            independent_neighbors F D.tf D.z x ((F.mem_neighborFinset D.z x).mpr hzx) q (mem_inter.mp h).1 hxq
          have hq_in : q ∈ ({t0, w} : Finset (Fin 23)) := hpair_eq ▸ mem_sdiff.mpr ⟨hqR, hq_notKz⟩
          rcases mem_insert.mp hq_in with rfl | h2'
          · exact (hq_notT ht0T).elim
          · rw [mem_singleton.mp h2'] at hxq
            exact mem_inter.mpr ⟨(F.mem_neighborFinset w x).mpr hxq.symm, sdiff_subset hxT⟩
        have ht0_not_w : ¬ F.Adj t0 w := fun ht0w => by
          have hsub3 : insert t0 (T ∩ F.neighborFinset D.z) ⊆ F.neighborFinset w ∩ D.R :=
            insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset w t0).mpr ht0w.symm, sdiff_subset ht0T⟩) hTKz_to_w
          have ht0_not : t0 ∉ T ∩ F.neighborFinset D.z := fun h => ht0_notz ((F.mem_neighborFinset D.z t0).mp (mem_inter.mp h).2)
          have hc := card_le_card hsub3; rw [card_insert_of_notMem ht0_not, hTKz2] at hc
          have hsp := D.deg_split w; have := (D.hdegR w hwR).2.1 h1; have := hdU3_all w hwR; have := D.dV_ge2 hwR; omega
        -- Cut move with B = {z}, T = {t0, w} gives 56 <= 54!
        have hc := cut_move_BT F D.bad D.U D.Vp D.dis D.ui D.vi {D.z} (singleton_subset_iff.mpr hzV)
          {t0, w} (insert_subset (sdiff_subset ht0T) (singleton_subset_iff.mpr hwR))
          (fun a ha b hb ab => by
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact ab.ne rfl
            · exact ht0_not_w ab
            · exact ht0_not_w ab.symm
            · exact ab.ne rfl)
          (fun v hv x hx vx => by
            rw [mem_singleton.mp hv] at vx
            rcases mem_insert.mp hx with rfl | h2'
            · exact ht0_notz vx
            · exact hw_notz (mem_singleton.mp h2' ▸ vx))
        simp only [sum_singleton, sum_pair hw_ne_t0.symm] at hc
        change 40 + 2 * ((F.neighborFinset t0 ∩ D.Vp).card + (F.neighborFinset w ∩ D.Vp).card) +
          2 * ((F.neighborFinset t0 ∩ D.R).card + (F.neighborFinset w ∩ D.R).card) ≤
          2 * (F.neighborFinset D.z ∩ D.U).card + 2 * (∑ v ∈ D.Vp \ {D.z}, (F.neighborFinset v ∩ D.R).card) +
          2 * ((F.neighborFinset t0 ∩ D.U).card + (F.neighborFinset w ∩ D.U).card) +
          ∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card at hc
        have hspz := D.degV_split hzV; rw [hz7, hkz5] at hspz
        have hsum_rest : (∑ v ∈ D.Vp \ {D.z}, (F.neighborFinset v ∩ D.R).card) = 15 := by
          have hsp := sum_sdiff (singleton_subset_iff.mpr hzV) (f := fun v => (F.neighborFinset v ∩ D.R).card)
          rw [sum_singleton, ← sum_flip F D.R D.Vp, hkz5] at hsp; omega
        have hsp_t0 := D.deg_split t0; have := (D.hdegR t0 (sdiff_subset ht0T)).2.1 h1; have := hdU3_all t0 (sdiff_subset ht0T)
        have hsp_w := D.deg_split w; have := (D.hdegR w hwR).2.1 h1; have := hdU3_all w hwR
        rw [hdR, hsum_rest] at hc; omega
    · -- ∃ u3 ∈ U3 with J(u3) ≠ T! Then |⋃ J(U3)| >= 4, so every v ∈ V3 \ E1 has K(v) = T2 (disjoint from T u {w}),
      -- and w ∈ J(u3) \ T has d_V(w) <= 1 < 2!
      push Not at hallT
      obtain ⟨u3, hu3, hneT⟩ := hallT
      have hu3_sub : ∃ w ∈ F.neighborFinset u3 ∩ D.R, w ∉ T := by
        by_contra! hall
        exact hneT (eq_of_subset_of_card_le hall (by rw [hT1_3, (mem_filter.mp hu3).2]))
      obtain ⟨w, hw_u3, hw_notT⟩ := hu3_sub
      have hwR := (mem_inter.mp hw_u3).2
      -- Since e(U3, T) >= 8 and |J(u3) ∩ T| <= 2, BOTH u in U3.erase u3 MUST have J(u) = T!
      have hU3_other : ∀ u ∈ U3.erase u3, F.neighborFinset u ∩ D.R = T := fun u hu => by
        have huU3 := mem_of_mem_erase hu
        have hu3_le2 : (F.neighborFinset u3 ∩ T).card ≤ 2 := by
          have hsub : F.neighborFinset u3 ∩ T ⊆ (F.neighborFinset u3 ∩ D.R).erase w := fun x hx =>
            mem_erase.mpr ⟨fun eq => hw_notT (eq ▸ (mem_inter.mp hx).2), mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hw_u3, (mem_filter.mp hu3).2] at hc; exact hc
        have hT_sub : T ⊆ F.neighborFinset u ∩ D.R := by
          by_contra hnot
          have hu_le2 : (F.neighborFinset u ∩ T).card ≤ 2 := by
            by_contra! hge3
            have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset u ∩ T ⊆ T) (by omega)
            exact hnot fun x hx => mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hx)).1, sdiff_subset hx⟩
          have hsum_le : (∑ x ∈ U3, (F.neighborFinset x ∩ T).card) ≤ 7 := by
            rw [← add_sum_erase _ _ hu3, ← add_sum_erase _ _ hu]
            have hrem1 : ((U3.erase u3).erase u).card = 1 := by
              rw [card_erase_of_mem hu, card_erase_of_mem hu3, hU3_card]
            have h3 : (∑ x ∈ (U3.erase u3).erase u, (F.neighborFinset x ∩ T).card) ≤ 3 := by
              calc _ ≤ ∑ _x ∈ (U3.erase u3).erase u, 3 := sum_le_sum fun _ _ => (card_le_card inter_subset_right).trans_eq hT1_3
                   _ = 3 := by rw [sum_const, smul_eq_mul, hrem1, one_mul]
            omega
          omega
        exact (eq_of_subset_of_card_le hT_sub (by rw [hT1_3, (mem_filter.mp huU3).2])).symm
      -- Now w is missed by E1 (K = T), missed by ALL v ∈ V3 \ E1 (since they see u3 and w ∈ J(u3)!),
      -- and if E (kz=4, V4={vs}), vs sees U3.erase u3 (so K(vs) = R \ T) and z sees u3 (so w ∉ K(z)) -> d_V(w) <= 1!
      -- If F (kz=5, V4=∅), ONLY z can hit w -> d_V(w) <= 1!
      have hw_noV3 : ∀ v ∈ V3, ¬ F.Adj v w := fun v hv hvw => by
        by_cases hvE : v ∈ E1
        · exact hw_notT (by dsimp only [T]; rw [← (hK1 v hvE).2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v w).mpr hvw, hwR⟩)
        · have hv_u3 : F.Adj v u3 := (F.mem_neighborFinset v u3).mp
            (mem_inter.mp ((hV3_rem_U3 v (mem_sdiff.mpr ⟨hv, hvE⟩)).symm ▸ hu3)).1
          exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu3).1).1
            (mem_filter.mp (mem_filter.mp hv).1).1).mp hv_u3.symm)
            hw_u3 (mem_inter.mpr ⟨(F.mem_neighborFinset v w).mpr hvw, hwR⟩)
      rcases hcases with ⟨hkz4, _, hV4_1⟩ | ⟨_, _, hV4_0⟩
      · change V4.card = 1 at hV4_1
        have hspz := D.dUact_eq hUp6 hzA; rw [hz7, hkz4] at hspz
        have hz_u3 : F.Adj D.z u3 := by
          obtain ⟨ub, hub⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ D.Uact).card)
          have hubA := (mem_inter.mp hub).2; rw [← hU_part] at hubA
          have hubU3 : ub ∈ U3 := (mem_union.mp hubA).resolve_right fun hu4 => by
            have := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu4).1).1 hzV
              ((F.mem_neighborFinset D.z ub).mp (mem_inter.mp hub).1).symm
            have := (mem_filter.mp hu4).2; omega
          by_cases heq : ub = u3
          · rw [← heq]; exact (F.mem_neighborFinset D.z ub).mp (mem_inter.mp hub).1
          · exfalso
            have hub_in : ub ∈ U3.erase u3 := mem_erase.mpr ⟨heq, hubU3⟩
            have hsame_pair : ∀ a ∈ U3.erase u3, ∀ b ∈ U3.erase u3, F.neighborFinset a ∩ D.R = F.neighborFinset b ∩ D.R :=
              fun a ha b hb => (hU3_other a ha).trans (hU3_other b hb).symm
            have hev : (F.neighborFinset D.z ∩ U3.erase u3).card = 0 ∨ (F.neighborFinset D.z ∩ U3.erase u3).card = 2 :=
              D.even_deg_pair_U ((erase_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _)))
                (by change (U3.erase u3).card = 2; rw [card_erase_of_mem hu3, hU3_card]) hsame_pair hzV
            have hpos : 0 < (F.neighborFinset D.z ∩ U3.erase u3).card :=
              card_pos.mpr ⟨ub, mem_inter.mpr ⟨(mem_inter.mp hub).1, hub_in⟩⟩
            have h2' : (F.neighborFinset D.z ∩ U3.erase u3).card = 2 := hev.resolve_left (by omega)
            have hle := card_le_card (inter_subset_inter Subset.rfl ((erase_subset _ _).trans (filter_subset _ _)) :
              F.neighborFinset D.z ∩ U3.erase u3 ⊆ F.neighborFinset D.z ∩ D.Uact)
            omega
        have hw_V : (F.neighborFinset w ∩ D.Vp).card ≤ 1 := by
          have hsub : F.neighborFinset w ∩ D.Vp ⊆ V4 := fun v hv => by
            have wv := (F.mem_neighborFinset w v).mp (mem_inter.mp hv).1
            have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
              card_pos.mpr ⟨w, mem_inter.mpr ⟨(F.mem_neighborFinset v w).mpr wv.symm, hwR⟩⟩⟩
            rw [← hV_part] at hvA'
            rcases mem_union.mp hvA' with h34 | hvz
            · exact (mem_union.mp h34).resolve_left fun hv3 => hw_noV3 v hv3 wv.symm
            · exfalso; rw [mem_singleton.mp hvz] at wv
              exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu3).1).1 hzV).mp hz_u3.symm)
                hw_u3 (mem_inter.mpr ⟨(F.mem_neighborFinset D.z w).mpr wv.symm, hwR⟩)
          exact (card_le_card hsub).trans_eq hV4_1
        have := D.dV_ge2 hwR; omega
      · change V4.card = 0 at hV4_0
        have hw_V : (F.neighborFinset w ∩ D.Vp).card ≤ 1 := by
          have hsub : F.neighborFinset w ∩ D.Vp ⊆ {D.z} := fun v hv => by
            have wv := (F.mem_neighborFinset w v).mp (mem_inter.mp hv).1
            have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
              card_pos.mpr ⟨w, mem_inter.mpr ⟨(F.mem_neighborFinset v w).mpr wv.symm, hwR⟩⟩⟩
            rw [← hV_part] at hvA'
            rcases mem_union.mp hvA' with h34 | hvz
            · exfalso; rcases mem_union.mp h34 with hv3 | hv4
              · exact hw_noV3 v hv3 wv.symm
              · rw [card_eq_zero.mp hV4_0] at hv4; exact notMem_empty v hv4
            · exact hvz
          exact (card_le_card hsub).trans_eq (card_singleton D.z)
        have := D.dV_ge2 hwR; omega
  · -- Case 2 (for BOTH E and F!): U4 splits as H1 (2, E1, T1) and H2 (1, E2, T2) (up to swap)!
    have hrem_pos : 0 < (U4 \ H1).card := by
      have hH1sub : H1 ⊆ U4 := filter_subset _ _
      by_contra! h0; exact hH1_all (eq_of_subset_of_card_le hH1sub
        (by have := card_sdiff_of_subset hH1sub; have := card_le_card hH1sub; omega))
    obtain ⟨u2, hu2s⟩ := card_pos.mp hrem_pos
    have hu2 := (mem_sdiff.mp hu2s).1
    have hu2_ne : F.neighborFinset u2 ∩ D.R ≠ F.neighborFinset u1 ∩ D.R := fun eq =>
      (mem_sdiff.mp hu2s).2 (mem_filter.mpr ⟨hu2, eq⟩)
    obtain ⟨hE2_2, hT2_3, hK2, hdich2, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu2).1 (mem_filter.mp hu2).2
    let E2 := F.neighborFinset u2 ∩ D.Vact; change E2.card = 2 at hE2_2
    have hdisE : Disjoint E1 E2 := ((hdich1 u2 (mem_filter.mp hu2).1 (mem_filter.mp hu2).2).resolve_left fun h => hu2_ne h.2).symm
    have hE2_V3 : E2 ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK2 v hv).1, by rw [(hK2 v hv).2, hT2_3]⟩
    let H2 := U4.filter fun u => F.neighborFinset u ∩ D.R = F.neighborFinset u2 ∩ D.R
    have hdisH : Disjoint H1 H2 := Finset.disjoint_left.mpr fun w h1' h2' =>
      hu2_ne ((mem_filter.mp h2').2.symm.trans (mem_filter.mp h1').2)
    have hH12_all : H1 ∪ H2 = U4 := by
      have hH1_ge1 : 1 ≤ H1.card := card_pos.mpr ⟨u1, mem_filter.mpr ⟨hu1, rfl⟩⟩
      have hH2_ge1 : 1 ≤ H2.card := card_pos.mpr ⟨u2, mem_filter.mpr ⟨hu2, rfl⟩⟩
      by_contra hne
      have hlt : (H1 ∪ H2).card < 3 := by
        have hsub : H1 ∪ H2 ⊆ U4 := union_subset (filter_subset _ _) (filter_subset _ _)
        have hle := card_le_card hsub; rw [hU4_card] at hle
        by_contra! h3; exact hne (eq_of_subset_of_card_le hsub (by omega))
      have hH12sub : H1 ∪ H2 ⊆ U4 := union_subset (filter_subset _ _) (filter_subset _ _)
      have hrem : 0 < (U4 \ (H1 ∪ H2)).card := by rw [card_sdiff_of_subset hH12sub]; omega
      obtain ⟨u3, hu3s⟩ := card_pos.mp hrem
      have hu3 := (mem_sdiff.mp hu3s).1
      obtain ⟨hE3_2, hT3_3, hK3, _, _⟩ := D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp hu3).1 (mem_filter.mp hu3).2
      have hd13 : Disjoint E1 (F.neighborFinset u3 ∩ D.Vact) :=
        ((hdich1 u3 (mem_filter.mp hu3).1 (mem_filter.mp hu3).2).resolve_left fun h =>
          (mem_sdiff.mp hu3s).2 (mem_union_left H2 (mem_filter.mpr ⟨hu3, h.2⟩))).symm
      have hd23 : Disjoint E2 (F.neighborFinset u3 ∩ D.Vact) :=
        ((hdich2 u3 (mem_filter.mp hu3).1 (mem_filter.mp hu3).2).resolve_left fun h =>
          (mem_sdiff.mp hu3s).2 (mem_union_right H1 (mem_filter.mpr ⟨hu3, h.2⟩))).symm
      have hE3_V3 : F.neighborFinset u3 ∩ D.Vact ⊆ V3 := fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hK3 v hv).1, by rw [(hK3 v hv).2, hT3_3]⟩
      have hc := card_le_card (union_subset (union_subset hE1_V3 hE2_V3) hE3_V3)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hdisE,
        hE1_2, hE2_2, hE3_2] at hc
      rcases hcases with ⟨_, h4, _⟩ | ⟨_, h5, _⟩
      · change V3.card = 4 at h4; omega
      · change V3.card = 5 at h5; omega
    have hH_sum : H1.card + H2.card = 3 := by rw [← card_union_of_disjoint hdisH, hH12_all, hU4_card]
    have hH1_pos : 1 ≤ H1.card := card_pos.mpr ⟨u1, mem_filter.mpr ⟨hu1, rfl⟩⟩
    have hH2_pos : 1 ≤ H2.card := card_pos.mpr ⟨u2, mem_filter.mpr ⟨hu2, rfl⟩⟩
    have hkill_c2 : ∀ (uA uB : Fin 23) (EA EB HA HB : Finset (Fin 23)),
        uA ∈ U4 → uB ∈ U4 → EA = F.neighborFinset uA ∩ D.Vact → EB = F.neighborFinset uB ∩ D.Vact →
        EA ⊆ V3 → EB ⊆ V3 → Disjoint EA EB → EA.card = 2 → EB.card = 2 →
        HA = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset uA ∩ D.R) →
        HB = U4.filter (fun u => F.neighborFinset u ∩ D.R = F.neighborFinset uB ∩ D.R) →
        Disjoint HA HB → HA ∪ HB = U4 → HA.card = 2 → HB.card = 1 → False := by
      intro uA uB EA EB HA HB huA huB hEA hEB hEAV hEBV hdisE' hEA2 hEB2 hHA hHB hdisH' hHAB hHA2 hHB1
      let TA := D.R \ (F.neighborFinset uA ∩ D.R)
      let TB := D.R \ (F.neighborFinset uB ∩ D.R)
      have hTA3 : TA.card = 3 := by dsimp only [TA]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huA).2]
      have hTB3 : TB.card = 3 := by dsimp only [TB]; rw [card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huB).2]
      obtain ⟨vA0, hvA0⟩ := card_pos.mp (by omega : 0 < EA.card)
      obtain ⟨vB0, hvB0⟩ := card_pos.mp (by omega : 0 < EB.card)
      have hKvA0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huA).1 (mem_filter.mp huA).2).2.2.1 vA0 (hEA ▸ hvA0)
      have hKvB0 := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 vB0 (hEB ▸ hvB0)
      -- vA0 sees HA (2), misses HB (0), so sees 1 vertex u_a of U3; vB0 sees HB (1), misses HA (0), so sees 2 vertices of U3!
      have hvA_U4 : F.neighborFinset vA0 ∩ U4 = HA := by
        ext u; simp only [hHA, mem_inter, mem_filter, mem_neighborFinset]
        constructor
        · rintro ⟨vu, hu4⟩
          have hJu := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_inter.mp (hEA ▸ hvA0)).2).1
            vu.symm (by rw [hKvA0.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huA).2, (mem_filter.mp hu4).2])).2
          rw [hKvA0.2, Finset.sdiff_sdiff_eq_self inter_subset_right] at hJu; exact ⟨hu4, hJu⟩
        · rintro ⟨hu4, heq⟩
          have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp huA).1).1 heq
          have hm : vA0 ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ (hEA ▸ hvA0)
          exact ⟨((F.mem_neighborFinset u vA0).mp (mem_inter.mp hm).1).symm, hu4⟩
      have hvB_U4 : F.neighborFinset vB0 ∩ U4 = HB := by
        ext u; simp only [hHB, mem_inter, mem_filter, mem_neighborFinset]
        constructor
        · rintro ⟨vu, hu4⟩
          have hJu := (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_inter.mp (hEB ▸ hvB0)).2).1
            vu.symm (by rw [hKvB0.2, card_sdiff_of_subset inter_subset_right, D.hR, (mem_filter.mp huB).2, (mem_filter.mp hu4).2])).2
          rw [hKvB0.2, Finset.sdiff_sdiff_eq_self inter_subset_right] at hJu; exact ⟨hu4, hJu⟩
        · rintro ⟨hu4, heq⟩
          have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp hu4).1).1 (mem_filter.mp (mem_filter.mp huB).1).1 heq
          have hm : vB0 ∈ F.neighborFinset u ∩ D.Vact := hsame.symm ▸ (hEB ▸ hvB0)
          exact ⟨((F.mem_neighborFinset u vB0).mp (mem_inter.mp hm).1).symm, hu4⟩
      have hdvA_U3 : (F.neighborFinset vA0 ∩ U3).card = 1 := by
        have hsp := D.dUact_eq hUp6 (mem_filter.mp (hEAV hvA0)).1; rw [(mem_filter.mp (hEAV hvA0)).2.1, (mem_filter.mp (hEAV hvA0)).2.2] at hsp
        have h1' : (F.neighborFinset vA0 ∩ D.Uact).card = (F.neighborFinset vA0 ∩ U3).card + HA.card := by
          conv_lhs => rw [← hU_part, inter_union_distrib_left]
          rw [card_union_of_disjoint (dU34.mono inter_subset_right inter_subset_right), hvA_U4]
        omega
      have hdvB_U3 : (F.neighborFinset vB0 ∩ U3).card = 2 := by
        have hsp := D.dUact_eq hUp6 (mem_filter.mp (hEBV hvB0)).1; rw [(mem_filter.mp (hEBV hvB0)).2.1, (mem_filter.mp (hEBV hvB0)).2.2] at hsp
        have h1' : (F.neighborFinset vB0 ∩ D.Uact).card = (F.neighborFinset vB0 ∩ U3).card + HB.card := by
          conv_lhs => rw [← hU_part, inter_union_distrib_left]
          rw [card_union_of_disjoint (dU34.mono inter_subset_right inter_subset_right), hvB_U4]
        omega
      obtain ⟨ua, hua_eq⟩ := card_eq_one.mp hdvA_U3
      have huaU3 : ua ∈ U3 := (mem_inter.mp (hua_eq.symm ▸ mem_singleton_self ua)).2
      have hvA_ua : F.Adj vA0 ua := (F.mem_neighborFinset vA0 ua).mp (mem_inter.mp (hua_eq.symm ▸ mem_singleton_self ua)).1
      -- Show ua ∉ N(vB0) ∩ U3 (so N(vB0) ∩ U3 = U3.erase ua, and EVERY u ∈ U3 sees either EA or EB!):
      rcases hcases with ⟨hkz4, hV3_4, hV4_1⟩ | ⟨hkz5, hV3_5, hV4_0⟩
      · -- E: V4 = {vs} (size 1), sees a pair F1 ⊆ U3 of identical J = S; cannot contain ua (else EA sees ALL 2 of F1, contradicting hdvA_U3 = 1!),
        -- so F1 = U3.erase ua, and vB0 sees F1 (size 2)! Meanwhile z (d = 1) sees ua (J(ua) = R \ K(z))!
        change V3.card = 4 at hV3_4; change V4.card = 1 at hV4_1
        have hV_part : V3 ∪ V4 ∪ {D.z} = D.Vact := eq_of_subset_of_card_le
          (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (singleton_subset_iff.mpr hzA))
          (by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), card_union_of_disjoint dV34,
              hV3_4, hV4_1, card_singleton, hVp6])
        have hEAB : EA ∪ EB = V3 := eq_of_subset_of_card_le (union_subset hEAV hEBV)
          (by rw [card_union_of_disjoint hdisE', hEA2, hEB2, hV3_4])
        obtain ⟨vs, hvs_eq⟩ := card_eq_one.mp hV4_1
        have hvs : vs ∈ V4 := hvs_eq.symm ▸ mem_singleton_self vs
        obtain ⟨hFs2, hS3, hJs, _, _⟩ := D.v4_nbr_props hUp6 hVp6 (mem_filter.mp hvs).1 (mem_filter.mp hvs).2.1 (mem_filter.mp hvs).2.2
        let F1 := F.neighborFinset vs ∩ D.Uact; change F1.card = 2 at hFs2
        have hF1_U3 : F1 ⊆ U3 := fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, by rw [hJs u hu, hS3]⟩
        have hua_notF1 : ua ∉ F1 := fun huaF => by
          have hev : (F.neighborFinset vA0 ∩ F1).card = 0 ∨ (F.neighborFinset vA0 ∩ F1).card = 2 :=
            D.even_deg_pair_U (hF1_U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hFs2
              (fun a ha b hb => (hJs a ha).trans (hJs b hb).symm) (mem_filter.mp (mem_filter.mp (hEAV hvA0)).1).1
          have hpos : 0 < (F.neighborFinset vA0 ∩ F1).card :=
            card_pos.mpr ⟨ua, mem_inter.mpr ⟨(F.mem_neighborFinset vA0 ua).mpr hvA_ua, huaF⟩⟩
          have h2' : (F.neighborFinset vA0 ∩ F1).card = 2 := hev.resolve_left (by omega)
          have hle := card_le_card (inter_subset_inter Subset.rfl hF1_U3 : F.neighborFinset vA0 ∩ F1 ⊆ F.neighborFinset vA0 ∩ U3)
          omega
        have hF1_eq : F1 = U3.erase ua := eq_of_subset_of_card_le
          (fun u hu => mem_erase.mpr ⟨fun eq => hua_notF1 (eq ▸ hu), hF1_U3 hu⟩)
          (by rw [card_erase_of_mem huaU3, hU3_card, hFs2])
        have hvB_F1 : F.neighborFinset vB0 ∩ U3 = F1 := by
          have hev : (F.neighborFinset vB0 ∩ F1).card = 0 ∨ (F.neighborFinset vB0 ∩ F1).card = 2 :=
            D.even_deg_pair_U (hF1_U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hFs2
              (fun a ha b hb => (hJs a ha).trans (hJs b hb).symm) (mem_filter.mp (mem_filter.mp (hEBV hvB0)).1).1
          have h2' : (F.neighborFinset vB0 ∩ F1).card = 2 := hev.resolve_left fun h0' => by
            have hsub : F.neighborFinset vB0 ∩ U3 ⊆ {ua} := fun u hu => by
              by_contra hne
              have huF : u ∈ F1 := hF1_eq.symm ▸ mem_erase.mpr ⟨fun eq => hne (mem_singleton.mpr eq), (mem_inter.mp hu).2⟩
              have := card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, huF⟩⟩; omega
            have hc := card_le_card hsub; rw [card_singleton] at hc; omega
          have hsub : F1 ⊆ F.neighborFinset vB0 ∩ U3 := by
            have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset vB0 ∩ F1 ⊆ F1) (by omega)
            intro u hu; exact mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hu)).1, hF1_U3 hu⟩
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        have hz_ua : F.Adj D.z ua := by
          have hspz := D.dUact_eq hUp6 hzA; rw [hz7, hkz4] at hspz
          obtain ⟨ub, hub⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset D.z ∩ D.Uact).card)
          have hubA := (mem_inter.mp hub).2; rw [← hU_part] at hubA
          have hubU3 : ub ∈ U3 := (mem_union.mp hubA).resolve_right fun hu4 => by
            have := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu4).1).1 hzV
              ((F.mem_neighborFinset D.z ub).mp (mem_inter.mp hub).1).symm
            have := (mem_filter.mp hu4).2; omega
          by_cases heq : ub = ua
          · rw [← heq]; exact (F.mem_neighborFinset D.z ub).mp (mem_inter.mp hub).1
          · exfalso
            have hubF : ub ∈ F1 := hF1_eq.symm ▸ mem_erase.mpr ⟨heq, hubU3⟩
            have hev : (F.neighborFinset D.z ∩ F1).card = 0 ∨ (F.neighborFinset D.z ∩ F1).card = 2 :=
              D.even_deg_pair_U (hF1_U3.trans ((filter_subset _ _).trans (filter_subset _ _))) hFs2
                (fun a ha b hb => (hJs a ha).trans (hJs b hb).symm) hzV
            have hpos : 0 < (F.neighborFinset D.z ∩ F1).card := card_pos.mpr ⟨ub, mem_inter.mpr ⟨(mem_inter.mp hub).1, hubF⟩⟩
            have h2' : (F.neighborFinset D.z ∩ F1).card = 2 := hev.resolve_left (by omega)
            have hle := card_le_card (inter_subset_inter Subset.rfl (hF1_U3.trans (filter_subset _ _)) :
              F.neighborFinset D.z ∩ F1 ⊆ F.neighborFinset D.z ∩ D.Uact)
            omega
        have hJua_eq : F.neighborFinset ua ∩ D.R = D.R \ (F.neighborFinset D.z ∩ D.R) :=
          (D.compl_of_sum7 (mem_filter.mp (mem_filter.mp huaU3).1).1 hzV hz_ua.symm
            (by rw [(mem_filter.mp huaU3).2, hkz4])).2
        have hdisT : Disjoint TA TB := Finset.disjoint_left.mpr fun x hxA hxB => by
          have hxR := (mem_sdiff.mp hxA).1
          have h0U : (F.neighborFinset x ∩ D.U).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have xu := (F.mem_neighborFinset x u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩⟩⟩
            rw [← hU_part] at huA'
            rcases mem_union.mp huA' with hu3 | hu4
            · by_cases heq : u = ua
              · subst heq
                exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp huaU3).1).1
                  (mem_filter.mp (mem_filter.mp (hEAV hvA0)).1).1).mp hvA_ua.symm)
                  (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) (by rw [hKvA0.2]; exact hxA)
              · have huF : u ∈ F1 := hF1_eq.symm ▸ mem_erase.mpr ⟨heq, hu3⟩
                have hvBu := (F.mem_neighborFinset vB0 u).mp (mem_inter.mp (hvB_F1.symm ▸ huF)).1
                exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu3).1).1
                  (mem_filter.mp (mem_filter.mp (hEBV hvB0)).1).1).mp hvBu.symm)
                  (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) (by rw [hKvB0.2]; exact hxB)
            · rw [← hHAB] at hu4
              rcases mem_union.mp hu4 with h1' | h2'
              · rw [hHA] at h1'; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp h1').2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩)
              · rw [hHB] at h2'; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp h2').2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩))
          have := D.dU_ge2 hxR; omega
        have hiA : ∀ x ∈ D.R \ TA, ∀ y ∈ D.R \ TA, ¬ F.Adj x y := fun x hx y hy => by
          dsimp only [TA] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
          exact independent_neighbors F D.tf uA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        have hiB : ∀ x ∈ D.R \ TB, ∀ y ∈ D.R \ TB, ¬ F.Adj x y := fun x hx y hy => by
          dsimp only [TB] at hx hy; rw [Finset.sdiff_sdiff_eq_self inter_subset_right] at hx hy
          exact independent_neighbors F D.tf uB x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        obtain ⟨y, hyR, hy_eq, hy_dR0⟩ := D.disjoint_three_sets_y sdiff_subset sdiff_subset hTA3 hTB3 hdisT hiA hiB
        -- e(U, TA) >= 8 on HB (1) + F1 (2, identical S) forces S = TA!
        have hTA_ind : ∀ x ∈ TA, ∀ y ∈ TA, ¬ F.Adj x y := fun x hx y hy => by
          have hx' : x ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hx
          have hy' : y ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hy
          exact independent_neighbors F D.tf vA0 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hS_eq_TA : D.R \ (F.neighborFinset vs ∩ D.R) = TA := by
          obtain ⟨ub, hub⟩ := card_pos.mp (by omega : 0 < F1.card)
          have hJub := hJs ub hub
          have hsub : TA ⊆ F.neighborFinset ub ∩ D.R := by
            by_contra hnot
            have hlt3 : (F.neighborFinset ub ∩ TA).card ≤ 2 := by
              by_contra! hge3
              have heq := eq_of_subset_of_card_le (inter_subset_right : F.neighborFinset ub ∩ TA ⊆ TA) (by omega)
              exact hnot fun x hx => mem_inter.mpr ⟨(mem_inter.mp (heq.symm ▸ hx)).1, sdiff_subset hx⟩
            have hp := D.pinned_U TA sdiff_subset hTA_ind; rw [hTA3] at hp
            have hU_TA : (∑ x ∈ TA, (F.neighborFinset x ∩ D.U).card) = ∑ u ∈ D.Uact, (F.neighborFinset u ∩ TA).card := by
              rw [sum_flip F TA D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
              have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ TA).card) = 0 := sum_eq_zero fun u hu =>
                card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => (mem_sdiff.mp hu).2 (mem_filter.mpr
                  ⟨(mem_sdiff.mp hu).1, card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
              omega
            rw [hU_TA, ← hU_part, sum_union dU34, ← insert_erase huaU3, sum_insert (notMem_erase ua U3),
              ← hF1_eq, ← hHAB, sum_union hdisH'] at hp
            have h0ua : (F.neighborFinset ua ∩ TA).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp huaU3).1).1
                (mem_filter.mp (mem_filter.mp (hEAV hvA0)).1).1).mp hvA_ua.symm)
                (mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩) (by rw [hKvA0.2]; exact (mem_inter.mp hx).2))
            have h0HA : (∑ u ∈ HA, (F.neighborFinset u ∩ TA).card) = 0 := sum_eq_zero fun u hu =>
              card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
                rw [hHA] at hu; exact (mem_sdiff.mp (mem_inter.mp hx).2).2 ((mem_filter.mp hu).2 ▸
                  mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
            have hHB3 : (∑ u ∈ HB, (F.neighborFinset u ∩ TA).card) ≤ 3 := by
              calc _ ≤ ∑ _u ∈ HB, 3 := sum_le_sum fun _ _ => (card_le_card inter_subset_right).trans_eq hTA3
                   _ = 3 := by rw [sum_const, smul_eq_mul, hHB1, one_mul]
            have hF1_4 : (∑ u ∈ F1, (F.neighborFinset u ∩ TA).card) ≤ 4 := by
              calc _ ≤ ∑ _u ∈ F1, 2 := sum_le_sum fun u hu => by
                     have hsame : F.neighborFinset u ∩ TA = F.neighborFinset ub ∩ TA := by
                       ext x; simp only [mem_inter]
                       have heq := (hJs u hu).trans (hJs ub hub).symm
                       exact ⟨fun ⟨hux, hxA⟩ => ⟨(mem_inter.mp (heq ▸ mem_inter.mpr ⟨hux, sdiff_subset hxA⟩)).1, hxA⟩,
                         fun ⟨hux, hxA⟩ => ⟨(mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hux, sdiff_subset hxA⟩)).1, hxA⟩⟩
                     rw [hsame]; exact hlt3
                   _ = 4 := by rw [sum_const, smul_eq_mul, hFs2]
            omega
          rw [← hJub]; exact (eq_of_subset_of_card_le hsub (by rw [hJub, hS3, hTA3])).symm
        -- Check y: d_U(y) <= 3 (U4) + [y ∈ J(ua)], d_V(y) <= 1 (vs) + [y ∈ K(z)], and J(ua) = R \ K(z) => deg(y) <= 5 < 7!
        have hy_notAB : y ∉ TA ∧ y ∉ TB := by
          have hm : y ∈ D.R \ (TA ∪ TB) := hy_eq.symm ▸ mem_singleton_self y
          exact ⟨fun h => (mem_sdiff.mp hm).2 (mem_union_left TB h),
            fun h => (mem_sdiff.mp hm).2 (mem_union_right TA h)⟩
        have hyU_le : (F.neighborFinset y ∩ D.U).card ≤ 3 + if F.Adj ua y then 1 else 0 := by
          have hsub : F.neighborFinset y ∩ D.U ⊆ U4 ∪ (F.neighborFinset y ∩ {ua}) := fun u hu => by
            have yu := (F.mem_neighborFinset y u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩⟩⟩
            rw [← hU_part] at huA'
            rcases mem_union.mp huA' with hu3 | hu4
            · by_cases heq : u = ua
              · exact mem_union_right U4 (mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_singleton.mpr heq⟩)
              · exfalso
                have huF : u ∈ F1 := hF1_eq.symm ▸ mem_erase.mpr ⟨heq, hu3⟩
                have hm : y ∈ F.neighborFinset u ∩ D.R := mem_inter.mpr ⟨(F.mem_neighborFinset u y).mpr yu.symm, hyR⟩
                rw [hJs u huF, hS_eq_TA] at hm; exact hy_notAB.1 hm
            · exact mem_union_left _ hu4
          have hcard_ua : (F.neighborFinset y ∩ {ua}).card = if F.Adj ua y then 1 else 0 := by
            split_ifs with h
            · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset y ua).mpr h.symm)), card_singleton]
            · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => h (mem_singleton.mp (mem_inter.mp hw).2 ▸
                ((F.mem_neighborFinset y w).mp (mem_inter.mp hw).1).symm))
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hU4_card, hcard_ua]))
        have hyV_le : (F.neighborFinset y ∩ D.Vp).card ≤ 1 + if F.Adj D.z y then 1 else 0 := by
          have hsub : F.neighborFinset y ∩ D.Vp ⊆ V4 ∪ (F.neighborFinset y ∩ {D.z}) := fun v hv => by
            have yv := (F.mem_neighborFinset y v).mp (mem_inter.mp hv).1
            have hvA' : v ∈ D.Vact := mem_filter.mpr ⟨(mem_inter.mp hv).2,
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩⟩⟩
            rw [← hV_part] at hvA'
            rcases mem_union.mp hvA' with h34 | hz'
            · rcases mem_union.mp h34 with hv3 | hv4
              · exfalso; rw [← hEAB] at hv3
                rcases mem_union.mp hv3 with ha | hb
                · have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huA).1 (mem_filter.mp huA).2).2.2.1 v (hEA ▸ ha)
                  exact hy_notAB.1 (by dsimp only [TA]; rw [← hKv.2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩)
                · have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huB).1 (mem_filter.mp huB).2).2.2.1 v (hEB ▸ hb)
                  exact hy_notAB.2 (by dsimp only [TB]; rw [← hKv.2]; exact mem_inter.mpr ⟨(F.mem_neighborFinset v y).mpr yv.symm, hyR⟩)
              · exact mem_union_left _ hv4
            · exact mem_union_right V4 (mem_inter.mpr ⟨(mem_inter.mp hv).1, hz'⟩)
          have hcard_z : (F.neighborFinset y ∩ {D.z}).card = if F.Adj D.z y then 1 else 0 := by
            split_ifs with h
            · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((F.mem_neighborFinset y D.z).mpr h.symm)), card_singleton]
            · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => h (mem_singleton.mp (mem_inter.mp hw).2 ▸
                ((F.mem_neighborFinset y w).mp (mem_inter.mp hw).1).symm))
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hV4_1, hcard_z]))
        have hnot_both : ¬ (F.Adj ua y ∧ F.Adj D.z y) := fun ⟨h1', h2'⟩ => by
          have hm : y ∈ F.neighborFinset ua ∩ D.R := mem_inter.mpr ⟨(F.mem_neighborFinset ua y).mpr h1', hyR⟩
          rw [hJua_eq] at hm
          exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(F.mem_neighborFinset D.z y).mpr h2', hyR⟩)
        have hsp_y := D.deg_split y; have hd7_y := (D.hdegR y hyR).2.1 h1
        split_ifs at hyU_le hyV_le <;> omega
      · -- F: V3 has 5th vertex v5 ∈ V3 \ (EA ∪ EB) seeing ALL 3 of U3; ua sees EA (2) + v5 (1) = 3 => ua misses EB =>
        -- EB sees U3.erase ua (2), TA ∩ TB = ∅, e(U, TA) >= 8 => TA ⊆ J(ub) ∪ J(uc), e(U, TB) >= 8 => |TB ∩ J(ua)| >= 2 =>
        -- |⋃ J(U3)| >= 5 disjoint from K(v5) (size 3) inside R (size 7): 5 + 3 <= 7, contradiction!
        change V3.card = 5 at hV3_5; change V4.card = 0 at hV4_0
        have hv5_card : (V3 \ (EA ∪ EB)).card = 1 := by
          rw [card_sdiff_of_subset (union_subset hEAV hEBV), card_union_of_disjoint hdisE', hV3_5, hEA2, hEB2]
        obtain ⟨v5, hv5_eq⟩ := card_eq_one.mp hv5_card
        have hv5_mem : v5 ∈ V3 \ (EA ∪ EB) := hv5_eq.symm ▸ mem_singleton_self v5
        have hv5V3 : v5 ∈ V3 := (mem_sdiff.mp hv5_mem).1
        have hv5_notAB : v5 ∉ EA ∧ v5 ∉ EB :=
          ⟨fun h => (mem_sdiff.mp hv5_mem).2 (mem_union_left EB h), fun h => (mem_sdiff.mp hv5_mem).2 (mem_union_right EA h)⟩
        have hv5_U3 : F.neighborFinset v5 ∩ D.Uact = U3 := by
          have hsub : F.neighborFinset v5 ∩ D.Uact ⊆ U3 := fun u hu => by
            have huA' := (mem_inter.mp hu).2; rw [← hU_part] at huA'
            refine (mem_union.mp huA').resolve_right fun hu4 => ?_
            rw [← hHAB] at hu4
            rcases mem_union.mp hu4 with hha | hhb
            · rw [hHA] at hha
              have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp (mem_filter.mp hha).1).1).1
                (mem_filter.mp (mem_filter.mp huA).1).1 (mem_filter.mp hha).2
              exact hv5_notAB.1 (hEA.symm ▸ (hsame ▸ mem_inter.mpr
                ⟨(F.mem_neighborFinset u v5).mpr ((F.mem_neighborFinset v5 u).mp (mem_inter.mp hu).1).symm, (mem_filter.mp hv5V3).1⟩))
            · rw [hHB] at hhb
              have hsame := D.same_J_same_NV (mem_filter.mp (mem_filter.mp (mem_filter.mp hhb).1).1).1
                (mem_filter.mp (mem_filter.mp huB).1).1 (mem_filter.mp hhb).2
              exact hv5_notAB.2 (hEB.symm ▸ (hsame ▸ mem_inter.mpr
                ⟨(F.mem_neighborFinset u v5).mpr ((F.mem_neighborFinset v5 u).mp (mem_inter.mp hu).1).symm, (mem_filter.mp hv5V3).1⟩))
          have hsp := D.dUact_eq hUp6 (mem_filter.mp hv5V3).1; rw [(mem_filter.mp hv5V3).2.1, (mem_filter.mp hv5V3).2.2] at hsp
          exact eq_of_subset_of_card_le hsub (by omega)
        -- ua already sees ALL 2 of EA and v5 (total 3 = d_{Vact}(ua)), so ua misses vB0!
        have hua_not_vB0 : ¬ F.Adj ua vB0 := fun h => by
          have hEA_sub : EA ⊆ F.neighborFinset ua ∩ D.Vact := fun v hv => by
            have hKv := (D.u4_nbr_props hUp6 hVp6 hnoz (mem_filter.mp huA).1 (mem_filter.mp huA).2).2.2.1 v (hEA ▸ hv)
            have hsame := D.same_K_same_NU (mem_filter.mp (mem_inter.mp (hEA ▸ hv)).2).1 (mem_filter.mp (mem_inter.mp (hEA ▸ hvA0)).2).1
              (hKv.2.trans hKvA0.2.symm)
            have hm : ua ∈ F.neighborFinset v ∩ D.Uact := hsame.symm ▸ mem_inter.mpr ⟨(F.mem_neighborFinset vA0 ua).mpr hvA_ua, (mem_filter.mp huaU3).1⟩
            exact mem_inter.mpr ⟨(F.mem_neighborFinset ua v).mpr ((F.mem_neighborFinset v ua).mp (mem_inter.mp hm).1).symm,
              (mem_inter.mp (hEA ▸ hv)).2⟩
          have hsub4 : insert vB0 (insert v5 EA) ⊆ F.neighborFinset ua ∩ D.Vact :=
            insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset ua vB0).mpr h, (mem_filter.mp (hEBV hvB0)).1⟩)
              (insert_subset (mem_inter.mpr ⟨(F.mem_neighborFinset ua v5).mpr
                ((F.mem_neighborFinset v5 ua).mp (mem_inter.mp (hv5_U3.symm ▸ huaU3)).1).symm, (mem_filter.mp hv5V3).1⟩) hEA_sub)
          have hvB0_not : vB0 ∉ insert v5 EA := fun hm => by
            rcases mem_insert.mp hm with rfl | hEA'
            · exact hv5_notAB.2 hvB0
            · exact Finset.disjoint_left.mp hdisE' hEA' hvB0
          have hc := card_le_card hsub4
          rw [card_insert_of_notMem hvB0_not, card_insert_of_notMem hv5_notAB.1, hEA2] at hc
          have hsp := D.dVact_eq hVp6 (mem_filter.mp huaU3).1; rw [(mem_filter.mp huaU3).2] at hsp; omega
        have hvB_eq : F.neighborFinset vB0 ∩ U3 = U3.erase ua := eq_of_subset_of_card_le
          (fun u hu => mem_erase.mpr ⟨fun eq => hua_not_vB0 (eq ▸ ((F.mem_neighborFinset vB0 u).mp (mem_inter.mp hu).1).symm), (mem_inter.mp hu).2⟩)
          (by rw [card_erase_of_mem huaU3, hU3_card, hdvB_U3])
        have hdisT : Disjoint TA TB := Finset.disjoint_left.mpr fun x hxA hxB => by
          have hxR := (mem_sdiff.mp hxA).1
          have h0U : (F.neighborFinset x ∩ D.U).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have xu := (F.mem_neighborFinset x u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩⟩⟩
            rw [← hU_part] at huA'
            rcases mem_union.mp huA' with hu3 | hu4
            · by_cases heq : u = ua
              · subst heq
                exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp huaU3).1).1
                  (mem_filter.mp (mem_filter.mp (hEAV hvA0)).1).1).mp hvA_ua.symm)
                  (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) (by rw [hKvA0.2]; exact hxA)
              · have hu_in : u ∈ F.neighborFinset vB0 ∩ U3 := hvB_eq.symm ▸ mem_erase.mpr ⟨heq, hu3⟩
                exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp hu3).1).1
                  (mem_filter.mp (mem_filter.mp (hEBV hvB0)).1).1).mp ((F.mem_neighborFinset vB0 u).mp (mem_inter.mp hu_in).1).symm)
                  (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩) (by rw [hKvB0.2]; exact hxB)
            · rw [← hHAB] at hu4
              rcases mem_union.mp hu4 with h1' | h2'
              · rw [hHA] at h1'; exact (mem_sdiff.mp hxA).2 ((mem_filter.mp h1').2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩)
              · rw [hHB] at h2'; exact (mem_sdiff.mp hxB).2 ((mem_filter.mp h2').2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, hxR⟩))
          have := D.dU_ge2 hxR; omega
        -- Check K(v5) (size 3) is disjoint from EVERY x ∈ TA (since e(U3.erase ua, TA) >= 5 => every x ∈ TA is hit by U3.erase ua!)
        -- AND disjoint from F.neighborFinset ua ∩ TB (size >= 2, since e(U, TB) >= 8 and HA contributes <= 6!)!
        have hTA_ind : ∀ x ∈ TA, ∀ y ∈ TA, ¬ F.Adj x y := fun x hx y hy => by
          have hx' : x ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hx
          have hy' : y ∈ F.neighborFinset vA0 ∩ D.R := by rw [hKvA0.2]; exact hy
          exact independent_neighbors F D.tf vA0 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hTB_ind : ∀ x ∈ TB, ∀ y ∈ TB, ¬ F.Adj x y := fun x hx y hy => by
          have hx' : x ∈ F.neighborFinset vB0 ∩ D.R := by rw [hKvB0.2]; exact hx
          have hy' : y ∈ F.neighborFinset vB0 ∩ D.R := by rw [hKvB0.2]; exact hy
          exact independent_neighbors F D.tf vB0 x (mem_inter.mp hx').1 y (mem_inter.mp hy').1
        have hTA_hit : ∀ x ∈ TA, ∃ u ∈ U3, F.Adj u x := fun x hx => by
          have hd2 := D.dU_ge2 (sdiff_subset hx)
          -- x ∈ TA is missed by HA (and ua), so ONLY HB (1) + U3.erase ua can hit x => at least 1 in U3!
          by_contra! hno
          have hsub : F.neighborFinset x ∩ D.U ⊆ HB := fun u hu => by
            have xu := (F.mem_neighborFinset x u).mp (mem_inter.mp hu).1
            have huA' : u ∈ D.Uact := mem_filter.mpr ⟨(mem_inter.mp hu).2,
              card_pos.mpr ⟨x, mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩⟩⟩
            rw [← hU_part] at huA'
            have hu4 : u ∈ U4 := (mem_union.mp huA').resolve_left fun hu3 => hno u hu3 xu.symm
            rw [← hHAB] at hu4
            refine (mem_union.mp hu4).resolve_left fun hha => ?_
            rw [hHA] at hha
            exact (mem_sdiff.mp hx).2 ((mem_filter.mp hha).2 ▸ mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr xu.symm, sdiff_subset hx⟩)
          have hc := (card_le_card hsub).trans_eq hHB1; omega
        have hua_TB_ge2 : 2 ≤ (F.neighborFinset ua ∩ TB).card := by
          have hp := D.pinned_U TB sdiff_subset hTB_ind; rw [hTB3] at hp
          have hU_TB : (∑ x ∈ TB, (F.neighborFinset x ∩ D.U).card) = ∑ u ∈ D.Uact, (F.neighborFinset u ∩ TB).card := by
            rw [sum_flip F TB D.U, ← sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _)]
            have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ TB).card) = 0 := sum_eq_zero fun u hu =>
              card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => (mem_sdiff.mp hu).2 (mem_filter.mpr
                ⟨(mem_sdiff.mp hu).1, card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩⟩⟩))
            omega
          rw [hU_TB, ← hU_part, sum_union dU34, ← insert_erase huaU3, sum_insert (notMem_erase ua U3),
            ← hHAB, sum_union hdisH'] at hp
          have h0er : (∑ u ∈ U3.erase ua, (F.neighborFinset u ∩ TB).card) = 0 := sum_eq_zero fun u hu =>
            card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
              have hu_in : u ∈ F.neighborFinset vB0 ∩ U3 := hvB_eq.symm ▸ hu
              exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hu)).1).1
                (mem_filter.mp (mem_filter.mp (hEBV hvB0)).1).1).mp ((F.mem_neighborFinset vB0 u).mp (mem_inter.mp hu_in).1).symm)
                (mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩) (by rw [hKvB0.2]; exact (mem_inter.mp hx).2))
          have h0HB : (∑ u ∈ HB, (F.neighborFinset u ∩ TB).card) = 0 := sum_eq_zero fun u hu =>
            card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
              rw [hHB] at hu; exact (mem_sdiff.mp (mem_inter.mp hx).2).2 ((mem_filter.mp hu).2 ▸
                mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩))
          have hHA6 : (∑ u ∈ HA, (F.neighborFinset u ∩ TB).card) ≤ 6 := by
            calc _ ≤ ∑ _u ∈ HA, 3 := sum_le_sum fun _ _ => (card_le_card inter_subset_right).trans_eq hTB3
                 _ = 6 := by rw [sum_const, smul_eq_mul, hHA2]
          omega
        -- Now TA (3), F.neighborFinset ua ∩ TB (>= 2), and F.neighborFinset v5 ∩ D.R (3) are PAIRWISE DISJOINT subsets of D.R (7)!
        have hd1 : Disjoint TA (F.neighborFinset ua ∩ TB) := hdisT.mono_right inter_subset_right
        have hd2 : Disjoint TA (F.neighborFinset v5 ∩ D.R) := Finset.disjoint_left.mpr fun x hxA hxv5 => by
          obtain ⟨u, huU3, hux⟩ := hTA_hit x hxA
          have hv5u := (F.mem_neighborFinset v5 u).mp (mem_inter.mp (hv5_U3.symm ▸ huU3)).1
          exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp huU3).1).1
            (mem_filter.mp (mem_filter.mp hv5V3).1).1).mp hv5u.symm)
            (mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr hux, sdiff_subset hxA⟩) hxv5
        have hd3 : Disjoint (F.neighborFinset ua ∩ TB) (F.neighborFinset v5 ∩ D.R) := Finset.disjoint_left.mpr fun x hxu hxv5 => by
          have hv5u := (F.mem_neighborFinset v5 ua).mp (mem_inter.mp (hv5_U3.symm ▸ huaU3)).1
          exact Finset.disjoint_left.mp ((D.adj_disj_R (mem_filter.mp (mem_filter.mp huaU3).1).1
            (mem_filter.mp (mem_filter.mp hv5V3).1).1).mp hv5u.symm)
            (mem_inter.mpr ⟨(mem_inter.mp hxu).1, sdiff_subset (mem_inter.mp hxu).2⟩) hxv5
        have hsub_tot : TA ∪ (F.neighborFinset ua ∩ TB) ∪ (F.neighborFinset v5 ∩ D.R) ⊆ D.R :=
          union_subset (union_subset sdiff_subset (inter_subset_right.trans sdiff_subset)) inter_subset_right
        have htot := card_le_card hsub_tot
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd2, hd3⟩), card_union_of_disjoint hd1,
          hTA3, (mem_filter.mp hv5V3).2.2, D.hR] at htot
        omega
    rcases show (H1.card = 2 ∧ H2.card = 1) ∨ (H1.card = 1 ∧ H2.card = 2) by omega with ⟨h2, h1'⟩ | ⟨h1', h2⟩
    · exact hkill_c2 u1 u2 E1 E2 H1 H2 hu1 hu2 rfl rfl hE1_V3 hE2_V3 hdisE hE1_2 hE2_2 rfl rfl hdisH hH12_all h2 h1'
    · exact hkill_c2 u2 u1 E2 E1 H2 H1 hu2 hu1 rfl rfl hE2_V3 hE1_V3 hdisE.symm hE2_2 hE1_2 rfl rfl hdisH.symm
        (union_comm H2 H1 ▸ hH12_all) h2 h1'

/- Master Regime 2 (eps = 1, |Uact| = 6, |Vact| = 6, dR in {3, 4}) dispatcher -/
lemma r7_66_eps1_false (D : R7Data F) (h1 : D.eps = 1) (hUp6 : D.Uact.card = 6) (hVp6 : D.Vact.card = 6)
    {dR : ℕ} (hdR : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.R).card) = 2 * dR)
    (heV : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.Vp).card) + dR = 24)
    (heU : (∑ x ∈ D.R, (F.neighborFinset x ∩ D.U).card) + dR = 25)
    (hd3 : 3 ≤ dR) (hd4 : dR ≤ 4) : False := by
  obtain ⟨hzV, hz7, hrest, hzpos⟩ := D.hdegV1 h1
  have hzA : D.z ∈ D.Vact := mem_filter.mpr ⟨hzV, hzpos⟩
  obtain ⟨hUle5, hVle5⟩ := D.no_six_set_dR3 hdR heV (by rw [h1]; exact heU) hd3
  have hU_vals : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 3 ∨
      (F.neighborFinset u ∩ D.R).card = 4 ∨ (F.neighborFinset u ∩ D.R).card = 5 := fun u hu => by
    have hge3 := (D.hU3 (mem_filter.mp hu).1).resolve_left (by have := (mem_filter.mp hu).2; omega)
    have hle5 := hUle5 u hu; omega
  have hV_vals : ∀ v ∈ D.Vact, v ≠ D.z →
      (F.neighborFinset v ∩ D.R).card = 3 ∨ (F.neighborFinset v ∩ D.R).card = 4 := fun v hv hne => by
    have hvd8 := hrest v (mem_filter.mp hv).1 hne
    have hge3 := (D.hV3 (mem_filter.mp hv).1 hvd8).resolve_left (by have := (mem_filter.mp hv).2; omega)
    have hle5 := hVle5 v hv hvd8
    have hne5 : (F.neighborFinset v ∩ D.R).card ≠ 5 := fun h5 => by
      have hsp := D.dUact_eq hUp6 hv; rw [hvd8, h5] at hsp
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (F.neighborFinset v ∩ D.Uact).card)
      have huA := (mem_inter.mp hu).2
      have hu3 := (D.hU3 (mem_filter.mp huA).1).resolve_left (by have := (mem_filter.mp huA).2; omega)
      have hle7 := D.disj_sum_le7 (mem_filter.mp huA).1 (mem_filter.mp hv).1
        ((F.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm
      omega
    omega
  have hU5_z : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 5 → F.neighborFinset u ∩ D.Vact = {D.z} := fun u hu h5 => by
    have hsub : F.neighborFinset u ∩ D.Vact ⊆ {D.z} := fun v hv => by
      by_contra hne
      have hvA := (mem_inter.mp hv).2
      have hv34 := hV_vals v hvA (fun eq => hne (mem_singleton.mpr eq))
      have hle7 := D.disj_sum_le7 (mem_filter.mp hu).1 (mem_filter.mp hvA).1
        ((F.mem_neighborFinset u v).mp (mem_inter.mp hv).1)
      omega
    have hsp := D.dVact_eq hVp6 hu; rw [h5] at hsp
    exact eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)
  let U3 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 3
  let U4 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 4
  let U5 := D.Uact.filter fun u => (F.neighborFinset u ∩ D.R).card = 5
  let V3 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 3
  let V4 := D.Vact.filter fun v => F.degree v = 8 ∧ (F.neighborFinset v ∩ D.R).card = 4
  have hU_part : U3 ∪ U4 ∪ U5 = D.Uact := by
    ext u; simp only [U3, U4, U5, mem_union, mem_filter]
    exact ⟨fun h => h.elim (fun h' => h'.elim And.left And.left) And.left,
      fun hu => by rcases hU_vals u hu with h | h | h; exact Or.inl (Or.inl ⟨hu, h⟩); exact Or.inl (Or.inr ⟨hu, h⟩); exact Or.inr ⟨hu, h⟩⟩
  have dU34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have dU35 : Disjoint U3 U5 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have dU45 : Disjoint U4 U5 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
  have hU_tot : U3.card + U4.card + U5.card = 6 := by
    rw [← hUp6, ← hU_part, card_union_of_disjoint (disjoint_union_left.mpr ⟨dU35, dU45⟩), card_union_of_disjoint dU34]
  have hU_bal : U4.card + 2 * U5.card + dR = 7 := by
    have hsum : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) + dR = 25 := by
      have hsp := sum_sdiff (show D.Uact ⊆ D.U from filter_subset _ _) (f := fun u => (F.neighborFinset u ∩ D.R).card)
      rw [← sum_flip F D.R D.U] at hsp
      have h0' : (∑ u ∈ D.U \ D.Uact, (F.neighborFinset u ∩ D.R).card) = 0 := sum_eq_zero fun u hu => by
        by_contra hne; exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, Nat.pos_of_ne_zero hne⟩)
      omega
    have hs : (∑ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card) = 3 * U3.card + 4 * U4.card + 5 * U5.card := by
      rw [← hU_part, sum_union (disjoint_union_left.mpr ⟨dU35, dU45⟩), sum_union dU34]
      have s3 : (∑ u ∈ U3, (F.neighborFinset u ∩ D.R).card) = 3 * U3.card := by
        calc _ = ∑ _u ∈ U3, 3 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
             _ = 3 * U3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s4 : (∑ u ∈ U4, (F.neighborFinset u ∩ D.R).card) = 4 * U4.card := by
        calc _ = ∑ _u ∈ U4, 4 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
             _ = 4 * U4.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s5 : (∑ u ∈ U5, (F.neighborFinset u ∩ D.R).card) = 5 * U5.card := by
        calc _ = ∑ _u ∈ U5, 5 := sum_congr rfl fun u hu => (mem_filter.mp hu).2
             _ = 5 * U5.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hV_part : V3 ∪ V4 ∪ {D.z} = D.Vact := by
    ext v; simp only [V3, V4, mem_union, mem_filter, mem_singleton]
    constructor
    · rintro ((⟨hv, _, _⟩ | ⟨hv, _, _⟩) | rfl); exact hv; exact hv; exact hzA
    · intro hv; by_cases eq : v = D.z
      · exact Or.inr eq
      · rcases hV_vals v hv eq with h3 | h4
        · exact Or.inl (Or.inl ⟨hv, hrest v (mem_filter.mp hv).1 eq, h3⟩)
        · exact Or.inl (Or.inr ⟨hv, hrest v (mem_filter.mp hv).1 eq, h4⟩)
  have dV34 : Disjoint V3 V4 := Finset.disjoint_left.mpr fun _ h1' h2' => by have := (mem_filter.mp h1').2.2; have := (mem_filter.mp h2').2.2; omega
  have dV3z : Disjoint V3 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have dV4z : Disjoint V4 {D.z} := Finset.disjoint_left.mpr fun _ h1' h2' => by rw [mem_singleton.mp h2'] at h1'; have := (mem_filter.mp h1').2.1; omega
  have hV_tot : V3.card + V4.card = 5 := by
    have hc : (V3 ∪ V4 ∪ {D.z}).card = 6 := by rw [hV_part, hVp6]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), card_union_of_disjoint dV34, card_singleton] at hc; omega
  have hV_bal : V4.card + (F.neighborFinset D.z ∩ D.R).card + dR = 9 := by
    have hsum : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) + dR = 24 := by
      have hsp := sum_sdiff (show D.Vact ⊆ D.Vp from filter_subset _ _) (f := fun v => (F.neighborFinset v ∩ D.R).card)
      rw [← sum_flip F D.R D.Vp] at hsp
      have h0' : (∑ v ∈ D.Vp \ D.Vact, (F.neighborFinset v ∩ D.R).card) = 0 := sum_eq_zero fun v hv => by
        by_contra hne; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, Nat.pos_of_ne_zero hne⟩)
      omega
    have hs : (∑ v ∈ D.Vact, (F.neighborFinset v ∩ D.R).card) = 3 * V3.card + 4 * V4.card + (F.neighborFinset D.z ∩ D.R).card := by
      rw [← hV_part, sum_union (disjoint_union_left.mpr ⟨dV3z, dV4z⟩), sum_union dV34, sum_singleton]
      have s3 : (∑ v ∈ V3, (F.neighborFinset v ∩ D.R).card) = 3 * V3.card := by
        calc _ = ∑ _v ∈ V3, 3 := sum_congr rfl fun v hv => (mem_filter.mp hv).2.2
             _ = 3 * V3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s4 : (∑ v ∈ V4, (F.neighborFinset v ∩ D.R).card) = 4 * V4.card := by
        calc _ = ∑ _v ∈ V4, 4 := sum_congr rfl fun v hv => (mem_filter.mp hv).2.2
             _ = 4 * V4.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hkz_le5 : (F.neighborFinset D.z ∩ D.R).card ≤ 5 := by have := D.dUact_eq hUp6 hzA; rw [hz7] at this; omega
  have hU5_kz2 : 0 < U5.card → (F.neighborFinset D.z ∩ D.R).card ≤ 2 := fun hpos => by
    obtain ⟨u5, hu5⟩ := card_pos.mp hpos
    have hu5z : F.Adj u5 D.z := (F.mem_neighborFinset u5 D.z).mp
      (mem_inter.mp ((hU5_z u5 (mem_filter.mp hu5).1 (mem_filter.mp hu5).2).symm ▸ mem_singleton_self D.z)).1
    have hle7 := D.disj_sum_le7 (mem_filter.mp (mem_filter.mp hu5).1).1 hzV hu5z
    have := (mem_filter.mp hu5).2; omega
  by_cases hV4_ge4 : 4 ≤ V4.card
  · exact D.eps1_v4_ge4_false h1 hUp6 hVp6 hdR hU_vals hV_vals hU5_z (by omega) hV4_ge4 hU_bal hV_bal
  -- Now V4 <= 3!
  rcases show dR = 3 ∨ dR = 4 by omega with rfl | rfl
  · -- dR = 3, V4 <= 3 => kz >= 3 => U5 = 0 => U4 = 4, U3 = 2!
    -- If kz in {3, 4}, V3 <= 3, contradicting u4_ge4_split (4 <= V3)! So kz = 5, V4 = 1, V3 = 4 (Tuple B)!
    have hkz_ge3 : 3 ≤ (F.neighborFinset D.z ∩ D.R).card := by omega
    have hU5_0 : U5.card = 0 := by by_contra hne; have := hU5_kz2 (by omega); omega
    have hU4_4 : U4.card = 4 := by omega
    have hU3_2 : U3.card = 2 := by omega
    by_cases hkz5 : (F.neighborFinset D.z ∩ D.R).card = 5
    · exact D.eps1_dR3_B_false h1 hUp6 hVp6 hkz5 hU3_2 hU4_4 (by show V3.card = 4; omega) (by show V4.card = 1; omega)
    · have hnoz : ∀ u ∈ D.Uact, (F.neighborFinset u ∩ D.R).card = 4 →
          ∀ v ∈ F.neighborFinset u ∩ D.Vact, F.degree v = 8 := fun u hu hu4 v hv => by
        by_cases eq : v = D.z
        · subst eq
          by_cases h3 : (F.neighborFinset D.z ∩ D.R).card = 3
          · exact (D.no_u4_adj_z_kz3 h1 hUp6 hVp6 h3 hu hu4 ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hv).1)).elim
          · have := D.disj_sum_le7 (mem_filter.mp hu).1 hzV ((F.mem_neighborFinset u D.z).mp (mem_inter.mp hv).1); omega
        · exact hrest v (mem_filter.mp (mem_inter.mp hv).2).1 eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV3_4, _⟩ := D.u4_ge4_split hUp6 hVp6 hnoz U4 rfl (by omega)
      change 4 ≤ V3.card at hV3_4; omega
  · -- dR = 4, V4 <= 3 => kz in {2, 3, 4, 5}!
    by_cases hU5_0 : U5.card = 0
    · -- U5 = 0 => U4 = 3, U3 = 3!
      have hU4_3 : U4.card = 3 := by omega
      have hU3_3 : U3.card = 3 := by omega
      rcases show (F.neighborFinset D.z ∩ D.R).card = 2 ∨ (F.neighborFinset D.z ∩ D.R).card = 3 ∨
          (F.neighborFinset D.z ∩ D.R).card = 4 ∨ (F.neighborFinset D.z ∩ D.R).card = 5 by omega with hkz | hkz | hkz | hkz
      · exact D.eps1_dR4_67_false h1 hUp6 hVp6 hU3_3 hU4_3 (Or.inl ⟨hkz, by show V3.card = 2; omega, by show V4.card = 3; omega⟩)
      · exact D.eps1_dR4_67_false h1 hUp6 hVp6 hU3_3 hU4_3 (Or.inr ⟨hkz, by show V3.card = 3; omega, by show V4.card = 2; omega⟩)
      · exact D.eps1_dR4_EF_false h1 hUp6 hVp6 hdR heV hU3_3 hU4_3 (Or.inl ⟨hkz, by show V3.card = 4; omega, by show V4.card = 1; omega⟩)
      · exact D.eps1_dR4_EF_false h1 hUp6 hVp6 hdR heV hU3_3 hU4_3 (Or.inr ⟨hkz, by show V3.card = 5; omega, by show V4.card = 0; omega⟩)
    · -- U5 = 1 => kz = 2, U4 = 1, U3 = 4, V4 = 3, V3 = 2 (Tuple D)!
      have hkz2 : (F.neighborFinset D.z ∩ D.R).card = 2 := by have := hU5_kz2 (by omega); omega
      exact D.eps1_dR4_D_false h1 hUp6 hVp6 hkz2 hU5_z (by show U3.card = 4; omega) (by show U4.card = 1; omega)
        (by show U5.card = 1; omega) (by show V3.card = 2; omega) (by show V4.card = 3; omega)


lemma r7_false (D : R7Data F) : False := by
  obtain ⟨dR, hdR, heV, heU⟩ := D.edge_counts
  obtain ⟨hUp6, hVp6, h02, h13, hd4⟩ := D.reduce_to_66 hdR heV heU
  rcases D.heps with h0 | h1
  · exact D.r7_66_eps0_false h0 hUp6 hVp6 hdR heV (by rw [h0, add_zero] at heU; exact heU) (h02 h0) hd4
  · exact D.r7_66_eps1_false h1 hUp6 hVp6 hdR heV (by rw [h1] at heU; exact heU) (h13 h1) hd4

end R7Data

end H2Proof

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro F _ U V L ind tf sat deg8 bad width he88 dis hU hV ui vi hUV8 hv0 hrule hLdeg hgain hV3
  open SimpleGraph Finset in
  have hdegU : ∀ u ∈ U, F.degree u = 8 := fun u hu => (hUV8 u).mp (mem_union_left V hu)
  have hdegV : ∀ v ∈ V, F.degree v = 8 := fun v hv => (hUV8 v).mp (mem_union_right U hv)
  have hsum_all : (∑ x : Fin 23, F.degree x) = 176 := by
    rw [F.sum_degrees_eq_twice_card_edges, he88]
  rcases show V.card = 8 ∨ V.card = 7 by omega with hV8 | hV7
  · -- Regime 3 (|V| = 8, |L| = 7, eps = 0)
    have hL7 : L.card = 7 := by
      dsimp only [L]; rw [card_compl, Fintype.card_fin, card_union_of_disjoint dis, hU, hV8]
    have hsumL : (∑ x ∈ (U ∪ V)ᶜ, F.degree x) = 48 := by
      have htot := sum_add_sum_compl (U ∪ V) (fun x => F.degree x)
      have hUV128 : (∑ x ∈ U ∪ V, F.degree x) = 128 := by
        calc _ = ∑ _x ∈ U ∪ V, 8 := sum_congr rfl fun x hx => (hUV8 x).mp hx
             _ = 128 := by rw [sum_const, smul_eq_mul, card_union_of_disjoint dis, hU, hV8]
      omega
    let D : H2Proof.R7Data F := {
      U := U, Vp := V, eps := 0, z := 0,
      tf := tf, sat := sat, bad := bad, width := width,
      dis := dis, hU := hU, hVp := hV8, ui := ui, vi := vi,
      hdegU := hdegU, heps := Or.inl rfl,
      hdegV0 := fun _ => hdegV,
      hdegV1 := fun h => by omega,
      hdegR := fun x hx => by
        have hxL := hLdeg x hx; rw [hL7] at hxL
        exact ⟨fun _ => by omega, fun h => by omega, hxL.2⟩,
      hsumR := hsumL
    }
    exact D.r7_false
  · -- |V| = 7, |L| = 8: split on |Z0| where Z0 = {x in L | ∀ v in V, ¬ F.Adj v x}!
    have hL8 : L.card = 8 := by
      dsimp only [L]; rw [card_compl, Fintype.card_fin, card_union_of_disjoint dis, hU, hV7]
    have hdegL7 : ∀ x ∈ (U ∪ V)ᶜ, F.degree x = 7 := fun x hx => by
      have hxL := hLdeg x hx; rw [hL8] at hxL; omega
    let Z0 := (U ∪ V)ᶜ.filter fun x => ∀ v ∈ V, ¬ F.Adj v x
    by_cases hZ0 : Z0.card = 0
    · -- Regime 1: every x in L has a neighbor in V!
      have hcover : ∀ x ∈ (U ∪ V)ᶜ, ∃ v ∈ V, F.Adj v x := fun x hx => by
        by_contra! hall
        have hm : x ∈ Z0 := mem_filter.mpr ⟨hx, hall⟩
        have := card_pos.mpr ⟨x, hm⟩; omega
      exact H2Proof.regime1_false F U V tf bad width dis hU hV7 ui vi hdegU hdegV hv0 hrule
        hdegL7 (fun T hT ti => (hgain T hT ti).2 hL8) hV3 hcover
    · by_cases hZ2 : 2 ≤ Z0.card
      · -- |Z0| >= 2: l_minus_r_ge2_false!
        obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp (by omega : 1 < Z0.card)
        exact H2Proof.l_minus_r_ge2_false F U V bad width dis hU hV7 ui vi
          (fun x hx => (hdegL7 x hx).le) z1 z2 (mem_filter.mp hz1).1 (mem_filter.mp hz2).1
          hne (mem_filter.mp hz1).2 (mem_filter.mp hz2).2
      · -- Regime 2 (|Z0| = 1): Vp = insert z V, |R| = 7, eps = 1!
        have hZ1 : Z0.card = 1 := by omega
        obtain ⟨z, hz_eq⟩ := card_eq_one.mp hZ1
        have hz_mem : z ∈ Z0 := hz_eq.symm ▸ mem_singleton_self z
        have hzL : z ∈ (U ∪ V)ᶜ := (mem_filter.mp hz_mem).1
        have hz_noV : ∀ v ∈ V, ¬ F.Adj v z := (mem_filter.mp hz_mem).2
        have hz_notU : z ∉ U := fun h => mem_compl.mp hzL (mem_union_left V h)
        have hz_notV : z ∉ V := fun h => mem_compl.mp hzL (mem_union_right U h)
        let Vp := insert z V
        have hdis' : Disjoint U Vp := disjoint_insert_right.mpr ⟨hz_notU, dis⟩
        have hVp8 : Vp.card = 8 := by rw [card_insert_of_notMem hz_notV, hV7]
        have hvi' : ∀ x ∈ Vp, ∀ y ∈ Vp, ¬ F.Adj x y := fun x hx y hy xy => by
          rcases mem_insert.mp hx with rfl | hxV <;> rcases mem_insert.mp hy with rfl | hyV
          · exact F.ne_of_adj xy rfl
          · exact hz_noV y hyV xy.symm
          · exact hz_noV x hxV xy
          · exact vi x hxV y hyV xy
        have hR_sub : (U ∪ Vp)ᶜ ⊆ (U ∪ V)ᶜ := fun x hx => mem_compl.mpr fun h =>
          mem_compl.mp hx (by
            rcases mem_union.mp h with hu | hv
            · exact mem_union_left _ hu
            · exact mem_union_right _ (mem_insert_of_mem hv))
        have hR7 : (U ∪ Vp)ᶜ.card = 7 := by
          rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdis', hU, hVp8]
        have hsumR : (∑ x ∈ (U ∪ Vp)ᶜ, F.degree x) = 49 := by
          calc _ = ∑ _x ∈ (U ∪ Vp)ᶜ, 7 := sum_congr rfl fun x hx => hdegL7 x (hR_sub hx)
               _ = 49 := by rw [sum_const, smul_eq_mul, hR7]
        have hz_posR : 1 ≤ (F.neighborFinset z ∩ (U ∪ Vp)ᶜ).card := by
          by_contra! h0
          have h0' : (F.neighborFinset z ∩ (U ∪ Vp)ᶜ).card = 0 := by omega
          have h0V : (F.neighborFinset z ∩ Vp).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
            hvi' z (mem_insert_self z V) v (mem_inter.mp hv).2 ((F.mem_neighborFinset z v).mp (mem_inter.mp hv).1))
          have hsp := H2Proof.deg_split_three F U Vp hdis' z
          have hdz7 := hdegL7 z hzL
          have hzU7 : (F.neighborFinset z ∩ U).card = 7 := by omega
          have hrem : 0 < (U \ (F.neighborFinset z ∩ U)).card := by
            rw [card_sdiff_of_subset inter_subset_right, hU, hzU7]; decide
          obtain ⟨u0, hu0⟩ := card_pos.mp hrem
          have hu0U := (mem_sdiff.mp hu0).1
          have hne : z ≠ u0 := fun eq => hz_notU (eq ▸ hu0U)
          have hno : ¬ F.Adj z u0 := fun adj => (mem_sdiff.mp hu0).2
            (mem_inter.mpr ⟨(F.mem_neighborFinset z u0).mpr adj, hu0U⟩)
          obtain ⟨w, hzw, hu0w⟩ := sat z u0 hne hno
          have hwU : w ∈ U := by
            by_contra hw_notU
            by_cases hwVp : w ∈ Vp
            · exact hvi' z (mem_insert_self z V) w hwVp hzw
            · have hwR : w ∈ (U ∪ Vp)ᶜ := mem_compl.mpr fun h => (mem_union.mp h).elim hw_notU hwVp
              have := card_pos.mpr ⟨w, mem_inter.mpr ⟨(F.mem_neighborFinset z w).mpr hzw, hwR⟩⟩; omega
          exact ui u0 hu0U w hwU hu0w
        let D : H2Proof.R7Data F := {
          U := U, Vp := Vp, eps := 1, z := z,
          tf := tf, sat := sat, bad := bad, width := width,
          dis := hdis', hU := hU, hVp := hVp8, ui := ui, vi := hvi',
          hdegU := hdegU, heps := Or.inr rfl,
          hdegV0 := fun h => by omega,
          hdegV1 := fun _ => ⟨mem_insert_self z V, hdegL7 z hzL, fun v hv hne =>
            hdegV v ((mem_insert.mp hv).resolve_left hne), hz_posR⟩,
          hdegR := fun x hx => ⟨fun h => by omega, fun _ => hdegL7 x (hR_sub hx), (hdegL7 x (hR_sub hx)).le⟩,
          hsumR := hsumR
        }
        exact D.r7_false
