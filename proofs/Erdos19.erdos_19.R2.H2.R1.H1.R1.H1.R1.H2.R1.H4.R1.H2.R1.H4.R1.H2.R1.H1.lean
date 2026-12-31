import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-! Step A: Feasible 6-star matching for Cone m in {10, 11}. -/

open Finset
open scoped Classical

open private
  BaseHyp BaseHyp.size BaseHyp.linear BaseHyp.covers BaseHyp.maxSize
  BaseHyp.cone BaseHyp.supp11 BaseHyp.m_ge10 BaseHyp.m_le11
  triple_card_eq3 deg_pair_add_two_triple
  pair_mem_of_not_in_triple sum_choose_two_triples_le
  Compatible Compatible.mk Compatible.pairs Compatible.matching Compatible.avoids Compatible.unique
  r_bounds_m10_11 SCol6 mem_SCol6
  SCol6_card SCol6_sub_V11
  SCol6_inter_le_four count_SCol6_eq_deg
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

private abbrev P_deg_pair_add_two_triple := @deg_pair_add_two_triple
private abbrev P_sum_choose_two_triples_le := @sum_choose_two_triples_le
private abbrev P_r_bounds_m10_11 := @r_bounds_m10_11
private abbrev P_count_SCol6_eq_deg := @count_SCol6_eq_deg
private abbrev P_SCol6_sub_V11 := @SCol6_sub_V11
private abbrev P_SCol6_card := @SCol6_card
private abbrev P_pair_mem_of_not_in_triple := @pair_mem_of_not_in_triple
private abbrev P_triple_card_eq3 := @triple_card_eq3

namespace E19H2H4H2H1

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev TSet (L : Space) : Space := L.filter fun b => 3 ≤ b.card
private abbrev PSet (L : Space) : Space := L.filter fun b => b.card = 2
private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1
private abbrev V11 (v₀ : Point) : Block := univ.erase v₀
private abbrev Absorbed {k : ℕ} (N : Fin k → Space) : Space := univ.biUnion N

private lemma deg_pair_add_two_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (v : Point) :
    deg (PSet L) v + 2 * deg (TSet L) v = 11 :=
  @P_deg_pair_add_two_triple L hsize hlin hcov hmax v

private lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
    ∑ a ∈ K, (a ∩ U).card.choose 2 ≤ U.card.choose 2 :=
  @P_sum_choose_two_triples_le K hlin U

private lemma r_bounds_m10_11 {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    R₁.card ≤ 3 ∧
    (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) :=
  @P_r_bounds_m10_11 L v₀ hlin hmax hv₀ hsupp11 hm10 hm11

private lemma count_SCol6_eq_deg {L : Space}
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (v : Point) :
    (univ.filter fun γ : Fin 6 => v ∈ SCol6 c γ).card = deg (TSet L) v :=
  @P_count_SCol6_eq_deg L c hc v

private lemma SCol6_sub_V11 {L : Space} {v₀ : Point} (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2) {c : ↑(TSet L) → Fin 6} (γ : Fin 6) :
    SCol6 c γ ⊆ V11 v₀ :=
  @P_SCol6_sub_V11 L v₀ hmax hv₀ c γ

private lemma SCol6_card {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (γ : Fin 6) :
    (SCol6 c γ).card = 3 * ((TSet L).attach.filter fun A => c A = γ).card :=
  @P_SCol6_card L hmax c hc γ

private lemma pair_mem_of_not_in_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Point} (huv : u ≠ v) (hno : ∀ t ∈ TSet L, ¬ ({u, v} : Block) ⊆ t) :
    ({u, v} : Block) ∈ PSet L :=
  @P_pair_mem_of_not_in_triple L hsize hlin hcov u v huv hno

private lemma triple_card_eq3 {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {t : Block} (ht : t ∈ TSet L) : t.card = 3 :=
  @P_triple_card_eq3 L hmax t ht

/- Part 3B helpers: addEdgeN, untouched_R1_step0, untouched_R1_step1, uncov_R2_two_choices -/

private def addEdgeN (N : Fin 6 → Space) (γ : Fin 6) (e : Block) : Fin 6 → Space :=
  fun i => if i = γ then insert e (N i) else N i

private lemma absorbed_addEdgeN (N : Fin 6 → Space) (γ : Fin 6) (e : Block) :
    Absorbed (addEdgeN N γ e) = insert e (Absorbed N) := by
  ext x; simp only [Absorbed, addEdgeN, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i = γ
    · subst h; simp only [↓reduceIte, mem_insert] at hi
      rcases hi with rfl | hi; exact Or.inl rfl; exact Or.inr ⟨i, hi⟩
    · simp only [h, ↓reduceIte] at hi; exact Or.inr ⟨i, hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨γ, by simp⟩
    · by_cases h : i = γ
      · subst h; exact ⟨i, by simp [hi]⟩
      · exact ⟨i, by simp [h, hi]⟩

private lemma deg_absorbed_addEdgeN {N : Fin 6 → Space} {γ : Fin 6} {e : Block}
    (heNot : e ∉ Absorbed N) (v : Point) :
    deg (Absorbed (addEdgeN N γ e)) v = deg (Absorbed N) v + if v ∈ e then 1 else 0 := by
  rw [absorbed_addEdgeN]
  by_cases hve : v ∈ e
  · rw [if_pos hve]
    have hfilt : (insert e (Absorbed N)).filter (fun a => v ∈ a) =
        insert e ((Absorbed N).filter (fun a => v ∈ a)) := by
      ext a; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨rfl | ha, hva⟩; exact Or.inl rfl; exact Or.inr ⟨ha, hva⟩
      · rintro (rfl | ⟨ha, hva⟩); exact ⟨Or.inl rfl, hve⟩; exact ⟨Or.inr ha, hva⟩
    rw [deg, deg, hfilt, card_insert_of_notMem (fun hm => heNot (mem_filter.mp hm).1)]
  · rw [if_neg hve]
    have hfilt : (insert e (Absorbed N)).filter (fun a => v ∈ a) =
        (Absorbed N).filter (fun a => v ∈ a) := by
      ext a; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨rfl | ha, hva⟩; exact absurd hva hve; exact ⟨ha, hva⟩
      · rintro ⟨ha, hva⟩; exact ⟨Or.inr ha, hva⟩
    rw [deg, deg, hfilt]; omega

private lemma hall_three_4sets (F₁ F₂ F₃ : Finset (Fin 6))
    (h1 : F₁.card = 4) (h2 : F₂.card = 4) (h3 : F₃.card = 4) :
    ∃ γ₁₂ γ₁₃ γ₂₃ : Fin 6, γ₁₂ ≠ γ₁₃ ∧ γ₁₂ ≠ γ₂₃ ∧ γ₁₃ ≠ γ₂₃ ∧
      γ₁₂ ∈ F₁ ∩ F₂ ∧ γ₁₃ ∈ F₁ ∩ F₃ ∧ γ₂₃ ∈ F₂ ∩ F₃ := by
  have hi12 : 2 ≤ (F₁ ∩ F₂).card := by
    have := card_union_add_card_inter F₁ F₂
    have : (F₁ ∪ F₂).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
    omega
  have hi13 : 2 ≤ (F₁ ∩ F₃).card := by
    have := card_union_add_card_inter F₁ F₃
    have : (F₁ ∪ F₃).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
    omega
  have hi23 : 2 ≤ (F₂ ∩ F₃).card := by
    have := card_union_add_card_inter F₂ F₃
    have : (F₂ ∪ F₃).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
    omega
  let U := (F₁ ∩ F₂) ∪ (F₁ ∩ F₃) ∪ (F₂ ∩ F₃)
  have hU3 : 3 ≤ U.card := by
    by_contra hlt
    have hsum : ∑ γ : Fin 6, ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) = 12 := by
      simp only [sum_add_distrib, sum_boole, Nat.cast_id]
      have hf : ∀ F : Finset (Fin 6), (univ.filter fun γ => γ ∈ F).card = F.card := fun F => by
        congr 1; ext γ; simp
      rw [hf F₁, hf F₂, hf F₃, h1, h2, h3]
    have hle : ∑ γ : Fin 6, ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) ≤
        3 * U.card + 1 * (univ \ U).card := by
      have hsp : ∑ γ ∈ (univ : Finset (Fin 6)), ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) =
          ∑ γ ∈ U, ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) +
          ∑ γ ∈ univ \ U, ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
      rw [hsp]
      have ha : ∑ γ ∈ U, ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) ≤ 3 * U.card := by
        calc _ ≤ ∑ _γ ∈ U, 3 := sum_le_sum fun γ _ => by split_ifs <;> omega
          _ = 3 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hb : ∑ γ ∈ univ \ U, ((if γ ∈ F₁ then 1 else 0) + (if γ ∈ F₂ then 1 else 0) + (if γ ∈ F₃ then 1 else 0)) ≤ 1 * (univ \ U).card := by
        calc _ ≤ ∑ _γ ∈ univ \ U, 1 := sum_le_sum fun γ hγ => by
              have hnot := (mem_sdiff.mp hγ).2
              by_cases c1 : γ ∈ F₁ <;> by_cases c2 : γ ∈ F₂ <;> by_cases c3 : γ ∈ F₃ <;> simp [c1, c2, c3]
              · exact absurd (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨c1, c2⟩))) hnot
              · exact absurd (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨c1, c2⟩))) hnot
              · exact absurd (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨c1, c3⟩))) hnot
              · exact absurd (mem_union_right _ (mem_inter.mpr ⟨c2, c3⟩)) hnot
          _ = 1 * (univ \ U).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hcomp : (univ \ U).card = 6 - U.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha12⟩ := card_pos.mp (by omega : 0 < (F₁ ∩ F₂).card)
  have h13_pos : 0 < ((F₁ ∩ F₃).erase a).card := by
    by_cases hm : a ∈ F₁ ∩ F₃; · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨b, hb⟩ := card_pos.mp h13_pos
  have hba : b ≠ a := (mem_erase.mp hb).1; have hb13 : b ∈ F₁ ∩ F₃ := (mem_erase.mp hb).2
  by_cases hc23 : 0 < (((F₂ ∩ F₃).erase a).erase b).card
  · obtain ⟨c, hc⟩ := card_pos.mp hc23
    exact ⟨a, b, c, hba.symm, (mem_erase.mp (mem_erase.mp hc).2).1.symm, (mem_erase.mp hc).1.symm,
           ha12, hb13, (mem_erase.mp (mem_erase.mp hc).2).2⟩
  · -- F₂ ∩ F₃ ⊆ {a, b} (and |F₂ ∩ F₃| ≥ 2), so F₂ ∩ F₃ = {a, b}!
    have h23_sub : F₂ ∩ F₃ ⊆ {a, b} := by
      intro x hx; by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
      have : x ∈ ((F₂ ∩ F₃).erase a).erase b := mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hx⟩⟩
      exact hc23 (card_pos.mpr ⟨x, this⟩)
    have h23_eq : F₂ ∩ F₃ = {a, b} := eq_of_subset_of_card_le h23_sub (by rw [card_pair hba.symm]; omega)
    have ha23 : a ∈ F₂ ∩ F₃ := h23_eq ▸ by simp
    have hb23 : b ∈ F₂ ∩ F₃ := h23_eq ▸ by simp
    -- Since |U| ≥ 3, there is c ∈ U \ {a, b}!
    have hpos : 0 < (U \ {a, b}).card := by
      have h1 := card_sdiff_add_card_inter U {a, b}
      have h2 : (U ∩ {a, b}).card ≤ ({a, b} : Finset (Fin 6)).card := card_le_card inter_subset_right
      rw [card_pair hba.symm] at h2; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    have hcU := (mem_sdiff.mp hc).1; have hcnab := (mem_sdiff.mp hc).2
    simp only [mem_insert, mem_singleton, not_or] at hcnab
    rcases mem_union.mp hcU with hc1 | hc23'
    · rcases mem_union.mp hc1 with hc12 | hc13
      · exact ⟨c, b, a, hcnab.2, hcnab.1, hba, hc12, hb13, ha23⟩
      · exact ⟨a, c, b, Ne.symm hcnab.1, hba.symm, hcnab.2, ha12, hc13, hb23⟩
    · rw [h23_eq, mem_insert, mem_singleton] at hc23'
      rcases hc23' with h | h; exact absurd h hcnab.1; exact absurd h hcnab.2

private lemma addEdgeN_compat {L : Space} {c : ↑(TSet L) → Fin 6}
    {N : Fin 6 → Space} (hN : Compatible L c N) {γ : Fin 6} {e : Block}
    (heP : e ∈ PSet L) (heNot : e ∉ Absorbed N)
    (hdisjS : Disjoint e (SCol6 c γ))
    (hdisjN : ∀ f ∈ N γ, Disjoint e f) :
    Compatible L c (addEdgeN N γ e) := by
  refine Compatible.mk ?_ ?_ ?_ ?_
  · intro i x hx; dsimp only [addEdgeN] at hx
    split_ifs at hx with h
    · rcases mem_insert.mp hx with rfl | hx; exact heP; exact (Compatible.pairs hN) i hx
    · exact (Compatible.pairs hN) i hx
  · intro i e₁ h1 e₂ h2 hne; dsimp only [addEdgeN] at h1 h2
    split_ifs at h1 h2 with h
    · subst h
      rcases mem_insert.mp h1 with h1e | h1 <;> rcases mem_insert.mp h2 with h2e | h2
      · exact absurd (h1e.trans h2e.symm) hne
      · rw [h1e]; exact hdisjN e₂ h2
      · rw [h2e]; exact (hdisjN e₁ h1).symm
      · exact (Compatible.matching hN) i e₁ h1 e₂ h2 hne
    · exact (Compatible.matching hN) i e₁ h1 e₂ h2 hne
  · intro A x hx; dsimp only [addEdgeN] at hx
    split_ifs at hx with h
    · rcases mem_insert.mp hx with rfl | hx
      · exact (disjoint_left.mpr fun z hze hzA =>
          disjoint_left.mp hdisjS hze (mem_SCol6.mpr ⟨A, h, hzA⟩)).symm
      · exact (Compatible.avoids hN) A x hx
    · exact (Compatible.avoids hN) A x hx
  · intro i j hij; rw [disjoint_left]; intro x hx1 hx2
    dsimp only [addEdgeN] at hx1 hx2
    by_cases hi : i = γ <;> by_cases hj : j = γ
    · exact hij (hi.trans hj.symm)
    · subst hi; simp only [↓reduceIte, hj] at hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hx1
      · exact heNot (mem_biUnion.mpr ⟨j, mem_univ _, hx2⟩)
      · exact disjoint_left.mp ((Compatible.unique hN) i j hij) hx1 hx2
    · subst hj; simp only [↓reduceIte, hi] at hx1 hx2
      rcases mem_insert.mp hx2 with rfl | hx2
      · exact heNot (mem_biUnion.mpr ⟨i, mem_univ _, hx1⟩)
      · exact disjoint_left.mp ((Compatible.unique hN) i j hij) hx1 hx2
    · simp only [hi, hj, ↓reduceIte] at hx1 hx2
      exact disjoint_left.mp ((Compatible.unique hN) i j hij) hx1 hx2

private lemma deg_sdiff_addEdgeN {L : Space} {N : Fin 6 → Space}
    (_hNsub : Absorbed N ⊆ PSet L) {γ : Fin 6} {e : Block}
    (heP : e ∈ PSet L) (heNot : e ∉ Absorbed N) (v : Point) :
    deg (PSet L \ Absorbed (addEdgeN N γ e)) v =
      if v ∈ e then deg (PSet L \ Absorbed N) v - 1 else deg (PSet L \ Absorbed N) v := by
  rw [absorbed_addEdgeN]
  have h1 : PSet L \ insert e (Absorbed N) = (PSet L \ Absorbed N).erase e := by
    ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
  have heIn : e ∈ PSet L \ Absorbed N := mem_sdiff.mpr ⟨heP, heNot⟩
  rw [h1]
  by_cases hve : v ∈ e
  · rw [if_pos hve]
    have hfilt : ((PSet L \ Absorbed N).erase e).filter (fun a => v ∈ a) =
        ((PSet L \ Absorbed N).filter (fun a => v ∈ a)).erase e := by
      ext a; simp only [mem_filter, mem_erase]; tauto
    rw [deg, deg, hfilt, card_erase_of_mem (mem_filter.mpr ⟨heIn, hve⟩)]
  · rw [if_neg hve]
    have hfilt : ((PSet L \ Absorbed N).erase e).filter (fun a => v ∈ a) =
        (PSet L \ Absorbed N).filter (fun a => v ∈ a) := by
      ext a; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, ha⟩, hva⟩ => ⟨ha, hva⟩, fun ⟨ha, hva⟩ => ⟨⟨fun h => hve (h ▸ hva), ha⟩, hva⟩⟩
    rw [deg, deg, hfilt]

private lemma deg_sdiff_add_absorbed {L : Space} {N : Fin 6 → Space}
    (hNsub : Absorbed N ⊆ PSet L) (v : Point) :
    deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := by
  have h1 : (PSet L \ Absorbed N).filter (fun e => v ∈ e) =
      (PSet L).filter (fun e => v ∈ e) \ (Absorbed N).filter (fun e => v ∈ e) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have h2 : (Absorbed N).filter (fun e => v ∈ e) ⊆ (PSet L).filter (fun e => v ∈ e) :=
    filter_subset_filter _ hNsub
  rw [deg, deg, deg, h1, card_sdiff_of_subset h2]
  have := card_le_card h2; omega

private lemma addEdgeN_mem_of_mem {N : Fin 6 → Space} {γ i : Fin 6} {e f : Block}
    (hf : f ∈ N i) : f ∈ addEdgeN N γ e i := by
  dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem hf; exact hf

private lemma addEdgeN_eq_of_ne {N : Fin 6 → Space} {γ i : Fin 6} {e : Block}
    (hne : i ≠ γ) : addEdgeN N γ e i = N i := by
  dsimp only [addEdgeN]; rw [if_neg hne]


/- Part 3B Step A: build_feas_k6 -/

private lemma untouched_R1_step0 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space}
    {u : Point} (huV11 : u ∈ V11 v₀) (hdu1 : deg (TSet L) u = 1)
    (hN_u : ∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e)
    {γ : Fin 6} (huγ : u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ)) :
    ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u,
      ({u, z} : Block) ∈ PSet L \ Absorbed N := by
  let Av := ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc6 : (SCol6 c γ).card ≤ 6 := by rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hAv_ge3 : 3 ≤ Av.card := by
    rw [card_erase_of_mem huγ, card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]
    omega
  obtain ⟨t_u, htu_eq⟩ := card_eq_one.mp hdu1
  have htu_mem : t_u ∈ (TSet L).filter (fun t => u ∈ t) := htu_eq ▸ mem_singleton_self t_u
  have htuT : t_u ∈ TSet L := (mem_filter.mp htu_mem).1
  have hutu : u ∈ t_u := (mem_filter.mp htu_mem).2
  have htu_er2 : (t_u.erase u).card = 2 := by rw [card_erase_of_mem hutu, triple_card_eq3 hmax htuT]
  have hpos : 0 < (Av \ t_u.erase u).card := by
    have h1 := card_sdiff_add_card_inter Av (t_u.erase u)
    have h2 : (Av ∩ t_u.erase u).card ≤ (t_u.erase u).card := card_le_card inter_subset_right
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  have hzAv : z ∈ Av := (mem_sdiff.mp hz).1
  have hzn : z ∉ t_u.erase u := (mem_sdiff.mp hz).2
  have hzu : z ≠ u := (mem_erase.mp hzAv).1
  have hzV11 : z ∈ V11 v₀ := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hzAv).2).2).1
  have hzv0 : z ≠ v₀ := (mem_erase.mp hzV11).1
  have huv0 : u ≠ v₀ := (mem_erase.mp huV11).1
  have hP : ({u, z} : Block) ∈ PSet L := by
    refine pair_mem_of_not_in_triple hsize hlin hcov hzu.symm fun t ht hsub => ?_
    have hut : u ∈ t := hsub (by simp); have hzt : z ∈ t := hsub (by simp)
    have hteq : t = t_u := mem_singleton.mp (htu_eq ▸ mem_filter.mpr ⟨ht, hut⟩)
    exact hzn (mem_erase.mpr ⟨hzu, hteq ▸ hzt⟩)
  have hnotN : ({u, z} : Block) ∉ Absorbed N := by
    intro hmem
    have hv0m : v₀ ∈ ({u, z} : Block) := hN_u {u, z} hmem (by simp)
    simp only [mem_insert, mem_singleton] at hv0m
    rcases hv0m with h | h; exact huv0 h.symm; exact hzv0 h.symm
  exact ⟨z, hzAv, mem_sdiff.mpr ⟨hP, hnotN⟩⟩

private lemma untouched_R1_step1_excl {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space}
    {u z₀ : Point} (huV11 : u ∈ V11 v₀) (hdu1 : deg (TSet L) u = 1) (hz0u : z₀ ≠ u)
    (hN_u : ∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ z₀ ∈ e)
    {γ : Fin 6} (huγ : u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ))
    (hexcl : z₀ ∉ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u ∨
             ∃ t ∈ TSet L, u ∈ t ∧ ∃ p ∈ t.erase u, p ∉ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u) :
    ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u,
      ({u, z} : Block) ∈ PSet L \ Absorbed N := by
  let Av := ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc6 : (SCol6 c γ).card ≤ 6 := by rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hAv_ge3 : 3 ≤ Av.card := by
    rw [card_erase_of_mem huγ, card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]
    omega
  obtain ⟨t_u, htu_eq⟩ := card_eq_one.mp hdu1
  have htu_mem : t_u ∈ (TSet L).filter (fun t => u ∈ t) := htu_eq ▸ mem_singleton_self t_u
  have htuT : t_u ∈ TSet L := (mem_filter.mp htu_mem).1
  have hutu : u ∈ t_u := (mem_filter.mp htu_mem).2
  let Bad := insert z₀ (t_u.erase u)
  have hBad_inter_le2 : (Av ∩ Bad).card ≤ 2 := by
    rcases hexcl with hz0out | ⟨t, htT, hut, p, hp, hpout⟩
    · have hsub : Av ∩ Bad ⊆ t_u.erase u := by
        intro x hx; have hxAv := (mem_inter.mp hx).1; have hxB := (mem_inter.mp hx).2
        rcases mem_insert.mp hxB with rfl | hx'
        · exact absurd hxAv hz0out
        · exact hx'
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hutu, triple_card_eq3 hmax htuT])
    · have hteq : t = t_u := mem_singleton.mp (htu_eq ▸ mem_filter.mpr ⟨htT, hut⟩)
      subst hteq
      have hsub : Av ∩ Bad ⊆ Bad.erase p := by
        intro x hx; exact mem_erase.mpr ⟨fun h => hpout (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
      have hpB : p ∈ Bad := mem_insert_of_mem hp
      have hBad_le3 : Bad.card ≤ 3 := (card_insert_le _ _).trans (by rw [card_erase_of_mem hutu, triple_card_eq3 hmax htuT])
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hpB]; omega)
  have hpos : 0 < (Av \ Bad).card := by
    have h1 := card_sdiff_add_card_inter Av Bad
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  have hzAv : z ∈ Av := (mem_sdiff.mp hz).1
  have hznB : z ∉ Bad := (mem_sdiff.mp hz).2
  have hzu : z ≠ u := (mem_erase.mp hzAv).1
  have hzV11 : z ∈ V11 v₀ := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hzAv).2).2).1
  have hzv0 : z ≠ v₀ := (mem_erase.mp hzV11).1
  have huv0 : u ≠ v₀ := (mem_erase.mp huV11).1
  have hP : ({u, z} : Block) ∈ PSet L := by
    refine pair_mem_of_not_in_triple hsize hlin hcov hzu.symm fun t ht hsub => ?_
    have hut : u ∈ t := hsub (by simp); have hzt : z ∈ t := hsub (by simp)
    have hteq : t = t_u := mem_singleton.mp (htu_eq ▸ mem_filter.mpr ⟨ht, hut⟩)
    exact hznB (mem_insert_of_mem (mem_erase.mpr ⟨hzu, hteq ▸ hzt⟩))
  have hnotN : ({u, z} : Block) ∉ Absorbed N := by
    intro hmem
    rcases hN_u {u, z} hmem (by simp) with hv0m | hz0m
    · simp only [mem_insert, mem_singleton] at hv0m
      rcases hv0m with h | h; exact huv0 h.symm; exact hzv0 h.symm
    · simp only [mem_insert, mem_singleton] at hz0m
      rcases hz0m with h | h; exact hz0u h; exact hznB (h ▸ mem_insert_self _ _)
  exact ⟨z, hzAv, mem_sdiff.mpr ⟨hP, hnotN⟩⟩

private lemma untouched_R1_step1 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space}
    {u z₀ : Point} (huV11 : u ∈ V11 v₀) (hdu1 : deg (TSet L) u = 1) (hz0u : z₀ ≠ u)
    (hN_u : ∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ z₀ ∈ e)
    {γ₁ γ₂ : Fin 6} (h12 : γ₁ ≠ γ₂)
    (hu1 : u ∈ (V11 v₀ \ SCol6 c γ₁).erase (w γ₁))
    (hu2 : u ∈ (V11 v₀ \ SCol6 c γ₂).erase (w γ₂)) :
    (∃ z ∈ ((V11 v₀ \ SCol6 c γ₁).erase (w γ₁)).erase u, ({u, z} : Block) ∈ PSet L \ Absorbed N) ∨
    (∃ z ∈ ((V11 v₀ \ SCol6 c γ₂).erase (w γ₂)).erase u, ({u, z} : Block) ∈ PSet L \ Absorbed N) := by
  by_contra hnone; push Not at hnone
  obtain ⟨hnone1, hnone2⟩ := hnone
  obtain ⟨t_u, htu_eq⟩ := card_eq_one.mp hdu1
  have htu_mem : t_u ∈ (TSet L).filter (fun t => u ∈ t) := htu_eq ▸ mem_singleton_self t_u
  have htuT : t_u ∈ TSet L := (mem_filter.mp htu_mem).1
  have hutu : u ∈ t_u := (mem_filter.mp htu_mem).2
  let Bad := insert z₀ (t_u.erase u)
  have hBad_le3 : Bad.card ≤ 3 :=
    (card_insert_le _ _).trans (by rw [card_erase_of_mem hutu, triple_card_eq3 hmax htuT])
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have huv0 : u ≠ v₀ := (mem_erase.mp huV11).1
  have hblocked : ∀ γ : Fin 6, u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) →
      (∀ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u, ({u, z} : Block) ∉ PSet L \ Absorbed N) →
      (SCol6 c γ).card = 6 ∧ Bad.card = 3 ∧ Bad ⊆ V11 v₀ ∧ SCol6 c γ ⊆ V11 v₀ \ insert u Bad := by
    intro γ huγ hno
    let Av := ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u
    have hAv_sub_Bad : Av ⊆ Bad := by
      intro z hz; by_contra hzn
      have hzu : z ≠ u := (mem_erase.mp hz).1
      have hzV11 : z ∈ V11 v₀ := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).1
      have hzv0 : z ≠ v₀ := (mem_erase.mp hzV11).1
      have hP : ({u, z} : Block) ∈ PSet L := by
        refine pair_mem_of_not_in_triple hsize hlin hcov hzu.symm fun t ht hsub => ?_
        have hut : u ∈ t := hsub (by simp); have hzt : z ∈ t := hsub (by simp)
        have hteq : t = t_u := mem_singleton.mp (htu_eq ▸ mem_filter.mpr ⟨ht, hut⟩)
        exact hzn (mem_insert_of_mem (mem_erase.mpr ⟨hzu, hteq ▸ hzt⟩))
      have hnotN : ({u, z} : Block) ∉ Absorbed N := by
        intro hmem
        rcases hN_u {u, z} hmem (by simp) with hv0m | hz0m
        · simp only [mem_insert, mem_singleton] at hv0m
          rcases hv0m with h | h; exact huv0 h.symm; exact hzv0 h.symm
        · simp only [mem_insert, mem_singleton] at hz0m
          rcases hz0m with h | h; exact hz0u h; exact hzn (h ▸ mem_insert_self _ _)
      exact hno z hz (mem_sdiff.mpr ⟨hP, hnotN⟩)
    have hSc_le6 : (SCol6 c γ).card ≤ 6 := by rw [SCol6_card hmax hc γ]; have := hpair γ; omega
    have hAv_card : Av.card = 9 - (SCol6 c γ).card := by
      rw [card_erase_of_mem huγ, card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
    have hAv_leB : Av.card ≤ Bad.card := card_le_card hAv_sub_Bad
    have hSc6 : (SCol6 c γ).card = 6 := by omega
    have hBad3 : Bad.card = 3 := by omega
    have hAv_eq_Bad : Av = Bad := eq_of_subset_of_card_le hAv_sub_Bad (by omega)
    have hBad_sub : Bad ⊆ V11 v₀ := fun x hx => by
      rw [← hAv_eq_Bad] at hx; exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
    refine ⟨hSc6, hBad3, hBad_sub, fun x hx => mem_sdiff.mpr ⟨SCol6_sub_V11 hmax hv₀ γ hx, fun hxB => ?_⟩⟩
    rcases mem_insert.mp hxB with rfl | hxB
    · exact (mem_sdiff.mp (mem_erase.mp huγ).2).2 hx
    · rw [← hAv_eq_Bad] at hxB
      exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hxB).2).2).2 hx
  obtain ⟨hS1_6, hBad3, hBad_sub, hS1_sub⟩ := hblocked γ₁ hu1 hnone1
  obtain ⟨hS2_6, _, _, hS2_sub⟩ := hblocked γ₂ hu2 hnone2
  have hunB : u ∉ Bad := by
    intro hm; rcases mem_insert.mp hm with h | h
    · exact hz0u h.symm
    · exact (mem_erase.mp h).1 rfl
  have huB_sub : insert u Bad ⊆ V11 v₀ := insert_subset huV11 hBad_sub
  have hrem7 : (V11 v₀ \ insert u Bad).card = 7 := by
    rw [card_sdiff_of_subset huB_sub, hW11, card_insert_of_notMem hunB, hBad3]
  have hunion : (SCol6 c γ₁ ∪ SCol6 c γ₂).card ≤ 7 :=
    hrem7 ▸ card_le_card (union_subset hS1_sub hS2_sub)
  have hiu := card_union_add_card_inter (SCol6 c γ₁) (SCol6 c γ₂)
  have hinter4 := SCol6_inter_le_four hlin hpair h12
  omega

private lemma uncov_R2_one_color {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (_hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {v : Point} (hvV11 : v ∈ V11 v₀) (hdv2 : deg (TSet L) v = 2)
    (hvnw : v ∉ univ.image w) :
    ∃ γ : Fin 6, v ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) ∧
      ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v, ({v, z} : Block) ∈ PSet L := by
  by_contra hnone; push Not at hnone
  obtain ⟨t₁, t₂, ht12, htv_eq⟩ := card_eq_two.mp hdv2
  have ht1m : t₁ ∈ (TSet L).filter (fun t => v ∈ t) := htv_eq ▸ by simp
  have ht2m : t₂ ∈ (TSet L).filter (fun t => v ∈ t) := htv_eq ▸ by simp
  have ht1T := (mem_filter.mp ht1m).1; have hvt1 := (mem_filter.mp ht1m).2
  have ht2T := (mem_filter.mp ht2m).1; have hvt2 := (mem_filter.mp ht2m).2
  let Bad := t₁.erase v ∪ t₂.erase v
  have hBad_card : Bad.card = 4 := by
    have hdisj : Disjoint (t₁.erase v) (t₂.erase v) := disjoint_left.mpr fun x h1 h2 => by
      have hxv : x ≠ v := (mem_erase.mp h1).1
      have h2pt : ({x, v} : Block) ⊆ t₁ ∩ t₂ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        · exact mem_inter.mpr ⟨hvt1, hvt2⟩
      have hle := hlin t₁ (mem_filter.mp ht1T).1 t₂ (mem_filter.mp ht2T).1 ht12
      have h2le : 2 ≤ (t₁ ∩ t₂).card := (card_pair hxv).symm ▸ card_le_card h2pt
      omega
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hvt1, card_erase_of_mem hvt2,
        triple_card_eq3 hmax ht1T, triple_card_eq3 hmax ht2T]
  have hBad_sub : Bad ⊆ (V11 v₀).erase v := by
    intro x hx; rw [mem_union] at hx
    rcases hx with h | h
    · have hxne := (mem_erase.mp h).1; have hxt := (mem_erase.mp h).2
      have hxv0 : x ≠ v₀ := fun heq => by have := hv₀ t₁ (mem_filter.mp ht1T).1 (heq ▸ hxt); have := triple_card_eq3 hmax ht1T; omega
      exact mem_erase.mpr ⟨hxne, mem_erase.mpr ⟨hxv0, mem_univ x⟩⟩
    · have hxne := (mem_erase.mp h).1; have hxt := (mem_erase.mp h).2
      have hxv0 : x ≠ v₀ := fun heq => by have := hv₀ t₂ (mem_filter.mp ht2T).1 (heq ▸ hxt); have := triple_card_eq3 hmax ht2T; omega
      exact mem_erase.mpr ⟨hxne, mem_erase.mpr ⟨hxv0, mem_univ x⟩⟩
  let Good := (V11 v₀).erase v \ Bad
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hGood6 : Good.card = 6 := by rw [card_sdiff_of_subset hBad_sub, card_erase_of_mem hvV11, hW11, hBad_card]
  let Fv := univ.filter fun γ : Fin 6 => v ∉ SCol6 c γ
  have hFv4 : Fv.card = 4 := by
    have h1 := count_SCol6_eq_deg hc v
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => v ∈ SCol6 c γ)
    rw [card_univ, Fintype.card_fin, h1, hdv2] at h2
    change 2 + Fv.card = 6 at h2; omega
  -- For EVERY γ ∈ Fv, Good.erase (w γ) ⊆ SCol6 c γ, so (SCol6 c γ ∩ Good).card ≥ 5!
  have hGood_in_S : ∀ γ ∈ Fv, 5 ≤ (SCol6 c γ ∩ Good).card := by
    intro γ hγ
    have hvnS : v ∉ SCol6 c γ := (mem_filter.mp hγ).2
    have hvw : v ≠ w γ := fun h => hvnw (h ▸ mem_image_of_mem w (mem_univ γ))
    have hvγ : v ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) := mem_erase.mpr ⟨hvw, mem_sdiff.mpr ⟨hvV11, hvnS⟩⟩
    have hsub : Good.erase (w γ) ⊆ SCol6 c γ ∩ Good := by
      intro z hz
      have hzw : z ≠ w γ := (mem_erase.mp hz).1
      have hzG : z ∈ Good := (mem_erase.mp hz).2
      have hzv : z ≠ v := (mem_erase.mp (mem_sdiff.mp hzG).1).1
      have hzV11 : z ∈ V11 v₀ := (mem_erase.mp (mem_sdiff.mp hzG).1).2
      have hznB : z ∉ Bad := (mem_sdiff.mp hzG).2
      refine mem_inter.mpr ⟨?_, hzG⟩
      by_contra hznS
      have hzAv : z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v :=
        mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨hzV11, hznS⟩⟩⟩
      have hP : ({v, z} : Block) ∈ PSet L := by
        refine pair_mem_of_not_in_triple hsize hlin hcov hzv.symm fun t ht hsub => ?_
        have hvt : v ∈ t := hsub (by simp); have hzt : z ∈ t := hsub (by simp)
        have htm : t ∈ ({t₁, t₂} : Space) := htv_eq ▸ mem_filter.mpr ⟨ht, hvt⟩
        simp only [mem_insert, mem_singleton] at htm
        rcases htm with rfl | rfl
        · exact hznB (mem_union_left _ (mem_erase.mpr ⟨hzv, hzt⟩))
        · exact hznB (mem_union_right _ (mem_erase.mpr ⟨hzv, hzt⟩))
      exact hnone γ hvγ z hzAv hP
    have hcard := card_le_card hsub
    by_cases hwG : w γ ∈ Good
    · rw [card_erase_of_mem hwG, hGood6] at hcard; omega
    · rw [erase_eq_of_notMem hwG, hGood6] at hcard; omega
  -- Apply 4*k ≤ 6 + k*(k-1) to T_F = triples with color in Fv on Good (card 6): 4*20 = 80 ≤ 6*8 + 6*5 = 78!
  let TF := (TSet L).attach.filter fun A => c A ∈ Fv
  have hTF_le8 : TF.card ≤ 8 := by
    have hpart : TF.card = ∑ γ ∈ Fv, ((TSet L).attach.filter fun A => c A = γ).card := by
      rw [← card_biUnion]
      · congr 1; ext A; simp only [TF, mem_filter, mem_biUnion, mem_attach, true_and]
        exact ⟨fun h => ⟨c A, h, rfl⟩, fun ⟨γ, hγ, heq⟩ => heq ▸ hγ⟩
      · intro γ₁ _ γ₂ _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    calc TF.card = ∑ γ ∈ Fv, ((TSet L).attach.filter fun A => c A = γ).card := hpart
      _ ≤ ∑ _γ ∈ Fv, 2 := sum_le_sum fun γ _ => hpair γ
      _ = 8 := by rw [sum_const, smul_eq_mul, hFv4]
  have hsum_ge20 : 20 ≤ ∑ A ∈ TF, (A.1 ∩ Good).card := by
    have heq : ∑ A ∈ TF, (A.1 ∩ Good).card = ∑ γ ∈ Fv, (SCol6 c γ ∩ Good).card := by
      have hbi : TF = Fv.biUnion (fun γ => (TSet L).attach.filter fun A => c A = γ) := by
        ext A; simp only [TF, mem_filter, mem_biUnion, mem_attach, true_and]
        exact ⟨fun h => ⟨c A, h, rfl⟩, fun ⟨γ, hγ, heq⟩ => heq ▸ hγ⟩
      rw [hbi, sum_biUnion]
      · refine sum_congr rfl fun γ _ => ?_
        have hpd : Set.PairwiseDisjoint (↑((TSet L).attach.filter fun A => c A = γ) : Set ↑(TSet L)) (fun A => A.1 ∩ Good) := by
          intro A hA B hB hne
          exact disjoint_left.mpr fun x hx1 hx2 =>
            hc A B hne ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx1).1, (mem_inter.mp hx2).1⟩⟩
              ((mem_filter.mp (Finset.mem_coe.mp hA)).2.trans (mem_filter.mp (Finset.mem_coe.mp hB)).2.symm)
        have hbu : SCol6 c γ ∩ Good = ((TSet L).attach.filter fun A => c A = γ).biUnion (fun A => A.1 ∩ Good) := by
          ext x; simp only [SCol6, mem_inter, mem_biUnion, mem_filter, mem_attach, true_and]
          exact ⟨fun ⟨⟨A, hA, hxA⟩, hxG⟩ => ⟨A, hA, hxA, hxG⟩, fun ⟨A, hA, hxA, hxG⟩ => ⟨⟨A, hA, hxA⟩, hxG⟩⟩
        rw [hbu, card_biUnion hpd]
      · intro γ₁ _ γ₂ _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [heq]
    calc 20 = ∑ _γ ∈ Fv, 5 := by rw [sum_const, smul_eq_mul, hFv4]
      _ ≤ ∑ γ ∈ Fv, (SCol6 c γ ∩ Good).card := sum_le_sum hGood_in_S
  -- Pair bound on Good (card 6): ∑ A ∈ TF, (A.1 ∩ Good).card.choose 2 ≤ 6.choose 2 = 15!
  let TF_blk := TF.image Subtype.val
  have hTF_sub : TF_blk ⊆ TSet L := by
    intro t ht; obtain ⟨A, _, rfl⟩ := mem_image.mp ht; exact A.2
  have hlinTF : Linear TF_blk := fun a ha b hb hne =>
    hlin a (mem_filter.mp (hTF_sub ha)).1 b (mem_filter.mp (hTF_sub hb)).1 hne
  have hpairG := sum_choose_two_triples_le hlinTF Good
  have himg_sum : ∑ A ∈ TF, (A.1 ∩ Good).card = ∑ t ∈ TF_blk, (t ∩ Good).card :=
    (sum_image (f := fun t => (t ∩ Good).card) (fun _ _ _ _ h => Subtype.ext h)).symm
  have himg_c2 : ∑ A ∈ TF, (A.1 ∩ Good).card.choose 2 = ∑ t ∈ TF_blk, (t ∩ Good).card.choose 2 :=
    (sum_image (f := fun t => (t ∩ Good).card.choose 2) (fun _ _ _ _ h => Subtype.ext h)).symm
  have hcard_blk : TF_blk.card = TF.card := card_image_of_injective _ Subtype.val_injective
  have h4k : ∀ k : ℕ, 4 * k ≤ 6 + 2 * k.choose 2 := fun k => by
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    rw [h2]; rcases k with _ | _ | _ | k
    · omega
    · omega
    · omega
    · have : k + 1 + 1 + 1 - 1 = k + 2 := by omega
      rw [this]; nlinarith
  have hineq : 4 * (∑ t ∈ TF_blk, (t ∩ Good).card) ≤ 6 * TF_blk.card + 2 * ∑ t ∈ TF_blk, (t ∩ Good).card.choose 2 := by
    calc 4 * (∑ t ∈ TF_blk, (t ∩ Good).card)
        = ∑ t ∈ TF_blk, 4 * (t ∩ Good).card := by rw [mul_sum]
      _ ≤ ∑ t ∈ TF_blk, (6 + 2 * (t ∩ Good).card.choose 2) := sum_le_sum fun t _ => h4k _
      _ = (∑ _t ∈ TF_blk, 6) + ∑ t ∈ TF_blk, 2 * (t ∩ Good).card.choose 2 := sum_add_distrib
      _ = 6 * TF_blk.card + 2 * ∑ t ∈ TF_blk, (t ∩ Good).card.choose 2 := by
          rw [sum_const, smul_eq_mul, mul_comm, ← mul_sum]
  rw [hGood6] at hpairG
  have h15 : Nat.choose 6 2 = 15 := by decide
  omega

private lemma uncov_R2_two_colors {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ w ∈ V11 v₀, 1 ≤ deg (TSet L) w)
    (hm10 : (TSet L).card = 10)
    (hr1_0 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 0)
    (hr2_7 : ((V11 v₀).filter fun v => deg (TSet L) v = 2).card = 7)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {v : Point} (hvV11 : v ∈ V11 v₀) (hdv2 : deg (TSet L) v = 2)
    (hvnw : v ∉ univ.image w) (γ_forb : Fin 6) :
    ∃ γ : Fin 6, γ ≠ γ_forb ∧ v ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) ∧
      ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v, ({v, z} : Block) ∈ PSet L := by
  by_contra hnone; push Not at hnone
  obtain ⟨t₁, t₂, ht12, htv_eq⟩ := card_eq_two.mp hdv2
  have ht1m : t₁ ∈ (TSet L).filter (fun t => v ∈ t) := htv_eq ▸ by simp
  have ht2m : t₂ ∈ (TSet L).filter (fun t => v ∈ t) := htv_eq ▸ by simp
  have ht1T := (mem_filter.mp ht1m).1; have hvt1 := (mem_filter.mp ht1m).2
  have ht2T := (mem_filter.mp ht2m).1; have hvt2 := (mem_filter.mp ht2m).2
  let Bad := t₁.erase v ∪ t₂.erase v
  have hBad_card : Bad.card = 4 := by
    have hdisj : Disjoint (t₁.erase v) (t₂.erase v) := disjoint_left.mpr fun x h1 h2 => by
      have hxv : x ≠ v := (mem_erase.mp h1).1
      have h2pt : ({x, v} : Block) ⊆ t₁ ∩ t₂ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        · exact mem_inter.mpr ⟨hvt1, hvt2⟩
      have hle := hlin t₁ (mem_filter.mp ht1T).1 t₂ (mem_filter.mp ht2T).1 ht12
      have h2le : 2 ≤ (t₁ ∩ t₂).card := (card_pair hxv).symm ▸ card_le_card h2pt
      omega
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hvt1, card_erase_of_mem hvt2,
        triple_card_eq3 hmax ht1T, triple_card_eq3 hmax ht2T]
  have hBad_sub : Bad ⊆ (V11 v₀).erase v := by
    intro x hx; rw [mem_union] at hx
    rcases hx with h | h
    · have hxne := (mem_erase.mp h).1; have hxt := (mem_erase.mp h).2
      have hxv0 : x ≠ v₀ := fun heq => by have := hv₀ t₁ (mem_filter.mp ht1T).1 (heq ▸ hxt); have := triple_card_eq3 hmax ht1T; omega
      exact mem_erase.mpr ⟨hxne, mem_erase.mpr ⟨hxv0, mem_univ x⟩⟩
    · have hxne := (mem_erase.mp h).1; have hxt := (mem_erase.mp h).2
      have hxv0 : x ≠ v₀ := fun heq => by have := hv₀ t₂ (mem_filter.mp ht2T).1 (heq ▸ hxt); have := triple_card_eq3 hmax ht2T; omega
      exact mem_erase.mpr ⟨hxne, mem_erase.mpr ⟨hxv0, mem_univ x⟩⟩
  let Good := (V11 v₀).erase v \ Bad
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hGood6 : Good.card = 6 := by rw [card_sdiff_of_subset hBad_sub, card_erase_of_mem hvV11, hW11, hBad_card]
  let Fv := univ.filter fun γ : Fin 6 => v ∉ SCol6 c γ
  have hFv4 : Fv.card = 4 := by
    have h1 := count_SCol6_eq_deg hc v
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => v ∈ SCol6 c γ)
    rw [card_univ, Fintype.card_fin, h1, hdv2] at h2
    change 2 + Fv.card = 6 at h2; omega
  have hF3_ge3 : 3 ≤ (Fv.erase γ_forb).card := by
    by_cases hm : γ_forb ∈ Fv
    · rw [card_erase_of_mem hm, hFv4]
    · rw [erase_eq_of_notMem hm, hFv4]; omega
  obtain ⟨F3, hF3_sub, hF3_card⟩ := exists_subset_card_eq hF3_ge3
  -- Every γ ∈ F3 has Good.erase (w γ) ⊆ SCol6 c γ!
  have hGood_sub_S : ∀ γ ∈ F3, Good.erase (w γ) ⊆ SCol6 c γ := by
    intro γ hγ z hz
    have hγne : γ ≠ γ_forb := (mem_erase.mp (hF3_sub hγ)).1
    have hvnS : v ∉ SCol6 c γ := (mem_filter.mp (mem_erase.mp (hF3_sub hγ)).2).2
    have hvw : v ≠ w γ := fun h => hvnw (h ▸ mem_image_of_mem w (mem_univ γ))
    have hvγ : v ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) := mem_erase.mpr ⟨hvw, mem_sdiff.mpr ⟨hvV11, hvnS⟩⟩
    have hzw : z ≠ w γ := (mem_erase.mp hz).1
    have hzG : z ∈ Good := (mem_erase.mp hz).2
    have hzv : z ≠ v := (mem_erase.mp (mem_sdiff.mp hzG).1).1
    have hzV11 : z ∈ V11 v₀ := (mem_erase.mp (mem_sdiff.mp hzG).1).2
    have hznB : z ∉ Bad := (mem_sdiff.mp hzG).2
    by_contra hznS
    have hzAv : z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v :=
      mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨hzV11, hznS⟩⟩⟩
    have hP : ({v, z} : Block) ∈ PSet L := by
      refine pair_mem_of_not_in_triple hsize hlin hcov hzv.symm fun t ht hsub => ?_
      have hvt : v ∈ t := hsub (by simp); have hzt : z ∈ t := hsub (by simp)
      have htm : t ∈ ({t₁, t₂} : Space) := htv_eq ▸ mem_filter.mpr ⟨ht, hvt⟩
      simp only [mem_insert, mem_singleton] at htm
      rcases htm with rfl | rfl
      · exact hznB (mem_union_left _ (mem_erase.mpr ⟨hzv, hzt⟩))
      · exact hznB (mem_union_right _ (mem_erase.mpr ⟨hzv, hzt⟩))
    exact hnone γ hγne hvγ z hzAv hP
  -- Every γ ∈ F3 MUST have w γ ∈ Good (else Good ⊆ SCol6 c γ, contradicting SCol6_inter_le_four with another γ' ∈ F3!)
  have hw_in_Good : ∀ γ ∈ F3, w γ ∈ Good := by
    intro γ hγ; by_contra hwnG
    have hGsub : Good ⊆ SCol6 c γ := by
      have h1 := hGood_sub_S γ hγ; rw [erase_eq_of_notMem hwnG] at h1; exact h1
    have hpos : 0 < (F3.erase γ).card := by rw [card_erase_of_mem hγ, hF3_card]; omega
    obtain ⟨γ', hγ'⟩ := card_pos.mp hpos
    have hne : γ ≠ γ' := (mem_erase.mp hγ').1.symm
    have hγ'F : γ' ∈ F3 := (mem_erase.mp hγ').2
    have hinter_sub : Good.erase (w γ') ⊆ SCol6 c γ ∩ SCol6 c γ' := fun x hx =>
      mem_inter.mpr ⟨hGsub (mem_of_mem_erase hx), hGood_sub_S γ' hγ'F hx⟩
    have h5 : 5 ≤ (Good.erase (w γ')).card := by
      by_cases hm : w γ' ∈ Good
      · rw [card_erase_of_mem hm, hGood6]
      · rw [erase_eq_of_notMem hm, hGood6]; omega
    have h4 := SCol6_inter_le_four hlin hpair hne
    have := card_le_card hinter_sub; omega
  -- Every γ ∈ F3 has |SCol6 c γ| = 6 (2 triples each, 6 triples total in T3)!
  have hS3_6 : ∀ γ ∈ F3, (SCol6 c γ).card = 6 := by
    intro γ hγ
    have h5 : 5 ≤ (SCol6 c γ).card := by
      calc 5 = (Good.erase (w γ)).card := by rw [card_erase_of_mem (hw_in_Good γ hγ), hGood6]
        _ ≤ (SCol6 c γ).card := card_le_card (hGood_sub_S γ hγ)
    have h1 := SCol6_card hmax hc γ; have h2 := hpair γ; omega
  -- X0 = Good \ F3.image w has card 3, and EVERY x ∈ X0 is in ALL 3 colors of F3!
  let X0 := Good \ F3.image w
  have hF3w_sub : F3.image w ⊆ Good := by
    intro x hx; obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx; exact hw_in_Good γ hγ
  have hX0_3 : X0.card = 3 := by
    rw [card_sdiff_of_subset hF3w_sub, hGood6, card_image_of_injective _ hw_inj, hF3_card]
  have hX0_in_S : ∀ x ∈ X0, ∀ γ ∈ F3, x ∈ SCol6 c γ := by
    intro x hx γ hγ
    have hxG := (mem_sdiff.mp hx).1; have hxn := (mem_sdiff.mp hx).2
    exact hGood_sub_S γ hγ (mem_erase.mpr ⟨fun h => hxn (h ▸ mem_image_of_mem w hγ), hxG⟩)
  -- T3 = triples colored in F3 has card 6, and ∑_{t ∈ T3} (t ∩ X0).card = 9!
  let T3A := (TSet L).attach.filter fun A => c A ∈ F3
  let T3 := T3A.image Subtype.val
  have hT3_sub : T3 ⊆ TSet L := fun t ht => by obtain ⟨A, _, rfl⟩ := mem_image.mp ht; exact A.2
  have hT3_6 : T3.card = 6 := by
    rw [card_image_of_injective _ Subtype.val_injective]
    have hbi : T3A = F3.biUnion (fun γ => (TSet L).attach.filter fun A => c A = γ) := by
      ext A; simp only [T3A, mem_filter, mem_biUnion, mem_attach, true_and]
      exact ⟨fun h => ⟨c A, h, rfl⟩, fun ⟨γ, hγ, heq⟩ => heq ▸ hγ⟩
    rw [hbi, card_biUnion]
    · have h2 : ∀ γ ∈ F3, ((TSet L).attach.filter fun A => c A = γ).card = 2 := fun γ hγ => by
        have := SCol6_card hmax hc γ; have := hS3_6 γ hγ; omega
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, hF3_card]
    · intro γ₁ _ γ₂ _ hne; exact disjoint_left.mpr fun A h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hdeg_T3 : ∀ x ∈ V11 v₀, deg T3 x = (F3.filter fun γ => x ∈ SCol6 c γ).card := by
    intro x _
    have heq : (T3.filter fun t => x ∈ t).card = (T3A.filter fun A => x ∈ A.1).card := by
      have h1 : T3.filter (fun t => x ∈ t) = (T3A.filter fun A => x ∈ A.1).image Subtype.val := by
        ext t; simp only [T3, mem_filter, mem_image]
        exact ⟨fun ⟨⟨A, hA, hAt⟩, hxt⟩ => ⟨A, ⟨hA, hAt ▸ hxt⟩, hAt⟩, fun ⟨A, ⟨hA, hxt⟩, hAt⟩ => ⟨⟨A, hA, hAt⟩, hAt ▸ hxt⟩⟩
      rw [h1, card_image_of_injective _ Subtype.val_injective]
    rw [deg, heq]
    refine card_bij (fun A _ => c A) (fun A hA => ?_) (fun A₁ h1 A₂ h2 hceq => ?_) (fun γ hγ => ?_)
    · have hA1 := (mem_filter.mp hA).1; have hA2 := (mem_filter.mp hA).2
      exact mem_filter.mpr ⟨(mem_filter.mp hA1).2, mem_SCol6.mpr ⟨A, rfl, hA2⟩⟩
    · by_contra hne
      exact hc A₁ A₂ hne ⟨x, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ hceq
    · obtain ⟨A, hcA, hxA⟩ := mem_SCol6.mp (mem_filter.mp hγ).2
      exact ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hcA ▸ (mem_filter.mp hγ).1⟩, hxA⟩, hcA⟩
  have hX0_degT3 : ∀ x ∈ X0, deg T3 x = 3 := by
    intro x hx
    have hxV11 : x ∈ V11 v₀ := (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).2
    rw [hdeg_T3 x hxV11]
    have hfilt : F3.filter (fun γ => x ∈ SCol6 c γ) = F3 := filter_true_of_mem fun γ hγ => hX0_in_S x hx γ hγ
    rw [hfilt, hF3_card]
  have hX0_sub_V11 : X0 ⊆ V11 v₀ := fun x hx => (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).2
  -- By 2k ≤ 2 + 2*(k.choose 2) on T3 and X0 (card 3): ∑_{t ∈ T3} (t ∩ X0).card.choose 2 ≥ 3 = 3.choose 2!
  have hsum_T3_X0 : ∑ t ∈ T3, (t ∩ X0).card = 9 := by
    have hdbl : ∑ x ∈ X0, deg T3 x = ∑ t ∈ T3, (t ∩ X0).card := by
      simp_rw [deg, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]; have heq : X0.filter (fun x => x ∈ t) = t ∩ X0 := by ext x; simp [and_comm]
      rw [heq]
    rw [← hdbl, sum_congr rfl hX0_degT3, sum_const, smul_eq_mul, hX0_3]
  have hc2_T3_ge3 : 3 ≤ ∑ t ∈ T3, (t ∩ X0).card.choose 2 := by
    have h2k : ∀ k : ℕ, 2 * k ≤ 2 + 2 * k.choose 2 := fun k => by
      have h2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      rw [h2]; rcases k with _ | _ | _ | k
      · omega
      · omega
      · omega
      · have hsub1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
        rw [hsub1]; nlinarith
    have hineq : 2 * (∑ t ∈ T3, (t ∩ X0).card) ≤ 2 * T3.card + 2 * ∑ t ∈ T3, (t ∩ X0).card.choose 2 := by
      calc 2 * (∑ t ∈ T3, (t ∩ X0).card)
          = ∑ t ∈ T3, 2 * (t ∩ X0).card := by rw [mul_sum]
        _ ≤ ∑ t ∈ T3, (2 + 2 * (t ∩ X0).card.choose 2) := sum_le_sum fun t _ => h2k _
        _ = (∑ _t ∈ T3, 2) + ∑ t ∈ T3, 2 * (t ∩ X0).card.choose 2 := sum_add_distrib
        _ = 2 * T3.card + 2 * ∑ t ∈ T3, (t ∩ X0).card.choose 2 := by
            rw [sum_const, smul_eq_mul, mul_comm, ← mul_sum]
    omega
  have hlinT : Linear (TSet L) := fun a ha b hb hne => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have hc2_all := sum_choose_two_triples_le hlinT X0
  rw [hX0_3] at hc2_all
  have h3c2 : Nat.choose 3 2 = 3 := by decide
  -- Therefore every triple t ∈ TSet L \ T3 has (t ∩ X0).card ≤ 1!
  have hTrest_le1 : ∀ t ∈ TSet L \ T3, (t ∩ X0).card ≤ 1 := by
    intro t ht; by_contra hgt
    have hc2_pos : 1 ≤ (t ∩ X0).card.choose 2 := by
      have h2 : 2 ≤ (t ∩ X0).card := by omega
      have h1 : Nat.choose 2 2 ≤ (t ∩ X0).card.choose 2 := Nat.choose_le_choose 2 h2
      have h2c2 : Nat.choose 2 2 = 1 := by decide
      omega
    have hsplit : ∑ s ∈ TSet L, (s ∩ X0).card.choose 2 =
        ∑ s ∈ T3, (s ∩ X0).card.choose 2 + ∑ s ∈ TSet L \ T3, (s ∩ X0).card.choose 2 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hT3_sub]
    have hge1 : 1 ≤ ∑ s ∈ TSet L \ T3, (s ∩ X0).card.choose 2 :=
      hc2_pos.trans (single_le_sum (f := fun s => (s ∩ X0).card.choose 2) (fun _ _ => Nat.zero_le _) ht)
    omega
  -- Also t₁, t₂ ∉ T3 and t₁, t₂ are disjoint from X0 (since X0 ⊆ Good is disjoint from Bad ∪ {v})!
  have ht1_notT3 : t₁ ∉ T3 := fun hm => by
    obtain ⟨A, hA, hAt⟩ := mem_image.mp hm
    exact (mem_filter.mp (mem_erase.mp (hF3_sub (mem_filter.mp hA).2)).2).2
      (mem_SCol6.mpr ⟨A, rfl, hAt ▸ hvt1⟩)
  have ht2_notT3 : t₂ ∉ T3 := fun hm => by
    obtain ⟨A, hA, hAt⟩ := mem_image.mp hm
    exact (mem_filter.mp (mem_erase.mp (hF3_sub (mem_filter.mp hA).2)).2).2
      (mem_SCol6.mpr ⟨A, rfl, hAt ▸ hvt2⟩)
  let Trest := (TSet L \ T3) \ {t₁, t₂}
  have ht12_sub : ({t₁, t₂} : Space) ⊆ TSet L \ T3 := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_sdiff.mpr ⟨ht1T, ht1_notT3⟩
    · exact mem_sdiff.mpr ⟨ht2T, ht2_notT3⟩
  have hTrest_card : Trest.card = 2 := by
    rw [card_sdiff_of_subset ht12_sub, card_sdiff_of_subset hT3_sub, hm10, hT3_6, card_pair ht12]
  have hX0_disj_t1 : (t₁ ∩ X0).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
    have hxt := (mem_inter.mp hx).1; have hxG := (mem_sdiff.mp (mem_inter.mp hx).2).1
    have hxv : x ≠ v := (mem_erase.mp (mem_sdiff.mp hxG).1).1
    exact (mem_sdiff.mp hxG).2 (mem_union_left _ (mem_erase.mpr ⟨hxv, hxt⟩)))
  have hX0_disj_t2 : (t₂ ∩ X0).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
    have hxt := (mem_inter.mp hx).1; have hxG := (mem_sdiff.mp (mem_inter.mp hx).2).1
    have hxv : x ≠ v := (mem_erase.mp (mem_sdiff.mp hxG).1).1
    exact (mem_sdiff.mp hxG).2 (mem_union_right _ (mem_erase.mpr ⟨hxv, hxt⟩)))
  -- Sum of deg (TSet L) over X0 is ≤ 9 + 2 = 11!
  have hsum_X0_le11 : ∑ x ∈ X0, deg (TSet L) x ≤ 11 := by
    let T := TSet L
    have hdbl : ∑ x ∈ X0, deg T x = ∑ t ∈ T, (t ∩ X0).card := by
      simp_rw [deg, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]; have heq : X0.filter (fun x => x ∈ t) = t ∩ X0 := by ext x; simp [and_comm]
      rw [heq]
    change ∑ x ∈ X0, deg (TSet L) x = ∑ t ∈ TSet L, (t ∩ X0).card at hdbl
    have hsplit1 : ∑ t ∈ TSet L, (t ∩ X0).card = ∑ t ∈ T3, (t ∩ X0).card + ∑ t ∈ TSet L \ T3, (t ∩ X0).card := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hT3_sub]
    have hsplit2 : ∑ t ∈ TSet L \ T3, (t ∩ X0).card =
        ∑ t ∈ ({t₁, t₂} : Space), (t ∩ X0).card + ∑ t ∈ Trest, (t ∩ X0).card := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset ht12_sub]
    have h12zero : ∑ t ∈ ({t₁, t₂} : Space), (t ∩ X0).card = 0 := by
      rw [sum_pair ht12, hX0_disj_t1, hX0_disj_t2]
    have hrest2 : ∑ t ∈ Trest, (t ∩ X0).card ≤ 2 := by
      calc ∑ t ∈ Trest, (t ∩ X0).card ≤ ∑ _t ∈ Trest, 1 := sum_le_sum fun t ht => hTrest_le1 t (mem_sdiff.mp ht).1
        _ = 2 := by rw [sum_const, smul_eq_mul, hTrest_card]
    omega
  -- Now let Z = V11 v₀ \ insert v X0 (card 7)!
  have hvnX0 : v ∉ X0 := fun hm => (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hm).1).1).1 rfl
  let Z := V11 v₀ \ insert v X0
  have hvX0_sub : insert v X0 ⊆ V11 v₀ := insert_subset hvV11 hX0_sub_V11
  have hZ7 : Z.card = 7 := by rw [card_sdiff_of_subset hvX0_sub, hW11, card_insert_of_notMem hvnX0, hX0_3]
  -- Sum of deg (TSet L) over V11 v₀ is 30, so ∑_{u ∈ Z} deg (TSet L) u ≥ 30 - 2 - 11 = 17!
  have hsum_V11 : ∑ u ∈ V11 v₀, deg (TSet L) u = 30 := by
    have hall : ∑ u ∈ univ, deg (TSet L) u = 3 * (TSet L).card := by
      let T := TSet L
      have hdbl : ∑ u ∈ univ, deg T u = ∑ t ∈ T, t.card := by
        simp_rw [deg, card_eq_sum_ones, sum_filter]; rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_; rw [← sum_filter]
        have heq : univ.filter (fun u => u ∈ t) = t := by ext u; simp
        rw [heq]
      rw [hdbl, sum_congr rfl (fun t ht => triple_card_eq3 hmax ht), sum_const, smul_eq_mul, mul_comm]
    have hdv0 : deg (TSet L) v₀ = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
      have h1 := (mem_filter.mp ht).1; have h2 := (mem_filter.mp ht).2
      have := hv₀ t (mem_filter.mp h1).1 h2; have := triple_card_eq3 hmax h1; omega)
    have hsp : ∑ u ∈ univ, deg (TSet L) u = deg (TSet L) v₀ + ∑ u ∈ V11 v₀, deg (TSet L) u :=
      (add_sum_erase univ (fun u => deg (TSet L) u) (mem_univ v₀)).symm
    omega
  have hsum_Z_ge17 : 17 ≤ ∑ u ∈ Z, deg (TSet L) u := by
    have hsp : ∑ u ∈ V11 v₀, deg (TSet L) u =
        ∑ u ∈ insert v X0, deg (TSet L) u + ∑ u ∈ Z, deg (TSet L) u := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hvX0_sub]
    rw [sum_insert hvnX0, hdv2] at hsp; omega
  -- On the other hand, EVERY u ∈ Z has deg (TSet L) u ≤ 4!
  have hZ_le4 : ∀ u ∈ Z, deg (TSet L) u ≤ 4 := by
    intro u hu
    have huV11 : u ∈ V11 v₀ := (mem_sdiff.mp hu).1
    have hunvX0 : u ∉ insert v X0 := (mem_sdiff.mp hu).2
    have huv : u ≠ v := fun h => hunvX0 (h ▸ mem_insert_self _ _)
    have hunX0 : u ∉ X0 := fun h => hunvX0 (mem_insert_of_mem h)
    -- Split deg (TSet L) u = deg T3 u + deg {t₁, t₂} u + deg Trest u
    have hdeg_split : deg (TSet L) u = deg T3 u + deg ({t₁, t₂} : Space) u + deg Trest u := by
      have h1 : (TSet L).filter (fun t => u ∈ t) =
          (T3.filter fun t => u ∈ t) ∪ ((({t₁, t₂} : Space).filter fun t => u ∈ t) ∪ (Trest.filter fun t => u ∈ t)) := by
        ext t
        simp only [mem_union]; rw [mem_filter (s := TSet L), mem_filter (s := T3), mem_filter (s := {t₁, t₂}), mem_filter (s := Trest)]
        constructor
        · rintro ⟨htT, hut⟩
          by_cases h3 : t ∈ T3
          · exact Or.inl ⟨h3, hut⟩
          · by_cases h12 : t ∈ ({t₁, t₂} : Space)
            · exact Or.inr (Or.inl ⟨h12, hut⟩)
            · exact Or.inr (Or.inr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htT, h3⟩, h12⟩, hut⟩)
        · rintro (⟨h3, hut⟩ | ⟨h12, hut⟩ | ⟨hrest, hut⟩)
          · exact ⟨hT3_sub h3, hut⟩
          · exact ⟨(mem_sdiff.mp (ht12_sub h12)).1, hut⟩
          · exact ⟨(mem_sdiff.mp (mem_sdiff.mp hrest).1).1, hut⟩
      have hd1 : Disjoint (T3.filter fun t => u ∈ t)
          ((({t₁, t₂} : Space).filter fun t => u ∈ t) ∪ (Trest.filter fun t => u ∈ t)) :=
        disjoint_left.mpr fun t h1 h2 => by
          rcases mem_union.mp h2 with h | h
          · exact (mem_sdiff.mp (ht12_sub (mem_filter.mp h).1)).2 (mem_filter.mp h1).1
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2 (mem_filter.mp h1).1
      have hd2 : Disjoint (({t₁, t₂} : Space).filter fun t => u ∈ t) (Trest.filter fun t => u ∈ t) :=
        disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      rw [deg, deg, deg, deg, h1, card_union_of_disjoint hd1, card_union_of_disjoint hd2]; omega
    have hrest_le2 : deg Trest u ≤ 2 := (card_filter_le _ _).trans (by rw [hTrest_card])
    -- Show deg T3 u + deg {t₁, t₂} u ≤ 2!
    have hbase_le2 : deg T3 u + deg ({t₁, t₂} : Space) u ≤ 2 := by
      by_cases huB : u ∈ Bad
      · -- u ∈ Bad: u ∈ t₁ OR u ∈ t₂ (not both, by linearity!), and u in AT MOST ONE of F3 (by SCol6_inter_le_four!)
        have hd12 : deg ({t₁, t₂} : Space) u ≤ 1 := by
          by_contra hgt
          have h1 : t₁ ∈ ({t₁, t₂} : Space).filter (fun t => u ∈ t) := by
            by_contra hn; have hsub : ({t₁, t₂} : Space).filter (fun t => u ∈ t) ⊆ {t₂} := fun t ht => by
              have hm := (mem_filter.mp ht).1; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact absurd ht hn; exact mem_singleton_self _
            have hle1 : (({t₁, t₂} : Space).filter fun t => u ∈ t).card ≤ 1 := (card_le_card hsub).trans (by simp)
            exact hgt hle1
          have h2 : t₂ ∈ ({t₁, t₂} : Space).filter (fun t => u ∈ t) := by
            by_contra hn; have hsub : ({t₁, t₂} : Space).filter (fun t => u ∈ t) ⊆ {t₁} := fun t ht => by
              have hm := (mem_filter.mp ht).1; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact mem_singleton_self _; exact absurd ht hn
            have hle1 : (({t₁, t₂} : Space).filter fun t => u ∈ t).card ≤ 1 := (card_le_card hsub).trans (by simp)
            exact hgt hle1
          have h2pt : ({u, v} : Block) ⊆ t₁ ∩ t₂ := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
            · exact mem_inter.mpr ⟨hvt1, hvt2⟩
          have hle := hlin t₁ (mem_filter.mp ht1T).1 t₂ (mem_filter.mp ht2T).1 ht12
          have h2le : 2 ≤ (t₁ ∩ t₂).card := (card_pair huv).symm ▸ card_le_card h2pt
          omega
        have hdT3_le1 : deg T3 u ≤ 1 := by
          rw [hdeg_T3 u huV11]; by_contra hgt
          obtain ⟨γ₁, h1, γ₂, h2, h12ne⟩ := one_lt_card.mp (by omega : 1 < (F3.filter fun γ => u ∈ SCol6 c γ).card)
          have hγ1F := (mem_filter.mp h1).1; have huS1 := (mem_filter.mp h1).2
          have hγ2F := (mem_filter.mp h2).1; have huS2 := (mem_filter.mp h2).2
          let S5 := insert u ((Good.erase (w γ₁)).erase (w γ₂))
          have hS5_sub : S5 ⊆ SCol6 c γ₁ ∩ SCol6 c γ₂ := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx'
            · exact mem_inter.mpr ⟨huS1, huS2⟩
            · have hx2 := (mem_erase.mp hx').1; have hx1 := (mem_erase.mp (mem_erase.mp hx').2).1
              have hxG := (mem_erase.mp (mem_erase.mp hx').2).2
              exact mem_inter.mpr ⟨hGood_sub_S γ₁ hγ1F (mem_erase.mpr ⟨hx1, hxG⟩),
                                   hGood_sub_S γ₂ hγ2F (mem_erase.mpr ⟨hx2, hxG⟩)⟩
          have hunG : u ∉ (Good.erase (w γ₁)).erase (w γ₂) := fun hm =>
            (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hm))).2 huB
          have hS5_5 : S5.card = 5 := by
            rw [card_insert_of_notMem hunG,
                card_erase_of_mem (mem_erase.mpr ⟨fun h => h12ne (hw_inj h).symm, hw_in_Good γ₂ hγ2F⟩),
                card_erase_of_mem (hw_in_Good γ₁ hγ1F), hGood6]
          have h4 := SCol6_inter_le_four hlin hpair h12ne
          have := card_le_card hS5_sub; omega
        omega
      · -- u ∉ Bad: u ∈ Good \ X0 = F3.image w, so u = w γ₀ for some γ₀ ∈ F3 ⇒ u ∉ SCol6 c γ₀ and deg {t₁, t₂} u = 0!
        have huG : u ∈ Good := mem_sdiff.mpr ⟨mem_erase.mpr ⟨huv, huV11⟩, huB⟩
        have huIm : u ∈ F3.image w := by by_contra hn; exact hunX0 (mem_sdiff.mpr ⟨huG, hn⟩)
        obtain ⟨γ₀, hγ₀F, rfl⟩ := mem_image.mp huIm
        have hd12 : deg ({t₁, t₂} : Space) (w γ₀) = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
          have hm := (mem_filter.mp ht).1; have hwt := (mem_filter.mp ht).2
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact huB (mem_union_left _ (mem_erase.mpr ⟨huv, hwt⟩))
          · exact huB (mem_union_right _ (mem_erase.mpr ⟨huv, hwt⟩)))
        have hdT3 : deg T3 (w γ₀) ≤ 2 := by
          rw [hdeg_T3 (w γ₀) huV11]
          have hsub : F3.filter (fun γ => w γ₀ ∈ SCol6 c γ) ⊆ F3.erase γ₀ := fun γ hγ =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hw_av γ₀)).2 (h ▸ (mem_filter.mp hγ).2), (mem_filter.mp hγ).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hγ₀F, hF3_card])
        omega
    omega
  -- Finally, at most 1 vertex in Z has deg (TSet L) ≥ 3 (since X0 has 3 vertices of deg ≥ 3, hr1_0 = 0, hr2_7 = 7)!
  let Z3 := Z.filter fun u => 3 ≤ deg (TSet L) u
  have hZ3_le1 : Z3.card ≤ 1 := by
    have hX0_ge3 : ∀ x ∈ X0, 3 ≤ deg (TSet L) x := fun x hx => by
      have h1 : deg T3 x ≤ deg (TSet L) x := card_le_card (filter_subset_filter _ hT3_sub)
      have := hX0_degT3 x hx; omega
    have hdisj : Disjoint X0 Z3 := disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_insert_of_mem hx1)
    have hsub_all : X0 ∪ Z3 ⊆ (V11 v₀).filter (fun u => 3 ≤ deg (TSet L) u) := by
      intro x hx; rcases mem_union.mp hx with h | h
      · exact mem_filter.mpr ⟨hX0_sub_V11 h, hX0_ge3 x h⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    have hge3_card : ((V11 v₀).filter fun u => 3 ≤ deg (TSet L) u).card = 4 := by
      have hpart : V11 v₀ = ((V11 v₀).filter fun u => deg (TSet L) u = 1) ∪
          (((V11 v₀).filter fun u => deg (TSet L) u = 2) ∪ ((V11 v₀).filter fun u => 3 ≤ deg (TSet L) u)) := by
        ext u; simp only [mem_union, mem_filter]
        constructor
        · intro hu; have := hsupp11 u hu; by_cases h1 : deg (TSet L) u = 1
          · exact Or.inl ⟨hu, h1⟩
          · by_cases h2 : deg (TSet L) u = 2
            · exact Or.inr (Or.inl ⟨hu, h2⟩)
            · exact Or.inr (Or.inr ⟨hu, by omega⟩)
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hd1 : Disjoint ((V11 v₀).filter fun u => deg (TSet L) u = 1)
          (((V11 v₀).filter fun u => deg (TSet L) u = 2) ∪ ((V11 v₀).filter fun u => 3 ≤ deg (TSet L) u)) :=
        disjoint_left.mpr fun u h1 h2 => by
          rcases mem_union.mp h2 with h | h <;> (have := (mem_filter.mp h1).2; have := (mem_filter.mp h).2; omega)
      have hd2 : Disjoint ((V11 v₀).filter fun u => deg (TSet L) u = 2) ((V11 v₀).filter fun u => 3 ≤ deg (TSet L) u) :=
        disjoint_left.mpr fun u h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hc := congrArg Finset.card hpart
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, hW11, hr1_0, hr2_7] at hc; omega
    have hle := card_le_card hsub_all
    rw [card_union_of_disjoint hdisj, hX0_3, hge3_card] at hle; omega
  have hsum_Z_le16 : ∑ u ∈ Z, deg (TSet L) u ≤ 16 := by
    have hsp : ∑ u ∈ Z, deg (TSet L) u = ∑ u ∈ Z3, deg (TSet L) u + ∑ u ∈ Z \ Z3, deg (TSet L) u := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
    have h1 : ∑ u ∈ Z3, deg (TSet L) u ≤ 4 * Z3.card := by
      calc ∑ u ∈ Z3, deg (TSet L) u ≤ ∑ _u ∈ Z3, 4 := sum_le_sum fun u hu => hZ_le4 u (mem_filter.mp hu).1
        _ = 4 * Z3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ u ∈ Z \ Z3, deg (TSet L) u ≤ 2 * (Z \ Z3).card := by
      calc ∑ u ∈ Z \ Z3, deg (TSet L) u ≤ ∑ _u ∈ Z \ Z3, 2 := sum_le_sum fun u hu => by
            have huZ := (mem_sdiff.mp hu).1; have hun := (mem_sdiff.mp hu).2
            by_contra hgt; exact hun (mem_filter.mpr ⟨huZ, by omega⟩)
        _ = 2 * (Z \ Z3).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h3 : (Z \ Z3).card = 7 - Z3.card := by rw [card_sdiff_of_subset (filter_subset _ _), hZ7]
    omega
  omega


/- Part 3B Step A (continued): build_feas_k6 -/

private def starSeed (v₀ : Point) (w : Fin 6 → Point) : Fin 6 → Space :=
  fun γ => {{v₀, w γ}}

private lemma starSeed_compat {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ) :
    Compatible L c (starSeed v₀ w) := by
  refine Compatible.mk ?_ ?_ ?_ ?_
  · intro γ e he; rw [starSeed, mem_singleton] at he; subst he
    have hwv0 : w γ ≠ v₀ := (mem_erase.mp (mem_sdiff.mp (hw_av γ)).1).1
    exact pair_mem_of_not_in_triple hsize hlin hcov hwv0.symm fun t ht hsub => by
      have := hv₀ t (mem_filter.mp ht).1 (hsub (by simp)); have := triple_card_eq3 hmax ht; omega
  · intro γ e₁ h1 e₂ h2 hne; rw [starSeed, mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
  · intro A e he; rw [starSeed, mem_singleton] at he; subst he
    refine disjoint_left.mpr fun x hxA hxe => ?_
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · have := hv₀ A.1 (mem_filter.mp A.2).1 hxA; have := triple_card_eq3 hmax A.2; omega
    · exact (mem_sdiff.mp (hw_av (c A))).2 (mem_SCol6.mpr ⟨A, rfl, hxA⟩)
  · intro i j hij; rw [disjoint_left]; intro e h1 h2
    rw [starSeed, mem_singleton] at h1 h2; rw [h1] at h2
    have hwi : w i ∈ ({v₀, w j} : Block) := h2 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hwj : w j ∈ ({v₀, w i} : Block) := h2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hwi hwj
    rcases hwi with h | h
    · exact (mem_erase.mp (mem_sdiff.mp (hw_av i)).1).1 h
    · exact hij (hw_inj h)

private lemma addUntouched_compat {L : Space} {v₀ : Point} {c : ↑(TSet L) → Fin 6}
    {w : Fin 6 → Point} {N : Fin 6 → Space} (hN : Compatible L c N)
    {γ : Fin 6} (hγ : N γ = {{v₀, w γ}}) {u z : Point}
    (hu : u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ))
    (hz : z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u)
    (he : ({u, z} : Block) ∈ PSet L \ Absorbed N) :
    Compatible L c (addEdgeN N γ {u, z}) := by
  refine addEdgeN_compat hN (mem_sdiff.mp he).1 (mem_sdiff.mp he).2 ?_ ?_
  · refine disjoint_left.mpr fun x hx hxS => ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_sdiff.mp (mem_erase.mp hu).2).2 hxS
    · exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).2 hxS
  · intro f hf; rw [hγ, mem_singleton] at hf; subst hf
    refine disjoint_left.mpr fun x h1 h2 => ?_
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hu).2).1).1 h
    · exact (mem_erase.mp hu).1 h
    · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).1).1 h
    · exact (mem_erase.mp (mem_erase.mp hz).2).1 h

-- Note: a clean invariant for incremental extra-edge additions starting from starSeed!
-- Suppose we track:
--   N = finset of extra edges added to starSeed v₀ w:
--   every added edge {a, b} in color γ decreases deg (PSet L \ Absorbed N) a and b by 1 (and leaves all other degrees unchanged).
--   So `deg (PSet L \ Absorbed N) v ≤ 6` holds as soon as:
--     * every v ∈ R₁ has ≥ 2 extra edges in Absorbed N (since deg PSet v = 9 and {v₀, v} ∈ starSeed),
--     * every v ∈ R₂ \ im w has ≥ 1 extra edge in Absorbed N (since deg PSet v = 7).
--   Wait: let's prove `deg_le6_of_extras` once and for all!

private lemma deg_le6_of_extras {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (_hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space} (hN : Compatible L c N)
    (hstar : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ)
    (_hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hR1_ext : ∀ u ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1, 3 ≤ deg (Absorbed N) u)
    (hU2_ext : ∀ v ∈ ((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w, 1 ≤ deg (Absorbed N) v) :
    ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
  intro v
  have hsub : Absorbed N ⊆ PSet L := biUnion_subset.mpr fun i _ => (Compatible.pairs hN) i
  have hsp := deg_sdiff_add_absorbed hsub v
  have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
  by_cases hv0 : v = v₀
  · subst v
    have h6 : 6 ≤ deg (Absorbed N) v₀ := by
      let f : Fin 6 → Block := fun γ => {v₀, w γ}
      have hf_inj : Function.Injective f := fun i j heq => by
        dsimp only [f] at heq
        have hwi : w i ∈ ({v₀, w j} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hwi
        rcases hwi with h | h
        · exact absurd h (mem_erase.mp (mem_sdiff.mp (hw_av i)).1).1
        · exact hw_inj h
      have hsub6 : univ.image f ⊆ (Absorbed N).filter (fun e => v₀ ∈ e) := by
        intro e he; obtain ⟨γ, _, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hstar γ⟩, mem_insert_self _ _⟩
      have hcard := card_le_card hsub6
      rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin] at hcard; exact hcard
    omega
  · have hvV11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv0, mem_univ v⟩
    have hd1 : 1 ≤ deg (TSet L) v := hsupp11 v hvV11
    by_cases h1 : deg (TSet L) v = 1
    · have := hR1_ext v (mem_filter.mpr ⟨hvV11, h1⟩); omega
    · by_cases h2 : deg (TSet L) v = 2
      · by_cases hwv : v ∈ univ.image w
        · obtain ⟨γ, _, rfl⟩ := mem_image.mp hwv
          have h1a : 1 ≤ deg (Absorbed N) (w γ) :=
            card_pos.mpr ⟨{v₀, w γ}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hstar γ⟩, by simp⟩⟩
          omega
        · have := hU2_ext v (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvV11, h2⟩, hwv⟩); omega
      · omega


set_option maxHeartbeats 2400000 in
private lemma build_feas_r01 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    (hr1_le1 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card ≤ 1) :
    ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
      ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  change R₁.card ≤ 3 ∧ (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) at hrb
  have hR1_le3 : R₁.card ≤ 3 := hrb.1
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hU2u_card_bound : U2u.card ≤ if R₁.card + R₂.card ≤ 5 then 0 else R₁.card + R₂.card - 5 := by
    by_cases hne : U2u.Nonempty
    · have hge5 := hU2_bound hne
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at hge5
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card +
          ((R₁ ∪ R₂) \ univ.image w).card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by
          ext v; simp [mem_filter, mem_inter]
        rw [h1, add_comm]; exact (card_sdiff_add_card_inter (R₁ ∪ R₂) (univ.image w)).symm
      have hU2eq : (R₁ ∪ R₂) \ univ.image w = U2u := by
        ext v; simp only [U2u, mem_sdiff, mem_union]
        exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩,
               fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
      rw [card_union_of_disjoint hR12_disj, hU2eq] at hpart
      split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  -- Helper: free0 u = colors where u ∈ (V11 \ SCol6 c γ).erase (w γ)
  let free0 (u : Point) : Finset (Fin 6) := univ.filter fun γ : Fin 6 => u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ)
  have hfree0_R1 : ∀ u ∈ R₁, (free0 u).card = 4 := by
    intro u hu
    have huV11 := (mem_filter.mp hu).1; have hdu1 := (mem_filter.mp hu).2
    obtain ⟨γw, _, hγw⟩ := mem_image.mp (hR1_sub hu)
    have h1 := count_SCol6_eq_deg hc u
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => u ∈ SCol6 c γ)
    rw [card_univ, Fintype.card_fin, h1, hdu1] at h2
    have hfilt : free0 u = (univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ).erase γw := by
      ext γ; simp only [free0, mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hne, _, hns⟩; exact ⟨fun h => hne (h ▸ hγw.symm), hns⟩
      · rintro ⟨hne, hns⟩; exact ⟨fun h => hne (hw_inj (h.symm.trans hγw.symm)), ⟨(mem_erase.mp huV11).1, trivial⟩, hns⟩
    have hγw_in : γw ∈ univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ :=
      mem_filter.mpr ⟨mem_univ _, hγw ▸ (mem_sdiff.mp (hw_av γw)).2⟩
    rw [hfilt, card_erase_of_mem hγw_in]; omega
  -- Base starSeed N0
  let N0 := starSeed v₀ w
  have hN0_c : Compatible L c N0 := starSeed_compat hsize hlin hcov hmax hv₀ hw_inj hw_av
  have hN0_star : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N0 γ := fun γ => mem_singleton_self _
  have hN0_deg_w : ∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N0) v := by
    intro v hv; obtain ⟨γ, _, rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨{v₀, w γ}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hN0_star γ⟩, by simp⟩⟩
  have hN0_only_v0 : ∀ e ∈ Absorbed N0, v₀ ∈ e := by
    intro e he; obtain ⟨γ, _, heγ⟩ := mem_biUnion.mp he
    dsimp only [N0] at heγ; rw [starSeed, mem_singleton] at heγ; rw [heγ]; exact mem_insert_self _ _
  -- Helper: given N with star edges and u ∈ R₁, finish u using untouched colors!
  -- (a) If u has 1 extra edge {u, z₀} (z₀ ≠ u) and 2 untouched colors in free0 u:
  have hfinish_1 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u z₀ : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → z₀ ≠ u → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ z₀ ∈ e) → 2 ≤ deg (Absorbed N) u →
      2 ≤ (free0 u \ used).card →
      ∃ γ ∈ free0 u \ used, ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u,
        let N' := addEdgeN N γ {u, z}
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ used, N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N') x = deg (Absorbed N) x + if x ∈ ({u, z} : Block) then 1 else 0) ∧
        3 ≤ deg (Absorbed N') u := by
    intro N used u z₀ hNc hNs hNu huR1 hz0u hNu_e hdu2 hfree2
    obtain ⟨γ₁, h1, γ₂, h2, h12⟩ := one_lt_card.mp (by omega : 1 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp h1).1; have hγ1u := (mem_sdiff.mp h1).2
    have hγ2f := (mem_sdiff.mp h2).1; have hγ2u := (mem_sdiff.mp h2).2
    have hu1 := (mem_filter.mp hγ1f).2; have hu2 := (mem_filter.mp hγ2f).2
    rcases untouched_R1_step1 hsize hlin hcov hmax hv₀ hc hpair hw_av (mem_filter.mp huR1).1
        (mem_filter.mp huR1).2 hz0u hNu_e h12 hu1 hu2 with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · refine ⟨γ₁, h1, z, hz, addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
    · refine ⟨γ₂, h2, z, hz, addUntouched_compat hNc (hNu γ₂ hγ2u) hu2 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
  -- (b) If u has 0 extra edges and 3 untouched colors in free0 u:
  have hfinish_0 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) → 1 ≤ deg (Absorbed N) u →
      3 ≤ (free0 u \ used).card →
      ∃ N' : Fin 6 → Space, ∃ γ₁ γ₂ : Fin 6, γ₁ ∈ free0 u \ used ∧ γ₂ ∈ free0 u \ used ∧
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ₂ (insert γ₁ used), N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N) x ≤ deg (Absorbed N') x) ∧ 3 ≤ deg (Absorbed N') u := by
    intro N used u hNc hNs hNu huR1 hNu_e hdu1 hfree3
    obtain ⟨γ₁, hγ1⟩ := card_pos.mp (by omega : 0 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp hγ1).1; have hγ1u := (mem_sdiff.mp hγ1).2
    have hu1 := (mem_filter.mp hγ1f).2
    obtain ⟨z₁, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
      (mem_filter.mp huR1).1 (mem_filter.mp huR1).2 hNu_e hu1
    let N1 := addEdgeN N γ₁ {u, z₁}
    have hN1c := addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz1 he1
    have hN1s : ∀ i, ({v₀, w i} : Block) ∈ N1 i := fun i => by
      dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
    have hN1u : ∀ i ∉ insert γ₁ used, N1 i = {{v₀, w i}} := fun i hi => by
      dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
      exact hNu i (fun hm => hi (mem_insert_of_mem hm))
    have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N) x + if x ∈ ({u, z₁} : Block) then 1 else 0 :=
      fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
    have hN1_e : ∀ e ∈ Absorbed N1, u ∈ e → v₀ ∈ e ∨ z₁ ∈ e := by
      intro e he hue; rw [absorbed_addEdgeN] at he
      rcases mem_insert.mp he with rfl | he'
      · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inl (hNu_e e he' hue)
    have hfree2 : 2 ≤ (free0 u \ insert γ₁ used).card := by
      have heq : free0 u \ insert γ₁ used = (free0 u \ used).erase γ₁ := by
        ext γ; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [heq, card_erase_of_mem hγ1]; omega
    have hdu2 : 2 ≤ deg (Absorbed N1) u := by rw [hN1d u, if_pos (mem_insert_self _ _)]; omega
    obtain ⟨γ₂, hγ2, z₂, hz2, hN2c, hN2s, hN2u, hN2d, hdu3⟩ :=
      hfinish_1 N1 (insert γ₁ used) u z₁ hN1c hN1s hN1u huR1 (mem_erase.mp hz1).1 hN1_e hdu2 hfree2
    refine ⟨addEdgeN N1 γ₂ {u, z₂}, γ₁, γ₂, hγ1,
            mem_sdiff.mpr ⟨(mem_sdiff.mp hγ2).1, fun hm => (mem_sdiff.mp hγ2).2 (mem_insert_of_mem hm)⟩,
            hN2c, hN2s, hN2u, fun x => by rw [hN2d x, hN1d x]; omega, hdu3⟩
  -- Helper: handle 0 or 1 vertex of U2u using at most 1 color!
  have hhandle_le1_U2u : U2u.card ≤ 1 →
    ∃ N : Fin 6 → Space, ∃ used : Finset (Fin 6), used.card ≤ 1 ∧
        Compatible L c N ∧ (∀ i, ({v₀, w i} : Block) ∈ N i) ∧
        (∀ i ∉ used, N i = {{v₀, w i}}) ∧
        (∀ v ∈ U2u, 1 ≤ deg (Absorbed N) v) ∧
        (∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N) v) ∧
        (∀ e ∈ Absorbed N, v₀ ∈ e ∨ ∃ v ∈ U2u, v ∈ e) ∧
        (∀ u ∈ R₁, (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) ∨
          (∃ v ∈ U2u, v ≠ u ∧ (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ v ∈ e) ∧ 2 ≤ deg (Absorbed N) u)) := by
    intro hle1
    by_cases h0 : U2u.card = 0
    · refine ⟨N0, ∅, by simp, hN0_c, hN0_star, fun _ _ => rfl,
              fun v hv => absurd (card_pos.mpr ⟨v, hv⟩) (by omega),
              hN0_deg_w, fun e he => Or.inl (hN0_only_v0 e he),
              fun u _ => Or.inl fun e he _ => hN0_only_v0 e he⟩
    · have h1 : U2u.card = 1 := by omega
      obtain ⟨v₁, hv1_eq⟩ := card_eq_one.mp h1
      have hv1m : v₁ ∈ U2u := hv1_eq ▸ mem_singleton_self _
      have hv1R2 := (mem_sdiff.mp hv1m).1; have hv1nw := (mem_sdiff.mp hv1m).2
      obtain ⟨γ, hv1γ, z, hz, hP⟩ := uncov_R2_one_color hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp hv1R2).1 (mem_filter.mp hv1R2).2 hv1nw
      have hnotN0 : ({v₁, z} : Block) ∉ Absorbed N0 := fun hm => by
        have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
        rcases hv0m with h | h
        · exact (mem_erase.mp (mem_filter.mp hv1R2).1).1 h.symm
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).1).1 h.symm
      let N1 := addEdgeN N0 γ {v₁, z}
      have hN1c := addUntouched_compat hN0_c rfl hv1γ hz (mem_sdiff.mpr ⟨hP, hnotN0⟩)
      have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({v₁, z} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnotN0 x
      refine ⟨N1, {γ}, by simp, hN1c,
        fun i => by dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN0_star i); exact hN0_star i,
        fun i hi => by dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_singleton_self _))]; rfl,
        fun v hv => by rw [hv1_eq, mem_singleton] at hv; subst v; rw [hN1d v₁, if_pos (mem_insert_self _ _)]; omega,
        fun v hv => by rw [hN1d v]; have := hN0_deg_w v hv; omega,
        fun e he => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr ⟨v₁, hv1m, mem_insert_self _ _⟩
          · exact Or.inl (hN0_only_v0 e he'),
        fun u huR1 => ?_⟩
      by_cases huz : u = z
      · subst huz; right
        have hv1u : v₁ ≠ u := (mem_erase.mp hz).1.symm
        refine ⟨v₁, hv1m, hv1u, fun e he _ => ?_, ?_⟩
        · rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr (mem_insert_self _ _)
          · exact Or.inl (hN0_only_v0 e he')
        · rw [hN1d u, if_pos (mem_insert_of_mem (mem_singleton_self _))]
          have := hN0_deg_w u (hR1_sub huR1); omega
      · left; intro e he hue
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | h
          · exact absurd huR1 (disjoint_right.mp hR12_disj hv1R2)
          · exact absurd h huz
        · exact hN0_only_v0 e he'
  -- Split by R₁.card ∈ {0, 1, 2, 3}!
  have hr1_cases : R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2 ∨ R₁.card = 3 := by omega
  change R₁.card ≤ 1 at hr1_le1
  have hr1_cases : R₁.card = 0 ∨ R₁.card = 1 := by omega
  rcases hr1_cases with hr1_0 | hr1_1
  · -- CASE r₁ = 0! U2u.card ≤ 2!
    have hr2_le7 : R₂.card ≤ 7 := (hrb.2.2.2.2 hr1_0).1
    have hU2_le2 : U2u.card ≤ 2 := by split_ifs at hU2u_card_bound <;> omega
    by_cases hle1 : U2u.card ≤ 1
    · obtain ⟨N, _, _, hNc, hNs, _, hU2d, _, _, _⟩ := hhandle_le1_U2u hle1
      exact ⟨N, hNc, hNs, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hNc hNs hR1_sub
        (fun u hu => by change u ∈ R₁ at hu; exact absurd (card_pos.mpr ⟨u, hu⟩) (by omega)) hU2d⟩
    · -- U2u.card = 2 => R₂.card = 7 and (TSet L).card = 10!
      have hU2_2 : U2u.card = 2 := by omega
      have hr2_7 : R₂.card = 7 := by split_ifs at hU2u_card_bound <;> omega
      have hm10_eq : (TSet L).card = 10 := by
        by_contra hne; have h11 : (TSet L).card = 11 := by omega
        have := (hrb.2.2.2.2 hr1_0).2 h11; omega
      obtain ⟨v₁, v₂, hv12, hU2_eq⟩ := card_eq_two.mp hU2_2
      have hv1m : v₁ ∈ U2u := hU2_eq ▸ by simp
      have hv2m : v₂ ∈ U2u := hU2_eq ▸ by simp
      have hv1R2 := (mem_sdiff.mp hv1m).1; have hv1nw := (mem_sdiff.mp hv1m).2
      have hv2R2 := (mem_sdiff.mp hv2m).1; have hv2nw := (mem_sdiff.mp hv2m).2
      obtain ⟨γ₁, hv1γ1, z₁, hz1, hP1⟩ := uncov_R2_one_color hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp hv1R2).1 (mem_filter.mp hv1R2).2 hv1nw
      have hnot0 : ({v₁, z₁} : Block) ∉ Absorbed N0 := fun hm => by
        have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
        rcases hv0m with h | h
        · exact (mem_erase.mp (mem_filter.mp hv1R2).1).1 h.symm
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz1).2).2).1).1 h.symm
      let N1 := addEdgeN N0 γ₁ {v₁, z₁}
      have hN1c := addUntouched_compat hN0_c rfl hv1γ1 hz1 (mem_sdiff.mpr ⟨hP1, hnot0⟩)
      have hN1s : ∀ i, ({v₀, w i} : Block) ∈ N1 i := fun i => by
        dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN0_star i); exact hN0_star i
      have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({v₁, z₁} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnot0 x
      by_cases hz1v2 : z₁ = v₂
      · refine ⟨N1, hN1c, hN1s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN1c hN1s hR1_sub
          (fun u hu => by change u ∈ R₁ at hu; exact absurd (card_pos.mpr ⟨u, hu⟩) (by omega)) fun v hv => ?_⟩
        change v ∈ U2u at hv; rw [hU2_eq, mem_insert, mem_singleton] at hv
        rcases hv with h | h
        · subst v; rw [hN1d v₁, if_pos (mem_insert_self _ _)]; omega
        · subst v; rw [hN1d v₂, if_pos (hz1v2 ▸ mem_insert_of_mem (mem_singleton_self _))]; omega
      · -- Use uncov_R2_two_colors on v₂ avoiding γ₁!
        obtain ⟨γ₂, h21, hv2γ2, z₂, hz2, hP2⟩ := uncov_R2_two_colors hsize hlin hcov hmax hv₀ hsupp11
          hm10_eq hr1_0 hr2_7 hc hpair hw_inj hw_av (mem_filter.mp hv2R2).1 (mem_filter.mp hv2R2).2 hv2nw γ₁
        have hnot1 : ({v₂, z₂} : Block) ∉ Absorbed N1 := fun hm => by
          rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm0
          · have hv2in : v₂ ∈ ({v₁, z₁} : Block) := heq ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hv2in
            rcases hv2in with h | h; exact hv12 h.symm; exact hz1v2 h.symm
          · have hv0m := hN0_only_v0 _ hm0; simp only [mem_insert, mem_singleton] at hv0m
            rcases hv0m with h | h
            · exact (mem_erase.mp (mem_filter.mp hv2R2).1).1 h.symm
            · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz2).2).2).1).1 h.symm
        have hγ2unt : N1 γ₂ = {{v₀, w γ₂}} := by dsimp only [N1, addEdgeN]; rw [if_neg h21]; rfl
        let N2 := addEdgeN N1 γ₂ {v₂, z₂}
        have hN2c := addUntouched_compat hN1c hγ2unt hv2γ2 hz2 (mem_sdiff.mpr ⟨hP2, hnot1⟩)
        have hN2s : ∀ i, ({v₀, w i} : Block) ∈ N2 i := fun i => by
          dsimp only [N2, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN1s i); exact hN1s i
        have hN2d : ∀ x, deg (Absorbed N2) x = deg (Absorbed N1) x + if x ∈ ({v₂, z₂} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN hnot1 x
        refine ⟨N2, hN2c, hN2s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN2c hN2s hR1_sub
          (fun u hu => by change u ∈ R₁ at hu; exact absurd (card_pos.mpr ⟨u, hu⟩) (by omega)) fun v hv => ?_⟩
        change v ∈ U2u at hv; rw [hU2_eq, mem_insert, mem_singleton] at hv
        rcases hv with h | h
        · subst v; rw [hN2d v₁, hN1d v₁, if_pos (mem_insert_self _ _)]; omega
        · subst v; rw [hN2d v₂, if_pos (mem_insert_self _ _)]; omega
  · -- CASE r₁ = 1! U2u.card ≤ 1!
    have hr2_le5 : R₂.card ≤ 5 := (hrb.2.2.2.1 hr1_1).1
    have hU2_le1 : U2u.card ≤ 1 := by split_ifs at hU2u_card_bound <;> omega
    obtain ⟨N1, used1, hused1, hN1c, hN1s, hN1u, hU2d1, hwd1, _, hu1_state⟩ := hhandle_le1_U2u hU2_le1
    obtain ⟨u₁, hu1_eq⟩ := card_eq_one.mp hr1_1
    have hu1R1 : u₁ ∈ R₁ := hu1_eq ▸ mem_singleton_self _
    have hfree3 : 3 ≤ (free0 u₁ \ used1).card := by
      have h1 := card_sdiff_add_card_inter (free0 u₁) used1
      have h2 : (free0 u₁ ∩ used1).card ≤ used1.card := card_le_card inter_subset_right
      have h4 := hfree0_R1 u₁ hu1R1; omega
    rcases hu1_state u₁ hu1R1 with h0e | ⟨v, _, hvu, h1e, hdu2⟩
    · obtain ⟨N2, _, _, _, _, hN2c, hN2s, _, hmono, hdu3⟩ :=
        hfinish_0 N1 used1 u₁ hN1c hN1s hN1u hu1R1 h0e (hwd1 u₁ (hR1_sub hu1R1)) hfree3
      exact ⟨N2, hN2c, hN2s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN2c hN2s hR1_sub
        (fun u hu => by change u ∈ R₁ at hu; rw [hu1_eq, mem_singleton] at hu; subst hu; exact hdu3)
        (fun x hx => (hU2d1 x hx).trans (hmono x))⟩
    · obtain ⟨γ, _, z, _, hN2c, hN2s, _, hN2d, hdu3⟩ :=
        hfinish_1 N1 used1 u₁ v hN1c hN1s hN1u hu1R1 hvu h1e hdu2 (by omega)
      exact ⟨addEdgeN N1 γ {u₁, z}, hN2c, hN2s,
        deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN2c hN2s hR1_sub
        (fun u hu => by change u ∈ R₁ at hu; rw [hu1_eq, mem_singleton] at hu; subst hu; exact hdu3)
        (fun x hx => by rw [hN2d x]; have := hU2d1 x hx; omega)⟩


set_option maxHeartbeats 2400000 in
private lemma build_feas_r2a {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    (hr1_2 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 2) (hP12_all : ∀ a ∈ (V11 v₀).filter (fun v => deg (TSet L) v = 1), ∀ b ∈ (V11 v₀).filter (fun v => deg (TSet L) v = 1), a ≠ b → ({a, b} : Block) ∈ PSet L) :
    ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
      ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  change R₁.card ≤ 3 ∧ (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) at hrb
  have hR1_le3 : R₁.card ≤ 3 := hrb.1
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hU2u_card_bound : U2u.card ≤ if R₁.card + R₂.card ≤ 5 then 0 else R₁.card + R₂.card - 5 := by
    by_cases hne : U2u.Nonempty
    · have hge5 := hU2_bound hne
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at hge5
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card +
          ((R₁ ∪ R₂) \ univ.image w).card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by
          ext v; simp [mem_filter, mem_inter]
        rw [h1, add_comm]; exact (card_sdiff_add_card_inter (R₁ ∪ R₂) (univ.image w)).symm
      have hU2eq : (R₁ ∪ R₂) \ univ.image w = U2u := by
        ext v; simp only [U2u, mem_sdiff, mem_union]
        exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩,
               fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
      rw [card_union_of_disjoint hR12_disj, hU2eq] at hpart
      split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  -- Helper: free0 u = colors where u ∈ (V11 \ SCol6 c γ).erase (w γ)
  let free0 (u : Point) : Finset (Fin 6) := univ.filter fun γ : Fin 6 => u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ)
  have hfree0_R1 : ∀ u ∈ R₁, (free0 u).card = 4 := by
    intro u hu
    have huV11 := (mem_filter.mp hu).1; have hdu1 := (mem_filter.mp hu).2
    obtain ⟨γw, _, hγw⟩ := mem_image.mp (hR1_sub hu)
    have h1 := count_SCol6_eq_deg hc u
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => u ∈ SCol6 c γ)
    rw [card_univ, Fintype.card_fin, h1, hdu1] at h2
    have hfilt : free0 u = (univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ).erase γw := by
      ext γ; simp only [free0, mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hne, _, hns⟩; exact ⟨fun h => hne (h ▸ hγw.symm), hns⟩
      · rintro ⟨hne, hns⟩; exact ⟨fun h => hne (hw_inj (h.symm.trans hγw.symm)), ⟨(mem_erase.mp huV11).1, trivial⟩, hns⟩
    have hγw_in : γw ∈ univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ :=
      mem_filter.mpr ⟨mem_univ _, hγw ▸ (mem_sdiff.mp (hw_av γw)).2⟩
    rw [hfilt, card_erase_of_mem hγw_in]; omega
  -- Base starSeed N0
  let N0 := starSeed v₀ w
  have hN0_c : Compatible L c N0 := starSeed_compat hsize hlin hcov hmax hv₀ hw_inj hw_av
  have hN0_star : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N0 γ := fun γ => mem_singleton_self _
  have hN0_deg_w : ∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N0) v := by
    intro v hv; obtain ⟨γ, _, rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨{v₀, w γ}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hN0_star γ⟩, by simp⟩⟩
  have hN0_only_v0 : ∀ e ∈ Absorbed N0, v₀ ∈ e := by
    intro e he; obtain ⟨γ, _, heγ⟩ := mem_biUnion.mp he
    dsimp only [N0] at heγ; rw [starSeed, mem_singleton] at heγ; rw [heγ]; exact mem_insert_self _ _
  -- Helper: given N with star edges and u ∈ R₁, finish u using untouched colors!
  -- (a) If u has 1 extra edge {u, z₀} (z₀ ≠ u) and 2 untouched colors in free0 u:
  have hfinish_1 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u z₀ : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → z₀ ≠ u → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ z₀ ∈ e) → 2 ≤ deg (Absorbed N) u →
      2 ≤ (free0 u \ used).card →
      ∃ γ ∈ free0 u \ used, ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u,
        let N' := addEdgeN N γ {u, z}
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ used, N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N') x = deg (Absorbed N) x + if x ∈ ({u, z} : Block) then 1 else 0) ∧
        3 ≤ deg (Absorbed N') u := by
    intro N used u z₀ hNc hNs hNu huR1 hz0u hNu_e hdu2 hfree2
    obtain ⟨γ₁, h1, γ₂, h2, h12⟩ := one_lt_card.mp (by omega : 1 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp h1).1; have hγ1u := (mem_sdiff.mp h1).2
    have hγ2f := (mem_sdiff.mp h2).1; have hγ2u := (mem_sdiff.mp h2).2
    have hu1 := (mem_filter.mp hγ1f).2; have hu2 := (mem_filter.mp hγ2f).2
    rcases untouched_R1_step1 hsize hlin hcov hmax hv₀ hc hpair hw_av (mem_filter.mp huR1).1
        (mem_filter.mp huR1).2 hz0u hNu_e h12 hu1 hu2 with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · refine ⟨γ₁, h1, z, hz, addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
    · refine ⟨γ₂, h2, z, hz, addUntouched_compat hNc (hNu γ₂ hγ2u) hu2 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
  -- (b) If u has 0 extra edges and 3 untouched colors in free0 u:
  have hfinish_0 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) → 1 ≤ deg (Absorbed N) u →
      3 ≤ (free0 u \ used).card →
      ∃ N' : Fin 6 → Space, ∃ γ₁ γ₂ : Fin 6, γ₁ ∈ free0 u \ used ∧ γ₂ ∈ free0 u \ used ∧
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ₂ (insert γ₁ used), N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N) x ≤ deg (Absorbed N') x) ∧ 3 ≤ deg (Absorbed N') u := by
    intro N used u hNc hNs hNu huR1 hNu_e hdu1 hfree3
    obtain ⟨γ₁, hγ1⟩ := card_pos.mp (by omega : 0 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp hγ1).1; have hγ1u := (mem_sdiff.mp hγ1).2
    have hu1 := (mem_filter.mp hγ1f).2
    obtain ⟨z₁, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
      (mem_filter.mp huR1).1 (mem_filter.mp huR1).2 hNu_e hu1
    let N1 := addEdgeN N γ₁ {u, z₁}
    have hN1c := addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz1 he1
    have hN1s : ∀ i, ({v₀, w i} : Block) ∈ N1 i := fun i => by
      dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
    have hN1u : ∀ i ∉ insert γ₁ used, N1 i = {{v₀, w i}} := fun i hi => by
      dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
      exact hNu i (fun hm => hi (mem_insert_of_mem hm))
    have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N) x + if x ∈ ({u, z₁} : Block) then 1 else 0 :=
      fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
    have hN1_e : ∀ e ∈ Absorbed N1, u ∈ e → v₀ ∈ e ∨ z₁ ∈ e := by
      intro e he hue; rw [absorbed_addEdgeN] at he
      rcases mem_insert.mp he with rfl | he'
      · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inl (hNu_e e he' hue)
    have hfree2 : 2 ≤ (free0 u \ insert γ₁ used).card := by
      have heq : free0 u \ insert γ₁ used = (free0 u \ used).erase γ₁ := by
        ext γ; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [heq, card_erase_of_mem hγ1]; omega
    have hdu2 : 2 ≤ deg (Absorbed N1) u := by rw [hN1d u, if_pos (mem_insert_self _ _)]; omega
    obtain ⟨γ₂, hγ2, z₂, hz2, hN2c, hN2s, hN2u, hN2d, hdu3⟩ :=
      hfinish_1 N1 (insert γ₁ used) u z₁ hN1c hN1s hN1u huR1 (mem_erase.mp hz1).1 hN1_e hdu2 hfree2
    refine ⟨addEdgeN N1 γ₂ {u, z₂}, γ₁, γ₂, hγ1,
            mem_sdiff.mpr ⟨(mem_sdiff.mp hγ2).1, fun hm => (mem_sdiff.mp hγ2).2 (mem_insert_of_mem hm)⟩,
            hN2c, hN2s, hN2u, fun x => by rw [hN2d x, hN1d x]; omega, hdu3⟩
  -- Helper: handle 0 or 1 vertex of U2u using at most 1 color!
  have hhandle_le1_U2u : U2u.card ≤ 1 →
    ∃ N : Fin 6 → Space, ∃ used : Finset (Fin 6), used.card ≤ 1 ∧
        Compatible L c N ∧ (∀ i, ({v₀, w i} : Block) ∈ N i) ∧
        (∀ i ∉ used, N i = {{v₀, w i}}) ∧
        (∀ v ∈ U2u, 1 ≤ deg (Absorbed N) v) ∧
        (∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N) v) ∧
        (∀ e ∈ Absorbed N, v₀ ∈ e ∨ ∃ v ∈ U2u, v ∈ e) ∧
        (∀ u ∈ R₁, (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) ∨
          (∃ v ∈ U2u, v ≠ u ∧ (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ v ∈ e) ∧ 2 ≤ deg (Absorbed N) u)) := by
    intro hle1
    by_cases h0 : U2u.card = 0
    · refine ⟨N0, ∅, by simp, hN0_c, hN0_star, fun _ _ => rfl,
              fun v hv => absurd (card_pos.mpr ⟨v, hv⟩) (by omega),
              hN0_deg_w, fun e he => Or.inl (hN0_only_v0 e he),
              fun u _ => Or.inl fun e he _ => hN0_only_v0 e he⟩
    · have h1 : U2u.card = 1 := by omega
      obtain ⟨v₁, hv1_eq⟩ := card_eq_one.mp h1
      have hv1m : v₁ ∈ U2u := hv1_eq ▸ mem_singleton_self _
      have hv1R2 := (mem_sdiff.mp hv1m).1; have hv1nw := (mem_sdiff.mp hv1m).2
      obtain ⟨γ, hv1γ, z, hz, hP⟩ := uncov_R2_one_color hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp hv1R2).1 (mem_filter.mp hv1R2).2 hv1nw
      have hnotN0 : ({v₁, z} : Block) ∉ Absorbed N0 := fun hm => by
        have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
        rcases hv0m with h | h
        · exact (mem_erase.mp (mem_filter.mp hv1R2).1).1 h.symm
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).1).1 h.symm
      let N1 := addEdgeN N0 γ {v₁, z}
      have hN1c := addUntouched_compat hN0_c rfl hv1γ hz (mem_sdiff.mpr ⟨hP, hnotN0⟩)
      have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({v₁, z} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnotN0 x
      refine ⟨N1, {γ}, by simp, hN1c,
        fun i => by dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN0_star i); exact hN0_star i,
        fun i hi => by dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_singleton_self _))]; rfl,
        fun v hv => by rw [hv1_eq, mem_singleton] at hv; subst v; rw [hN1d v₁, if_pos (mem_insert_self _ _)]; omega,
        fun v hv => by rw [hN1d v]; have := hN0_deg_w v hv; omega,
        fun e he => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr ⟨v₁, hv1m, mem_insert_self _ _⟩
          · exact Or.inl (hN0_only_v0 e he'),
        fun u huR1 => ?_⟩
      by_cases huz : u = z
      · subst huz; right
        have hv1u : v₁ ≠ u := (mem_erase.mp hz).1.symm
        refine ⟨v₁, hv1m, hv1u, fun e he _ => ?_, ?_⟩
        · rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr (mem_insert_self _ _)
          · exact Or.inl (hN0_only_v0 e he')
        · rw [hN1d u, if_pos (mem_insert_of_mem (mem_singleton_self _))]
          have := hN0_deg_w u (hR1_sub huR1); omega
      · left; intro e he hue
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | h
          · exact absurd huR1 (disjoint_right.mp hR12_disj hv1R2)
          · exact absurd h huz
        · exact hN0_only_v0 e he'
  -- Split by R₁.card ∈ {0, 1, 2, 3}!
  have hr1_cases : R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2 ∨ R₁.card = 3 := by omega
  change R₁.card = 2 at hr1_2
  -- CASE r₁ = 2! U2u.card ≤ 1!
  have hr2_le4 : R₂.card ≤ 4 := (hrb.2.2.1 hr1_2).1
  have hU2_le1 : U2u.card ≤ 1 := by split_ifs at hU2u_card_bound <;> omega
  obtain ⟨N1, used1, hused1, hN1c, hN1s, hN1u, hU2d1, hwd1, hN1_e_all, hu_state⟩ := hhandle_le1_U2u hU2_le1
  obtain ⟨u₁, u₂, hu12, hR1_eq⟩ := card_eq_two.mp hr1_2
  have hu1R1 : u₁ ∈ R₁ := by rw [hR1_eq]; simp
  have hu2R1 : u₂ ∈ R₁ := by rw [hR1_eq]; simp
  have hf1_4 : (free0 u₁).card = 4 := hfree0_R1 u₁ hu1R1
  have hf2_4 : (free0 u₂).card = 4 := hfree0_R1 u₂ hu2R1
  -- Helper to finish when u₁ has ≥1 extra edge (z₁ ≠ u₁) and u₂ has ≥1 extra edge (z₂ ≠ u₂) and we can pick colors!
  have hP12 : ({u₁, u₂} : Block) ∈ PSet L := hP12_all u₁ hu1R1 u₂ hu2R1 hu12
  -- Case 2a: {u₁, u₂} ∈ PSet L!
  -- Notice (free0 u₁ ∩ free0 u₂).card ≥ 2, so there is γ₁₂ ∈ (free0 u₁ ∩ free0 u₂) \ used1!
  have hi12 : 2 ≤ (free0 u₁ ∩ free0 u₂).card := by
    have := card_union_add_card_inter (free0 u₁) (free0 u₂)
    have : (free0 u₁ ∪ free0 u₂).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
    omega
  have hpos12 : 0 < ((free0 u₁ ∩ free0 u₂) \ used1).card := by
    have := card_sdiff_add_card_inter (free0 u₁ ∩ free0 u₂) used1
    have : ((free0 u₁ ∩ free0 u₂) ∩ used1).card ≤ used1.card := card_le_card inter_subset_right
    omega
  obtain ⟨γ₁₂, hγ12⟩ := card_pos.mp hpos12
  have hγ12_1 : γ₁₂ ∈ free0 u₁ := (mem_inter.mp (mem_sdiff.mp hγ12).1).1
  have hγ12_2 : γ₁₂ ∈ free0 u₂ := (mem_inter.mp (mem_sdiff.mp hγ12).1).2
  have hγ12_u : γ₁₂ ∉ used1 := (mem_sdiff.mp hγ12).2
  have hnot12 : ({u₁, u₂} : Block) ∉ Absorbed N1 := fun hm => by
    rcases hN1_e_all _ hm with hv0m | ⟨v, hvU, hvm⟩
    · simp only [mem_insert, mem_singleton] at hv0m
      rcases hv0m with h | h
      · exact (mem_erase.mp (mem_filter.mp hu1R1).1).1 h.symm
      · exact (mem_erase.mp (mem_filter.mp hu2R1).1).1 h.symm
    · simp only [mem_insert, mem_singleton] at hvm
      rcases hvm with h | h
      · exact disjoint_left.mp hR12_disj hu1R1 (h ▸ (mem_sdiff.mp hvU).1)
      · exact disjoint_left.mp hR12_disj hu2R1 (h ▸ (mem_sdiff.mp hvU).1)
  let N2 := addEdgeN N1 γ₁₂ {u₁, u₂}
  let used2 := insert γ₁₂ used1
  have hN2c := addUntouched_compat hN1c (hN1u γ₁₂ hγ12_u) (mem_filter.mp hγ12_1).2
    (mem_erase.mpr ⟨hu12.symm, (mem_filter.mp hγ12_2).2⟩) (mem_sdiff.mpr ⟨hP12, hnot12⟩)
  have hN2s : ∀ i, ({v₀, w i} : Block) ∈ N2 i := fun i => by
    dsimp only [N2, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN1s i); exact hN1s i
  have hN2u : ∀ i ∉ used2, N2 i = {{v₀, w i}} := fun i hi => by
    dsimp only [N2, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
    exact hN1u i (fun hm => hi (mem_insert_of_mem hm))
  have hN2d : ∀ x, deg (Absorbed N2) x = deg (Absorbed N1) x + if x ∈ ({u₁, u₂} : Block) then 1 else 0 :=
    fun x => deg_absorbed_addEdgeN hnot12 x
  -- If either u₁ or u₂ ALREADY got hit by v₁ in N1, it already has deg ≥ 3 in N2!
  rcases hu_state u₁ hu1R1 with hu1_0 | ⟨v, _, _, _, hdu1_2⟩
  · rcases hu_state u₂ hu2R1 with hu2_0 | ⟨v, _, _, _, hdu2_2⟩
    · -- Neither u₁ nor u₂ was hit by v₁! Both now have ONLY 1 extra edge {u₁, u₂} in N2!
      have hu1_e2 : ∀ e ∈ Absorbed N2, u₁ ∈ e → v₀ ∈ e ∨ u₂ ∈ e := fun e he hu1e => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
        · exact Or.inl (hu1_0 e he' hu1e)
      have hu2_e2 : ∀ e ∈ Absorbed N2, u₂ ∈ e → v₀ ∈ e ∨ u₁ ∈ e := fun e he hu2e => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact Or.inr (mem_insert_self _ _)
        · exact Or.inl (hu2_0 e he' hu2e)
      have hdu1_2 : 2 ≤ deg (Absorbed N2) u₁ := by
        rw [hN2d u₁, if_pos (mem_insert_self _ _)]; have := hwd1 u₁ (hR1_sub hu1R1); omega
      have hdu2_2 : 2 ≤ deg (Absorbed N2) u₂ := by
        rw [hN2d u₂, if_pos (mem_insert_of_mem (mem_singleton_self _))]; have := hwd1 u₂ (hR1_sub hu2R1); omega
      -- Check if either (free0 u₁ \ used2) or (free0 u₂ \ used2) has card ≥ 3!
      by_cases hf2_ge3 : 3 ≤ (free0 u₂ \ used2).card
      · -- Finish u₁ first (uses 1 color), u₂ still has ≥ 2 untouched!
        have hf1_ge2 : 2 ≤ (free0 u₁ \ used2).card := by
          have h1 := card_sdiff_add_card_inter (free0 u₁) used2
          have h2 : (free0 u₁ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
          have h3 : used2.card ≤ 2 := (card_insert_le _ _).trans (by omega)
          omega
        obtain ⟨γa, hγa, za, hza, hN3c, hN3s, hN3u, hN3d, hdu1_3⟩ :=
          hfinish_1 N2 used2 u₁ u₂ hN2c hN2s hN2u hu1R1 hu12.symm hu1_e2 hdu1_2 hf1_ge2
        let N3 := addEdgeN N2 γa {u₁, za}
        by_cases hza2 : za = u₂
        · refine ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
            (fun u hu => by
              change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
              · exact hdu1_3
              · rw [hN3d u₂, if_pos (hza2 ▸ mem_insert_of_mem (mem_singleton_self _))]; omega)
            (fun x hx => by rw [hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
        · have hu2_e3 : ∀ e ∈ Absorbed N3, u₂ ∈ e → v₀ ∈ e ∨ u₁ ∈ e := fun e he hu2e => by
            rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
            · exact Or.inr (mem_insert_self _ _)
            · exact hu2_e2 e he' hu2e
          have hf2_ge2 : 2 ≤ (free0 u₂ \ insert γa used2).card := by
            have h1 := card_sdiff_add_card_inter (free0 u₂ \ used2) {γa}
            have heq : free0 u₂ \ insert γa used2 = (free0 u₂ \ used2) \ {γa} := by ext x; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; by_cases h1 : x = γa <;> by_cases h2 : x ∈ used2 <;> simp [h1, h2]
            have h2 : ((free0 u₂ \ used2) ∩ {γa}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
            rw [heq]; omega
          obtain ⟨γb, _, zb, _, hN4c, hN4s, _, hN4d, hdu2_3⟩ :=
            hfinish_1 N3 (insert γa used2) u₂ u₁ hN3c hN3s hN3u hu2R1 hu12 hu2_e3
              (by rw [hN3d u₂]; omega) hf2_ge2
          exact ⟨addEdgeN N3 γb {u₂, zb}, hN4c, hN4s,
            deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
            (fun u hu => by
              change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
              · rw [hN4d u₁]; change 3 ≤ deg (Absorbed N3) u₁ at hdu1_3; omega
              · exact hdu2_3)
            (fun x hx => by rw [hN4d x, hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
      · by_cases hf1_ge3 : 3 ≤ (free0 u₁ \ used2).card
        · -- Symmetric: finish u₂ first, then u₁!
          have hf2_ge2 : 2 ≤ (free0 u₂ \ used2).card := by
            have h1 := card_sdiff_add_card_inter (free0 u₂) used2
            have h2 : (free0 u₂ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
            have h3 : used2.card ≤ 2 := (card_insert_le _ _).trans (by omega)
            omega
          obtain ⟨γa, hγa, za, hza, hN3c, hN3s, hN3u, hN3d, hdu2_3⟩ :=
            hfinish_1 N2 used2 u₂ u₁ hN2c hN2s hN2u hu2R1 hu12 hu2_e2 hdu2_2 hf2_ge2
          let N3 := addEdgeN N2 γa {u₂, za}
          by_cases hza1 : za = u₁
          · refine ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
              (fun u hu => by
                change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
                · rw [hN3d u₁, if_pos (hza1 ▸ mem_insert_of_mem (mem_singleton_self _))]; omega
                · exact hdu2_3)
              (fun x hx => by rw [hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
          · have hu1_e3 : ∀ e ∈ Absorbed N3, u₁ ∈ e → v₀ ∈ e ∨ u₂ ∈ e := fun e he hu1e => by
              rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
              · exact Or.inr (mem_insert_self _ _)
              · exact hu1_e2 e he' hu1e
            have hf1_ge2 : 2 ≤ (free0 u₁ \ insert γa used2).card := by
              have h1 := card_sdiff_add_card_inter (free0 u₁ \ used2) {γa}
              have heq : free0 u₁ \ insert γa used2 = (free0 u₁ \ used2) \ {γa} := by ext x; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; by_cases h1 : x = γa <;> by_cases h2 : x ∈ used2 <;> simp [h1, h2]
              have h2 : ((free0 u₁ \ used2) ∩ {γa}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
              rw [heq]; omega
            obtain ⟨γb, _, zb, _, hN4c, hN4s, _, hN4d, hdu1_3⟩ :=
              hfinish_1 N3 (insert γa used2) u₁ u₂ hN3c hN3s hN3u hu1R1 hu12.symm hu1_e3
                (by rw [hN3d u₁]; omega) hf1_ge2
            exact ⟨addEdgeN N3 γb {u₁, zb}, hN4c, hN4s,
              deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
              (fun u hu => by
                change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
                · exact hdu1_3
                · rw [hN4d u₂]; change 3 ≤ deg (Absorbed N3) u₂ at hdu2_3; omega)
              (fun x hx => by rw [hN4d x, hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
        · -- Both (free0 u₁ \ used2) and (free0 u₂ \ used2) have card 2! So used2 ⊆ free0 u₁ ∩ free0 u₂ (card 2)!
          have hused2_sub : used2 ⊆ free0 u₁ ∩ free0 u₂ := by
            have h2c : used2.card ≤ 2 := (card_insert_le _ _).trans (by omega)
            have h1i : (free0 u₁ ∩ used2).card = used2.card := by
              have := card_sdiff_add_card_inter (free0 u₁) used2
              have : (free0 u₁ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
              omega
            have h2i : (free0 u₂ ∩ used2).card = used2.card := by
              have := card_sdiff_add_card_inter (free0 u₂) used2
              have : (free0 u₂ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
              omega
            have hs1 : used2 ⊆ free0 u₁ := by
              have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := free0 u₁) (s₂ := used2)) (by omega)
              rw [← heq]; exact inter_subset_left
            have hs2 : used2 ⊆ free0 u₂ := by
              have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := free0 u₂) (s₂ := used2)) (by omega)
              rw [← heq]; exact inter_subset_left
            exact subset_inter hs1 hs2
          by_cases hdiff : (free0 u₁ \ free0 u₂).Nonempty
          · -- Case (i): γa ∈ free0 u₁ \ free0 u₂ and γb ∈ free0 u₂ \ free0 u₁ (distinct, both ∉ used2)!
            obtain ⟨γa, hγa⟩ := hdiff
            have hγa1 := (mem_sdiff.mp hγa).1; have hγan2 := (mem_sdiff.mp hγa).2
            have hposb : 0 < (free0 u₂ \ free0 u₁).card := by
              have h1 := card_sdiff_add_card_inter (free0 u₁) (free0 u₂)
              have h2 := card_sdiff_add_card_inter (free0 u₂) (free0 u₁)
              rw [inter_comm] at h2
              have h3 := card_pos.mpr ⟨γa, hγa⟩; omega
            obtain ⟨γb, hγb⟩ := card_pos.mp hposb
            have hγb2 := (mem_sdiff.mp hγb).1; have hγbn1 := (mem_sdiff.mp hγb).2
            have hab : γa ≠ γb := fun h => hγan2 (h ▸ hγb2)
            have hγau : γa ∉ used2 := fun hm => hγan2 (mem_inter.mp (hused2_sub hm)).2
            have hγbu : γb ∉ used2 := fun hm => hγbn1 (mem_inter.mp (hused2_sub hm)).1
            have hu2_out_a : u₂ ∉ ((V11 v₀ \ SCol6 c γa).erase (w γa)).erase u₁ := fun hm =>
              hγan2 (mem_filter.mpr ⟨mem_univ _, mem_of_mem_erase hm⟩)
            obtain ⟨za, hza, hea⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
              (mem_filter.mp hu1R1).1 (mem_filter.mp hu1R1).2 hu12.symm hu1_e2 (mem_filter.mp hγa1).2 (Or.inl hu2_out_a)
            let N3 := addEdgeN N2 γa {u₁, za}
            have hN3c := addUntouched_compat hN2c (hN2u γa hγau) (mem_filter.mp hγa1).2 hza hea
            have hN3s : ∀ i, ({v₀, w i} : Block) ∈ N3 i := fun i => by
              dsimp only [N3, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN2s i); exact hN2s i
            have hN3u : N3 γb = {{v₀, w γb}} := by dsimp only [N3, addEdgeN]; rw [if_neg hab.symm]; exact hN2u γb hγbu
            have hN3d : ∀ x, deg (Absorbed N3) x = deg (Absorbed N2) x + if x ∈ ({u₁, za} : Block) then 1 else 0 :=
              fun x => deg_absorbed_addEdgeN (mem_sdiff.mp hea).2 x
            have hdu1_3 : 3 ≤ deg (Absorbed N3) u₁ := by rw [hN3d u₁, if_pos (mem_insert_self _ _)]; omega
            by_cases hza2 : za = u₂
            · exact ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
                (fun u hu => by
                  change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
                  · exact hdu1_3
                  · rw [hN3d u₂, if_pos (hza2 ▸ mem_insert_of_mem (mem_singleton_self _))]; omega)
                (fun x hx => by rw [hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
            · have hu2_e3 : ∀ e ∈ Absorbed N3, u₂ ∈ e → v₀ ∈ e ∨ u₁ ∈ e := fun e he hu2e => by
                rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
                · exact Or.inr (mem_insert_self _ _)
                · exact hu2_e2 e he' hu2e
              have hu1_out_b : u₁ ∉ ((V11 v₀ \ SCol6 c γb).erase (w γb)).erase u₂ := fun hm =>
                hγbn1 (mem_filter.mpr ⟨mem_univ _, mem_of_mem_erase hm⟩)
              obtain ⟨zb, hzb, heb⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
                (mem_filter.mp hu2R1).1 (mem_filter.mp hu2R1).2 hu12 hu2_e3 (mem_filter.mp hγb2).2 (Or.inl hu1_out_b)
              let N4 := addEdgeN N3 γb {u₂, zb}
              have hN4c := addUntouched_compat hN3c hN3u (mem_filter.mp hγb2).2 hzb heb
              have hN4s : ∀ i, ({v₀, w i} : Block) ∈ N4 i := fun i => by
                dsimp only [N4, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN3s i); exact hN3s i
              have hN4d : ∀ x, deg (Absorbed N4) x = deg (Absorbed N3) x + if x ∈ ({u₂, zb} : Block) then 1 else 0 :=
                fun x => deg_absorbed_addEdgeN (mem_sdiff.mp heb).2 x
              exact ⟨N4, hN4c, hN4s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
                (fun u hu => by
                  change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
                  · rw [hN4d u₁]; omega
                  · rw [hN4d u₂, if_pos (mem_insert_self _ _), hN3d u₂]; omega)
                (fun x hx => by rw [hN4d x, hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
          · -- Case (ii): free0 u₁ = free0 u₂, so free0 u₁ \ used2 = {γa, γb}!
            have hfeq : free0 u₁ = free0 u₂ := eq_of_subset_of_card_le
              (fun x hx => by by_contra hn; exact hdiff ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩) (by omega)
            have hrem2 : (free0 u₁ \ used2).card = 2 := by
              have := card_sdiff_add_card_inter (free0 u₁) used2
              have : (free0 u₁ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
              have : used2.card ≤ 2 := (card_insert_le _ _).trans (by omega)
              omega
            obtain ⟨γa, γb, hab, hrem_eq⟩ := card_eq_two.mp hrem2
            have hγam : γa ∈ free0 u₁ \ used2 := hrem_eq ▸ by simp
            have hγbm : γb ∈ free0 u₁ \ used2 := hrem_eq ▸ by simp
            have hγa1 := (mem_filter.mp (mem_sdiff.mp hγam).1).2
            have hγb1 := (mem_filter.mp (mem_sdiff.mp hγbm).1).2
            have hγa2 := (mem_filter.mp (hfeq ▸ (mem_sdiff.mp hγam).1)).2
            have hγb2 := (mem_filter.mp (hfeq ▸ (mem_sdiff.mp hγbm).1)).2
            have hγau := (mem_sdiff.mp hγam).2; have hγbu := (mem_sdiff.mp hγbm).2
            -- Helper: no single color γ ∈ {γa, γb} can fail for BOTH u₁ and u₂ (else t₁.erase u₁ = t₂.erase u₂!)
            have hnot_both_fail : ∀ γ : Fin 6,
                u₁ ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) → u₂ ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) →
                (∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁, ({u₁, z} : Block) ∈ PSet L \ Absorbed N2) ∨
                (∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₂, ({u₂, z} : Block) ∈ PSet L \ Absorbed N2) := by
              intro γ h1g h2g; by_contra hno; push Not at hno
              obtain ⟨hno1, hno2⟩ := hno
              obtain ⟨t₁, ht1eq⟩ := card_eq_one.mp (mem_filter.mp hu1R1).2
              obtain ⟨t₂, ht2eq⟩ := card_eq_one.mp (mem_filter.mp hu2R1).2
              have ht1m : t₁ ∈ (TSet L).filter (fun t => u₁ ∈ t) := ht1eq ▸ mem_singleton_self _
              have ht2m : t₂ ∈ (TSet L).filter (fun t => u₂ ∈ t) := ht2eq ▸ mem_singleton_self _
              have ht1T := (mem_filter.mp ht1m).1; have hu1t1 := (mem_filter.mp ht1m).2
              have ht2T := (mem_filter.mp ht2m).1; have hu2t2 := (mem_filter.mp ht2m).2
              have ht12ne : t₁ ≠ t₂ := fun h => by
                have : u₂ ∈ t₁ := h ▸ hu2t2
                have hsub : ({u₁, u₂} : Block) ⊆ t₁ := fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu1t1; exact this
                have hle := hlin {u₁, u₂} (mem_filter.mp hP12).1 t₁ (mem_filter.mp ht1T).1 (fun heq => by
                  have h2c : ({u₁, u₂} : Block).card = 2 := card_pair hu12
                  have h3c := triple_card_eq3 hmax ht1T; rw [heq] at h2c; omega)
                have : ({u₁, u₂} : Block) ∩ t₁ = {u₁, u₂} := inter_eq_left.mpr hsub
                rw [this, card_pair hu12] at hle; omega
              let Av := (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁).erase u₂
              have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
              have hSc6 : (SCol6 c γ).card ≤ 6 := by rw [SCol6_card hmax hc γ]; have := hpair γ; omega
              have hAv2 : 2 ≤ Av.card := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, h2g⟩), card_erase_of_mem h1g,
                    card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
              have hAv_sub : Av ⊆ t₁ ∩ t₂ := by
                intro z hz
                have hzu2 := (mem_erase.mp hz).1
                have hz1 := (mem_erase.mp hz).2
                have hzu1 := (mem_erase.mp hz1).1
                have hzAv0 := (mem_erase.mp hz1).2
                have hzV11 := (mem_sdiff.mp (mem_erase.mp hzAv0).2).1
                have hzv0 := (mem_erase.mp hzV11).1
                have hz_in_t1 : z ∈ t₁ := by
                  by_contra hnt1
                  have hP : ({u₁, z} : Block) ∈ PSet L := pair_mem_of_not_in_triple hsize hlin hcov hzu1.symm fun t ht hsub => by
                    have hteq : t = t₁ := mem_singleton.mp (ht1eq ▸ mem_filter.mpr ⟨ht, hsub (by simp)⟩)
                    exact hnt1 (hteq ▸ hsub (by simp))
                  have hnotN : ({u₁, z} : Block) ∉ Absorbed N2 := fun hm => by
                    rcases hu1_e2 _ hm (by simp) with h | h <;> simp only [mem_insert, mem_singleton] at h
                    · rcases h with h | h; exact (mem_erase.mp (mem_filter.mp hu1R1).1).1 h.symm; exact hzv0 h.symm
                    · rcases h with h | h; exact hu12 h.symm; exact hzu2 h.symm
                  exact hno1 z hz1 (mem_sdiff.mpr ⟨hP, hnotN⟩)
                have hz_in_t2 : z ∈ t₂ := by
                  by_contra hnt2
                  have hP : ({u₂, z} : Block) ∈ PSet L := pair_mem_of_not_in_triple hsize hlin hcov hzu2.symm fun t ht hsub => by
                    have hteq : t = t₂ := mem_singleton.mp (ht2eq ▸ mem_filter.mpr ⟨ht, hsub (by simp)⟩)
                    exact hnt2 (hteq ▸ hsub (by simp))
                  have hnotN : ({u₂, z} : Block) ∉ Absorbed N2 := fun hm => by
                    rcases hu2_e2 _ hm (by simp) with h | h <;> simp only [mem_insert, mem_singleton] at h
                    · rcases h with h | h; exact (mem_erase.mp (mem_filter.mp hu2R1).1).1 h.symm; exact hzv0 h.symm
                    · rcases h with h | h; exact hu12 h; exact hzu1 h.symm
                  exact hno2 z (mem_erase.mpr ⟨hzu2, hzAv0⟩) (mem_sdiff.mpr ⟨hP, hnotN⟩)
                exact mem_inter.mpr ⟨hz_in_t1, hz_in_t2⟩
              have hle1 := hlin t₁ (mem_filter.mp ht1T).1 t₂ (mem_filter.mp ht2T).1 ht12ne
              have := card_le_card hAv_sub; omega
            -- Combine untouched_R1_step1 for u₁, u₂ on {γa, γb} with hnot_both_fail!
            -- Either (u₁ in γa and u₂ in γb) or (u₁ in γb and u₂ in γa)!
            have hpair_step : ∀ (g1 g2 : Fin 6), g1 ≠ g2 → g1 ∉ used2 → g2 ∉ used2 →
                u₁ ∈ (V11 v₀ \ SCol6 c g1).erase (w g1) → u₂ ∈ (V11 v₀ \ SCol6 c g2).erase (w g2) →
                (∃ z1 ∈ ((V11 v₀ \ SCol6 c g1).erase (w g1)).erase u₁, ({u₁, z1} : Block) ∈ PSet L \ Absorbed N2) →
                (∃ z2 ∈ ((V11 v₀ \ SCol6 c g2).erase (w g2)).erase u₂, ({u₂, z2} : Block) ∈ PSet L \ Absorbed N2) →
                ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ, ({v₀, w γ} : Block) ∈ N γ) ∧
                  ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
              intro g1 g2 hg12 hg1u hg2u h1g h2g ⟨z1, hz1, he1⟩ ⟨z2, hz2, he2⟩
              let N3 := addEdgeN N2 g1 {u₁, z1}
              have hN3c := addUntouched_compat hN2c (hN2u g1 hg1u) h1g hz1 he1
              have hN3s : ∀ i, ({v₀, w i} : Block) ∈ N3 i := fun i => by
                dsimp only [N3, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN2s i); exact hN2s i
              have hN3d : ∀ x, deg (Absorbed N3) x = deg (Absorbed N2) x + if x ∈ ({u₁, z1} : Block) then 1 else 0 :=
                fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
              by_cases heq12 : ({u₂, z2} : Block) = {u₁, z1}
              · -- Then u₂ ∈ {u₁, z1}, so N3 ALREADY gives deg ≥ 3 to BOTH u₁ and u₂!
                exact ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
                  (fun u hu => by
                    change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
                    · rw [hN3d u₁, if_pos (mem_insert_self _ _)]; omega
                    · rw [hN3d u₂, if_pos (heq12 ▸ mem_insert_self _ _)]; omega)
                  (fun x hx => by rw [hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
              · have hnot3 : ({u₂, z2} : Block) ∉ Absorbed N3 := fun hm => by
                  rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with h | h
                  · exact heq12 h
                  · exact (mem_sdiff.mp he2).2 h
                have hg2unt : N3 g2 = {{v₀, w g2}} := by dsimp only [N3, addEdgeN]; rw [if_neg hg12.symm]; exact hN2u g2 hg2u
                let N4 := addEdgeN N3 g2 {u₂, z2}
                have hN4c := addUntouched_compat hN3c hg2unt h2g hz2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he2).1, hnot3⟩)
                have hN4s : ∀ i, ({v₀, w i} : Block) ∈ N4 i := fun i => by
                  dsimp only [N4, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN3s i); exact hN3s i
                have hN4d : ∀ x, deg (Absorbed N4) x = deg (Absorbed N3) x + if x ∈ ({u₂, z2} : Block) then 1 else 0 :=
                  fun x => deg_absorbed_addEdgeN hnot3 x
                exact ⟨N4, hN4c, hN4s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
                  (fun u hu => by
                    change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
                    · rw [hN4d u₁, hN3d u₁, if_pos (mem_insert_self _ _)]; omega
                    · rw [hN4d u₂, if_pos (mem_insert_self _ _), hN3d u₂]; omega)
                  (fun x hx => by rw [hN4d x, hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
            have h1ab := untouched_R1_step1 hsize hlin hcov hmax hv₀ hc hpair hw_av
              (mem_filter.mp hu1R1).1 (mem_filter.mp hu1R1).2 hu12.symm hu1_e2 hab hγa1 hγb1
            have h2ab := untouched_R1_step1 hsize hlin hcov hmax hv₀ hc hpair hw_av
              (mem_filter.mp hu2R1).1 (mem_filter.mp hu2R1).2 hu12 hu2_e2 hab hγa2 hγb2
            rcases h1ab with h1a | h1b <;> rcases h2ab with h2a | h2b
            · rcases hnot_both_fail γb hγb1 hγb2 with h1b | h2b
              · exact hpair_step γb γa hab.symm hγbu hγau hγb1 hγa2 h1b h2a
              · exact hpair_step γa γb hab hγau hγbu hγa1 hγb2 h1a h2b
            · exact hpair_step γa γb hab hγau hγbu hγa1 hγb2 h1a h2b
            · exact hpair_step γb γa hab.symm hγbu hγau hγb1 hγa2 h1b h2a
            · rcases hnot_both_fail γa hγa1 hγa2 with h1a | h2a
              · exact hpair_step γa γb hab hγau hγbu hγa1 hγb2 h1a h2b
              · exact hpair_step γb γa hab.symm hγbu hγau hγb1 hγa2 h1b h2a
    · -- u₂ already had 1 extra edge from v₁, so in N2 u₂ ALREADY has deg ≥ 3! Just finish u₁!
      have hu1_e2 : ∀ e ∈ Absorbed N2, u₁ ∈ e → v₀ ∈ e ∨ u₂ ∈ e := fun e he hu1e => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
        · exact Or.inl (hu1_0 e he' hu1e)
      have hdu1_2 : 2 ≤ deg (Absorbed N2) u₁ := by
        rw [hN2d u₁, if_pos (mem_insert_self _ _)]; have := hwd1 u₁ (hR1_sub hu1R1); omega
      have hdu2_3 : 3 ≤ deg (Absorbed N2) u₂ := by
        rw [hN2d u₂, if_pos (mem_insert_of_mem (mem_singleton_self _))]; omega
      have hf1_ge2 : 2 ≤ (free0 u₁ \ used2).card := by
        have h1 := card_sdiff_add_card_inter (free0 u₁) used2
        have h2 : (free0 u₁ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
        have h3 : used2.card ≤ 2 := (card_insert_le _ _).trans (by omega)
        omega
      obtain ⟨γa, _, za, _, hN3c, hN3s, _, hN3d, hdu1_3⟩ :=
        hfinish_1 N2 used2 u₁ u₂ hN2c hN2s hN2u hu1R1 hu12.symm hu1_e2 hdu1_2 hf1_ge2
      exact ⟨addEdgeN N2 γa {u₁, za}, hN3c, hN3s,
        deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
        (fun u hu => by
          change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
          · exact hdu1_3
          · rw [hN3d u₂]; omega)
        (fun x hx => by rw [hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
  · -- u₁ already had 1 extra edge from v₁, so in N2 u₁ ALREADY has deg ≥ 3! Just finish u₂!
    have hdu1_3 : 3 ≤ deg (Absorbed N2) u₁ := by
      rw [hN2d u₁, if_pos (mem_insert_self _ _)]; omega
    rcases hu_state u₂ hu2R1 with hu2_0 | ⟨v, _, _, _, hdu2_2⟩
    · have hu2_e2 : ∀ e ∈ Absorbed N2, u₂ ∈ e → v₀ ∈ e ∨ u₁ ∈ e := fun e he hu2e => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact Or.inr (mem_insert_self _ _)
        · exact Or.inl (hu2_0 e he' hu2e)
      have hdu2_2 : 2 ≤ deg (Absorbed N2) u₂ := by
        rw [hN2d u₂, if_pos (mem_insert_of_mem (mem_singleton_self _))]; have := hwd1 u₂ (hR1_sub hu2R1); omega
      have hf2_ge2 : 2 ≤ (free0 u₂ \ used2).card := by
        have h1 := card_sdiff_add_card_inter (free0 u₂) used2
        have h2 : (free0 u₂ ∩ used2).card ≤ used2.card := card_le_card inter_subset_right
        have h3 : used2.card ≤ 2 := (card_insert_le _ _).trans (by omega)
        omega
      obtain ⟨γa, _, za, _, hN3c, hN3s, _, hN3d, hdu2_3⟩ :=
        hfinish_1 N2 used2 u₂ u₁ hN2c hN2s hN2u hu2R1 hu12 hu2_e2 hdu2_2 hf2_ge2
      exact ⟨addEdgeN N2 γa {u₂, za}, hN3c, hN3s,
        deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
        (fun u hu => by
          change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
          · rw [hN3d u₁]; omega
          · exact hdu2_3)
        (fun x hx => by rw [hN3d x, hN2d x]; have := hU2d1 x hx; omega)⟩
    · exact ⟨N2, hN2c, hN2s,
        deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN2c hN2s hR1_sub
        (fun u hu => by
          change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
          · exact hdu1_3
          · rw [hN2d u₂, if_pos (mem_insert_of_mem (mem_singleton_self _))]; omega)
        (fun x hx => by rw [hN2d x]; have := hU2d1 x hx; omega)⟩


set_option maxHeartbeats 2400000 in
private lemma build_feas_r2b {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    (hr1_2 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 2) (hP12_not : ∃ a ∈ (V11 v₀).filter (fun v => deg (TSet L) v = 1), ∃ b ∈ (V11 v₀).filter (fun v => deg (TSet L) v = 1), a ≠ b ∧ ({a, b} : Block) ∉ PSet L) :
    ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
      ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  change R₁.card ≤ 3 ∧ (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) at hrb
  have hR1_le3 : R₁.card ≤ 3 := hrb.1
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hU2u_card_bound : U2u.card ≤ if R₁.card + R₂.card ≤ 5 then 0 else R₁.card + R₂.card - 5 := by
    by_cases hne : U2u.Nonempty
    · have hge5 := hU2_bound hne
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at hge5
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card +
          ((R₁ ∪ R₂) \ univ.image w).card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by
          ext v; simp [mem_filter, mem_inter]
        rw [h1, add_comm]; exact (card_sdiff_add_card_inter (R₁ ∪ R₂) (univ.image w)).symm
      have hU2eq : (R₁ ∪ R₂) \ univ.image w = U2u := by
        ext v; simp only [U2u, mem_sdiff, mem_union]
        exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩,
               fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
      rw [card_union_of_disjoint hR12_disj, hU2eq] at hpart
      split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  -- Helper: free0 u = colors where u ∈ (V11 \ SCol6 c γ).erase (w γ)
  let free0 (u : Point) : Finset (Fin 6) := univ.filter fun γ : Fin 6 => u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ)
  have hfree0_R1 : ∀ u ∈ R₁, (free0 u).card = 4 := by
    intro u hu
    have huV11 := (mem_filter.mp hu).1; have hdu1 := (mem_filter.mp hu).2
    obtain ⟨γw, _, hγw⟩ := mem_image.mp (hR1_sub hu)
    have h1 := count_SCol6_eq_deg hc u
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => u ∈ SCol6 c γ)
    rw [card_univ, Fintype.card_fin, h1, hdu1] at h2
    have hfilt : free0 u = (univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ).erase γw := by
      ext γ; simp only [free0, mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hne, _, hns⟩; exact ⟨fun h => hne (h ▸ hγw.symm), hns⟩
      · rintro ⟨hne, hns⟩; exact ⟨fun h => hne (hw_inj (h.symm.trans hγw.symm)), ⟨(mem_erase.mp huV11).1, trivial⟩, hns⟩
    have hγw_in : γw ∈ univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ :=
      mem_filter.mpr ⟨mem_univ _, hγw ▸ (mem_sdiff.mp (hw_av γw)).2⟩
    rw [hfilt, card_erase_of_mem hγw_in]; omega
  -- Base starSeed N0
  let N0 := starSeed v₀ w
  have hN0_c : Compatible L c N0 := starSeed_compat hsize hlin hcov hmax hv₀ hw_inj hw_av
  have hN0_star : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N0 γ := fun γ => mem_singleton_self _
  have hN0_deg_w : ∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N0) v := by
    intro v hv; obtain ⟨γ, _, rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨{v₀, w γ}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hN0_star γ⟩, by simp⟩⟩
  have hN0_only_v0 : ∀ e ∈ Absorbed N0, v₀ ∈ e := by
    intro e he; obtain ⟨γ, _, heγ⟩ := mem_biUnion.mp he
    dsimp only [N0] at heγ; rw [starSeed, mem_singleton] at heγ; rw [heγ]; exact mem_insert_self _ _
  -- Helper: given N with star edges and u ∈ R₁, finish u using untouched colors!
  -- (a) If u has 1 extra edge {u, z₀} (z₀ ≠ u) and 2 untouched colors in free0 u:
  have hfinish_1 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u z₀ : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → z₀ ≠ u → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ z₀ ∈ e) → 2 ≤ deg (Absorbed N) u →
      2 ≤ (free0 u \ used).card →
      ∃ γ ∈ free0 u \ used, ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u,
        let N' := addEdgeN N γ {u, z}
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ used, N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N') x = deg (Absorbed N) x + if x ∈ ({u, z} : Block) then 1 else 0) ∧
        3 ≤ deg (Absorbed N') u := by
    intro N used u z₀ hNc hNs hNu huR1 hz0u hNu_e hdu2 hfree2
    obtain ⟨γ₁, h1, γ₂, h2, h12⟩ := one_lt_card.mp (by omega : 1 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp h1).1; have hγ1u := (mem_sdiff.mp h1).2
    have hγ2f := (mem_sdiff.mp h2).1; have hγ2u := (mem_sdiff.mp h2).2
    have hu1 := (mem_filter.mp hγ1f).2; have hu2 := (mem_filter.mp hγ2f).2
    rcases untouched_R1_step1 hsize hlin hcov hmax hv₀ hc hpair hw_av (mem_filter.mp huR1).1
        (mem_filter.mp huR1).2 hz0u hNu_e h12 hu1 hu2 with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · refine ⟨γ₁, h1, z, hz, addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
    · refine ⟨γ₂, h2, z, hz, addUntouched_compat hNc (hNu γ₂ hγ2u) hu2 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
  -- (b) If u has 0 extra edges and 3 untouched colors in free0 u:
  have hfinish_0 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) → 1 ≤ deg (Absorbed N) u →
      3 ≤ (free0 u \ used).card →
      ∃ N' : Fin 6 → Space, ∃ γ₁ γ₂ : Fin 6, γ₁ ∈ free0 u \ used ∧ γ₂ ∈ free0 u \ used ∧
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ₂ (insert γ₁ used), N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N) x ≤ deg (Absorbed N') x) ∧ 3 ≤ deg (Absorbed N') u := by
    intro N used u hNc hNs hNu huR1 hNu_e hdu1 hfree3
    obtain ⟨γ₁, hγ1⟩ := card_pos.mp (by omega : 0 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp hγ1).1; have hγ1u := (mem_sdiff.mp hγ1).2
    have hu1 := (mem_filter.mp hγ1f).2
    obtain ⟨z₁, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
      (mem_filter.mp huR1).1 (mem_filter.mp huR1).2 hNu_e hu1
    let N1 := addEdgeN N γ₁ {u, z₁}
    have hN1c := addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz1 he1
    have hN1s : ∀ i, ({v₀, w i} : Block) ∈ N1 i := fun i => by
      dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
    have hN1u : ∀ i ∉ insert γ₁ used, N1 i = {{v₀, w i}} := fun i hi => by
      dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
      exact hNu i (fun hm => hi (mem_insert_of_mem hm))
    have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N) x + if x ∈ ({u, z₁} : Block) then 1 else 0 :=
      fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
    have hN1_e : ∀ e ∈ Absorbed N1, u ∈ e → v₀ ∈ e ∨ z₁ ∈ e := by
      intro e he hue; rw [absorbed_addEdgeN] at he
      rcases mem_insert.mp he with rfl | he'
      · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inl (hNu_e e he' hue)
    have hfree2 : 2 ≤ (free0 u \ insert γ₁ used).card := by
      have heq : free0 u \ insert γ₁ used = (free0 u \ used).erase γ₁ := by
        ext γ; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [heq, card_erase_of_mem hγ1]; omega
    have hdu2 : 2 ≤ deg (Absorbed N1) u := by rw [hN1d u, if_pos (mem_insert_self _ _)]; omega
    obtain ⟨γ₂, hγ2, z₂, hz2, hN2c, hN2s, hN2u, hN2d, hdu3⟩ :=
      hfinish_1 N1 (insert γ₁ used) u z₁ hN1c hN1s hN1u huR1 (mem_erase.mp hz1).1 hN1_e hdu2 hfree2
    refine ⟨addEdgeN N1 γ₂ {u, z₂}, γ₁, γ₂, hγ1,
            mem_sdiff.mpr ⟨(mem_sdiff.mp hγ2).1, fun hm => (mem_sdiff.mp hγ2).2 (mem_insert_of_mem hm)⟩,
            hN2c, hN2s, hN2u, fun x => by rw [hN2d x, hN1d x]; omega, hdu3⟩
  -- Helper: handle 0 or 1 vertex of U2u using at most 1 color!
  have hhandle_le1_U2u : U2u.card ≤ 1 →
    ∃ N : Fin 6 → Space, ∃ used : Finset (Fin 6), used.card ≤ 1 ∧
        Compatible L c N ∧ (∀ i, ({v₀, w i} : Block) ∈ N i) ∧
        (∀ i ∉ used, N i = {{v₀, w i}}) ∧
        (∀ v ∈ U2u, 1 ≤ deg (Absorbed N) v) ∧
        (∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N) v) ∧
        (∀ e ∈ Absorbed N, v₀ ∈ e ∨ ∃ v ∈ U2u, v ∈ e) ∧
        (∀ u ∈ R₁, (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) ∨
          (∃ v ∈ U2u, v ≠ u ∧ (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ v ∈ e) ∧ 2 ≤ deg (Absorbed N) u)) := by
    intro hle1
    by_cases h0 : U2u.card = 0
    · refine ⟨N0, ∅, by simp, hN0_c, hN0_star, fun _ _ => rfl,
              fun v hv => absurd (card_pos.mpr ⟨v, hv⟩) (by omega),
              hN0_deg_w, fun e he => Or.inl (hN0_only_v0 e he),
              fun u _ => Or.inl fun e he _ => hN0_only_v0 e he⟩
    · have h1 : U2u.card = 1 := by omega
      obtain ⟨v₁, hv1_eq⟩ := card_eq_one.mp h1
      have hv1m : v₁ ∈ U2u := hv1_eq ▸ mem_singleton_self _
      have hv1R2 := (mem_sdiff.mp hv1m).1; have hv1nw := (mem_sdiff.mp hv1m).2
      obtain ⟨γ, hv1γ, z, hz, hP⟩ := uncov_R2_one_color hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp hv1R2).1 (mem_filter.mp hv1R2).2 hv1nw
      have hnotN0 : ({v₁, z} : Block) ∉ Absorbed N0 := fun hm => by
        have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
        rcases hv0m with h | h
        · exact (mem_erase.mp (mem_filter.mp hv1R2).1).1 h.symm
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).1).1 h.symm
      let N1 := addEdgeN N0 γ {v₁, z}
      have hN1c := addUntouched_compat hN0_c rfl hv1γ hz (mem_sdiff.mpr ⟨hP, hnotN0⟩)
      have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({v₁, z} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnotN0 x
      refine ⟨N1, {γ}, by simp, hN1c,
        fun i => by dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN0_star i); exact hN0_star i,
        fun i hi => by dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_singleton_self _))]; rfl,
        fun v hv => by rw [hv1_eq, mem_singleton] at hv; subst v; rw [hN1d v₁, if_pos (mem_insert_self _ _)]; omega,
        fun v hv => by rw [hN1d v]; have := hN0_deg_w v hv; omega,
        fun e he => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr ⟨v₁, hv1m, mem_insert_self _ _⟩
          · exact Or.inl (hN0_only_v0 e he'),
        fun u huR1 => ?_⟩
      by_cases huz : u = z
      · subst huz; right
        have hv1u : v₁ ≠ u := (mem_erase.mp hz).1.symm
        refine ⟨v₁, hv1m, hv1u, fun e he _ => ?_, ?_⟩
        · rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr (mem_insert_self _ _)
          · exact Or.inl (hN0_only_v0 e he')
        · rw [hN1d u, if_pos (mem_insert_of_mem (mem_singleton_self _))]
          have := hN0_deg_w u (hR1_sub huR1); omega
      · left; intro e he hue
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | h
          · exact absurd huR1 (disjoint_right.mp hR12_disj hv1R2)
          · exact absurd h huz
        · exact hN0_only_v0 e he'
  -- Split by R₁.card ∈ {0, 1, 2, 3}!
  have hr1_cases : R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2 ∨ R₁.card = 3 := by omega
  change R₁.card = 2 at hr1_2
  -- CASE r₁ = 2! U2u.card ≤ 1!
  have hr2_le4 : R₂.card ≤ 4 := (hrb.2.2.1 hr1_2).1
  have hU2_le1 : U2u.card ≤ 1 := by split_ifs at hU2u_card_bound <;> omega
  obtain ⟨N1, used1, hused1, hN1c, hN1s, hN1u, hU2d1, hwd1, hN1_e_all, hu_state⟩ := hhandle_le1_U2u hU2_le1
  obtain ⟨u₁, u₂, hu12, hR1_eq⟩ := card_eq_two.mp hr1_2
  have hu1R1 : u₁ ∈ R₁ := by rw [hR1_eq]; simp
  have hu2R1 : u₂ ∈ R₁ := by rw [hR1_eq]; simp
  have hf1_4 : (free0 u₁).card = 4 := hfree0_R1 u₁ hu1R1
  have hf2_4 : (free0 u₂).card = 4 := hfree0_R1 u₂ hu2R1
  -- Helper to finish when u₁ has ≥1 extra edge (z₁ ≠ u₁) and u₂ has ≥1 extra edge (z₂ ≠ u₂) and we can pick colors!
  have hP12 : ({u₁, u₂} : Block) ∉ PSet L := by
    obtain ⟨a, ha, b, hb, hab, hnot⟩ := hP12_not
    change a ∈ R₁ at ha; change b ∈ R₁ at hb
    rw [hR1_eq, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact absurd rfl hab
    · exact hnot
    · rw [pair_comm]; exact hnot
    · exact absurd rfl hab
  -- Case 2b: {u₁, u₂} ∉ PSet L => u₁, u₂ share their unique triple t12!
  have hex_t : ∃ t ∈ TSet L, ({u₁, u₂} : Block) ⊆ t := by
    by_contra hno; push Not at hno
    exact hP12 (pair_mem_of_not_in_triple hsize hlin hcov hu12 hno)
  obtain ⟨t12, ht12T, hsub12⟩ := hex_t
  have hu1t : u₁ ∈ t12 := hsub12 (by simp); have hu2t : u₂ ∈ t12 := hsub12 (by simp)
  obtain ⟨γw1, _, hγw1⟩ := mem_image.mp (hR1_sub hu1R1)
  obtain ⟨γw2, _, hγw2⟩ := mem_image.mp (hR1_sub hu2R1)
  have hgw12 : γw1 ≠ γw2 := fun h => hu12 (hγw1.symm.trans (h ▸ hγw2))
  -- c ⟨t12, ht12T⟩ is the unique triple-color of BOTH u₁ and u₂, distinct from γw1 and γw2!
  let γt := c ⟨t12, ht12T⟩
  have hu1_in_S : ∀ γ : Fin 6, u₁ ∈ SCol6 c γ ↔ γ = γt := by
    intro γ; constructor
    · intro h; obtain ⟨A, hcA, hu1A⟩ := mem_SCol6.mp h
      have h1 := (mem_filter.mp hu1R1).2
      obtain ⟨t0, ht0eq⟩ := card_eq_one.mp h1
      have heqA : A.1 = t0 := mem_singleton.mp (ht0eq ▸ mem_filter.mpr ⟨A.2, hu1A⟩)
      have heqt : t12 = t0 := mem_singleton.mp (ht0eq ▸ mem_filter.mpr ⟨ht12T, hu1t⟩)
      have hAt : A = ⟨t12, ht12T⟩ := Subtype.ext (heqA.trans heqt.symm)
      exact hcA.symm.trans (congrArg c hAt)
    · rintro rfl; exact mem_SCol6.mpr ⟨⟨t12, ht12T⟩, rfl, hu1t⟩
  have hu2_in_S : ∀ γ : Fin 6, u₂ ∈ SCol6 c γ ↔ γ = γt := by
    intro γ; constructor
    · intro h; obtain ⟨A, hcA, hu2A⟩ := mem_SCol6.mp h
      have h1 := (mem_filter.mp hu2R1).2
      obtain ⟨t0, ht0eq⟩ := card_eq_one.mp h1
      have heqA : A.1 = t0 := mem_singleton.mp (ht0eq ▸ mem_filter.mpr ⟨A.2, hu2A⟩)
      have heqt : t12 = t0 := mem_singleton.mp (ht0eq ▸ mem_filter.mpr ⟨ht12T, hu2t⟩)
      have hAt : A = ⟨t12, ht12T⟩ := Subtype.ext (heqA.trans heqt.symm)
      exact hcA.symm.trans (congrArg c hAt)
    · rintro rfl; exact mem_SCol6.mpr ⟨⟨t12, ht12T⟩, rfl, hu2t⟩
  have hgw1_ne_t : γw1 ≠ γt := fun h => (mem_sdiff.mp (hw_av γw1)).2 (hγw1.symm ▸ (hu1_in_S γw1).mpr h)
  have hgw2_ne_t : γw2 ≠ γt := fun h => (mem_sdiff.mp (hw_av γw2)).2 (hγw2.symm ▸ (hu2_in_S γw2).mpr h)
  have hgw2_in_f1 : γw2 ∈ free0 u₁ := mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hγw2.symm ▸ hu12,
    mem_sdiff.mpr ⟨(mem_filter.mp hu1R1).1, fun h => hgw2_ne_t ((hu1_in_S γw2).mp h)⟩⟩⟩
  have hgw1_in_f2 : γw1 ∈ free0 u₂ := mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hγw1.symm ▸ hu12.symm,
    mem_sdiff.mpr ⟨(mem_filter.mp hu2R1).1, fun h => hgw1_ne_t ((hu2_in_S γw1).mp h)⟩⟩⟩
  have hgw1_not_f1 : γw1 ∉ free0 u₁ := fun hm => (mem_erase.mp (mem_filter.mp hm).2).1 hγw1.symm
  have hgw2_not_f2 : γw2 ∉ free0 u₂ := fun hm => (mem_erase.mp (mem_filter.mp hm).2).1 hγw2.symm
  have hI12_eq : free0 u₁ ∩ free0 u₂ = (free0 u₁).erase γw2 := by
    ext γ; simp only [free0, mem_inter, mem_erase, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _, h1s⟩, ⟨h2, _, _⟩⟩
      exact ⟨fun h => h2 (h ▸ hγw2.symm), h1, ⟨(mem_erase.mp (mem_filter.mp hu1R1).1).1, trivial⟩, h1s⟩
    · rintro ⟨hne2, h1, _, h1s⟩
      have hne_t : γ ≠ γt := fun h => h1s ((hu1_in_S γ).mpr h)
      exact ⟨⟨h1, ⟨(mem_erase.mp (mem_filter.mp hu1R1).1).1, trivial⟩, h1s⟩,
             ⟨fun h => hne2 (hw_inj (h.symm.trans hγw2.symm)), ⟨(mem_erase.mp (mem_filter.mp hu2R1).1).1, trivial⟩, fun h => hne_t ((hu2_in_S γ).mp h)⟩⟩
  have hI12_card : (free0 u₁ ∩ free0 u₂).card = 3 := by rw [hI12_eq, card_erase_of_mem hgw2_in_f1, hf1_4]
  -- Helper: finish a ∈ {u₁, u₂} using an untouched γ_other (where w γ_other = b ∈ t12.erase a) AND an untouched γ_aux ∈ free0 a!
  have hstep_excl : ∀ (a b : Point) (ga : Fin 6) (N : Fin 6 → Space) (used : Finset (Fin 6)),
      a ∈ R₁ → a ∈ t12 → b ∈ t12 → b ≠ a → w ga = b → ga ∈ free0 a → ga ∉ used →
      Compatible L c N → (∀ i, ({v₀, w i} : Block) ∈ N i) → (∀ i ∉ used, N i = {{v₀, w i}}) →
      (∀ x, x = a → (∀ e ∈ Absorbed N, a ∈ e → v₀ ∈ e) ∨ (∃ z₀, z₀ ≠ a ∧ (∀ e ∈ Absorbed N, a ∈ e → v₀ ∈ e ∨ z₀ ∈ e) ∧ 2 ≤ deg (Absorbed N) a)) →
      1 ≤ deg (Absorbed N) a → (∃ γc ∈ free0 a \ insert ga used, True) →
      ∃ N' : Fin 6 → Space, ∃ used' : Finset (Fin 6),
        (∃ γc ∈ free0 a \ insert ga used, used' = insert ga (insert γc used)) ∧
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ used', N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N) x ≤ deg (Absorbed N') x) ∧
        (∀ e ∈ Absorbed N', e ∉ Absorbed N → a ∈ e) ∧ 3 ≤ deg (Absorbed N') a := by
    intro a b ga N used haR1 hat hbt hba hwga hgaf hgau hNc hNs hNu hastate hda1 ⟨γc, hγc, _⟩
    have hb_out : b ∉ ((V11 v₀ \ SCol6 c ga).erase (w ga)).erase a := fun hm =>
      (mem_erase.mp (mem_erase.mp hm).2).1 hwga.symm
    rcases hastate a rfl with h0e | ⟨z₀, hz0a, h1e, hda2⟩
    · have hγcf := (mem_sdiff.mp hγc).1; have hγcu := (mem_sdiff.mp hγc).2
      have hγc_ne_ga : γc ≠ ga := fun h => hγcu (h ▸ mem_insert_self _ _)
      have hγc_nu : γc ∉ used := fun h => hγcu (mem_insert_of_mem h)
      obtain ⟨z1, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp haR1).1 (mem_filter.mp haR1).2 h0e (mem_filter.mp hγcf).2
      let N' := addEdgeN N γc {a, z1}
      have hN'c := addUntouched_compat hNc (hNu γc hγc_nu) (mem_filter.mp hγcf).2 hz1 he1
      have hN's : ∀ i, ({v₀, w i} : Block) ∈ N' i := fun i => by
        dsimp only [N', addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      have hN'u : N' ga = {{v₀, w ga}} := by dsimp only [N', addEdgeN]; rw [if_neg hγc_ne_ga.symm]; exact hNu ga hgau
      have hN'd : ∀ x, deg (Absorbed N') x = deg (Absorbed N) x + if x ∈ ({a, z1} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
      have h1e' : ∀ e ∈ Absorbed N', a ∈ e → v₀ ∈ e ∨ z1 ∈ e := fun e he hae => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
        · exact Or.inl (h0e e he' hae)
      obtain ⟨z2, hz2, he2⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp haR1).1 (mem_filter.mp haR1).2 (mem_erase.mp hz1).1 h1e' (mem_filter.mp hgaf).2
        (Or.inr ⟨t12, ht12T, hat, b, mem_erase.mpr ⟨hba, hbt⟩, hb_out⟩)
      let N'' := addEdgeN N' ga {a, z2}
      have hN''c := addUntouched_compat hN'c hN'u (mem_filter.mp hgaf).2 hz2 he2
      have hN''s : ∀ i, ({v₀, w i} : Block) ∈ N'' i := fun i => by
        dsimp only [N'', addEdgeN]; split_ifs; exact mem_insert_of_mem (hN's i); exact hN's i
      have hN''d : ∀ x, deg (Absorbed N'') x = deg (Absorbed N') x + if x ∈ ({a, z2} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he2).2 x
      refine ⟨N'', insert ga (insert γc used), ⟨γc, hγc, rfl⟩, hN''c, hN''s, ?_, ?_, ?_, ?_⟩
      · intro i hi; dsimp only [N'', N', addEdgeN]
        rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _)),
            if_neg (fun h => hi (mem_insert_of_mem (by subst h; exact mem_insert_self _ _)))]
        exact hNu i (fun h => hi (mem_insert_of_mem (mem_insert_of_mem h)))
      · intro x; rw [hN''d x, hN'd x]; omega
      · intro e he hnot; rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact mem_insert_self _ _
        · rw [absorbed_addEdgeN] at he'; rcases mem_insert.mp he' with rfl | he''
          · exact mem_insert_self _ _
          · exact absurd he'' hnot
      · rw [hN''d a, if_pos (mem_insert_self _ _), hN'd a, if_pos (mem_insert_self _ _)]; omega
    · obtain ⟨z2, hz2, he2⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp haR1).1 (mem_filter.mp haR1).2 hz0a h1e (mem_filter.mp hgaf).2
        (Or.inr ⟨t12, ht12T, hat, b, mem_erase.mpr ⟨hba, hbt⟩, hb_out⟩)
      let N' := addEdgeN N ga {a, z2}
      have hN'c := addUntouched_compat hNc (hNu ga hgau) (mem_filter.mp hgaf).2 hz2 he2
      have hN's : ∀ i, ({v₀, w i} : Block) ∈ N' i := fun i => by
        dsimp only [N', addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      have hN'd : ∀ x, deg (Absorbed N') x = deg (Absorbed N) x + if x ∈ ({a, z2} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he2).2 x
      -- Wait: rewrite existential cleanly so both branches return the same conjunction!
      refine ⟨N', insert ga (insert γc used), ⟨γc, hγc, rfl⟩, hN'c, hN's, ?_, ?_, ?_, ?_⟩
      · intro i hi; dsimp only [N', addEdgeN]
        rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun h => hi (mem_insert_of_mem (mem_insert_of_mem h)))
      · intro x; rw [hN'd x]; omega
      · intro e he hnot; rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exact mem_insert_self _ _
        · exact absurd he' hnot
      · rw [hN'd a, if_pos (mem_insert_self _ _)]; omega
  -- Now split: (γw2 ∉ used1 ∧ γw1 ∉ used1) vs (γw2 ∈ used1) vs (γw1 ∈ used1)!
  have hstate_pres : ∀ (a b : Point) (N N' : Fin 6 → Space), a ≠ b →
      (∀ e ∈ Absorbed N', e ∉ Absorbed N → a ∈ e) →
      ({a, b} : Block) ∉ PSet L → Compatible L c N' →
      ((∀ e ∈ Absorbed N, b ∈ e → v₀ ∈ e) ∨ (∃ z₀, z₀ ≠ b ∧ (∀ e ∈ Absorbed N, b ∈ e → v₀ ∈ e ∨ z₀ ∈ e) ∧ 2 ≤ deg (Absorbed N) b)) →
      (∀ x, deg (Absorbed N) x ≤ deg (Absorbed N') x) →
      ((∀ e ∈ Absorbed N', b ∈ e → v₀ ∈ e) ∨ (∃ z₀, z₀ ≠ b ∧ (∀ e ∈ Absorbed N', b ∈ e → v₀ ∈ e ∨ z₀ ∈ e) ∧ 2 ≤ deg (Absorbed N') b)) := by
    intro a b N N' hneab hnew hnab hN'c hst hmono
    have hno_ab : ∀ e ∈ Absorbed N', e ∉ Absorbed N → b ∉ e := fun e he hnot hbe => by
      have hae := hnew e he hnot
      obtain ⟨γ, _, heγ⟩ := mem_biUnion.mp he
      have heP := (Compatible.pairs hN'c) γ heγ
      have he2 : e.card = 2 := (mem_filter.mp heP).2
      have hsub : ({a, b} : Block) ⊆ e := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hae; exact hbe

      have heq : e = {a, b} := (eq_of_subset_of_card_le hsub (by rw [he2, card_pair hneab])).symm
      exact hnab (heq ▸ heP)
    rcases hst with h0 | ⟨z₀, hz0, h1, hd2⟩
    · exact Or.inl fun e he hbe => by
        by_cases hm : e ∈ Absorbed N; exact h0 e hm hbe; exact absurd hbe (hno_ab e he hm)
    · exact Or.inr ⟨z₀, hz0, fun e he hbe => by
        by_cases hm : e ∈ Absorbed N; exact h1 e hm hbe; exact absurd hbe (hno_ab e he hm),
        hd2.trans (hmono b)⟩
  by_cases hgw2u : γw2 ∈ used1
  · -- used1 = {γw2}, so γw1 ∉ used1 and ALL 3 colors of free0 u₁ ∩ free0 u₂ are untouched!
    have hused1_eq : used1 = {γw2} := eq_of_subset_of_card_le
      (fun x hx => by
        by_contra hne; rw [mem_singleton] at hne
        have : 2 ≤ used1.card := by have hc := card_le_card (show ({x, γw2} : Finset (Fin 6)) ⊆ used1 from fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl|rfl; exact hx; exact hgw2u); rw [card_pair hne] at hc; exact hc
        omega) (by rw [card_singleton]; exact card_pos.mpr ⟨γw2, hgw2u⟩)
    have hI12_disj : free0 u₁ \ used1 = free0 u₁ ∩ free0 u₂ := by
      rw [hused1_eq, hI12_eq]; ext x; simp [mem_sdiff, mem_erase, and_comm]
    have hf1_3 : 3 ≤ (free0 u₁ \ used1).card := by rw [hI12_disj, hI12_card]
    -- Finish u₁ inside free0 u₁ \ used1 = free0 u₁ ∩ free0 u₂ (touches ≤ 2 colors, leaving ≥ 1 color in free0 u₁ ∩ free0 u₂ AND γw1!)
    have hu1_step : ∃ N2 : Fin 6 → Space, ∃ used2 : Finset (Fin 6),
        used2.card ≤ 3 ∧ γw1 ∉ used2 ∧ 1 ≤ ((free0 u₁ ∩ free0 u₂) \ used2).card ∧
        Compatible L c N2 ∧ (∀ i, ({v₀, w i} : Block) ∈ N2 i) ∧ (∀ i ∉ used2, N2 i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N1) x ≤ deg (Absorbed N2) x) ∧
        (∀ e ∈ Absorbed N2, e ∉ Absorbed N1 → u₁ ∈ e) ∧ 3 ≤ deg (Absorbed N2) u₁ := by
      rcases hu_state u₁ hu1R1 with h0e | ⟨v, _, hvu, h1e, hdu2⟩
      · obtain ⟨γ₁, hγ1'⟩ := card_pos.mp (by omega : 0 < (free0 u₁ \ used1).card)
        obtain ⟨z₁, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
          (mem_filter.mp hu1R1).1 (mem_filter.mp hu1R1).2 h0e (mem_filter.mp (mem_sdiff.mp hγ1').1).2
        let Na := addEdgeN N1 γ₁ {u₁, z₁}
        have hNac := addUntouched_compat hN1c (hN1u γ₁ (mem_sdiff.mp hγ1').2) (mem_filter.mp (mem_sdiff.mp hγ1').1).2 hz1 he1
        have hNas : ∀ i, ({v₀, w i} : Block) ∈ Na i := fun i => by
          dsimp only [Na, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN1s i); exact hN1s i
        have hNau : ∀ i ∉ insert γ₁ used1, Na i = {{v₀, w i}} := fun i hi => by
          dsimp only [Na, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
          exact hN1u i (fun h => hi (mem_insert_of_mem h))
        have hNad : ∀ x, deg (Absorbed Na) x = deg (Absorbed N1) x + if x ∈ ({u₁, z₁} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
        have h1ea : ∀ e ∈ Absorbed Na, u₁ ∈ e → v₀ ∈ e ∨ z₁ ∈ e := fun e he hu1e => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
          · exact Or.inl (h0e e he' hu1e)
        have hf1a : 2 ≤ (free0 u₁ \ insert γ₁ used1).card := by
          have heq : free0 u₁ \ insert γ₁ used1 = (free0 u₁ \ used1).erase γ₁ := by ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
          rw [heq, card_erase_of_mem hγ1']; omega
        obtain ⟨γ₂, hγ2', z₂, hz2, hNbc, hNbs, hNbu, hNbd, hdu3'⟩ :=
          hfinish_1 Na (insert γ₁ used1) u₁ z₁ hNac hNas hNau hu1R1 (mem_erase.mp hz1).1 h1ea
            (by rw [hNad u₁, if_pos (mem_insert_self _ _)]; have := hwd1 u₁ (hR1_sub hu1R1); omega) hf1a
        let Nb := addEdgeN Na γ₂ {u₁, z₂}
        let usedb := insert γ₂ (insert γ₁ used1)
        have hγ1_ne : γ₁ ≠ γw1 := fun h => hgw1_not_f1 (h ▸ (mem_sdiff.mp hγ1').1)
        have hγ2_ne : γ₂ ≠ γw1 := fun h => hgw1_not_f1 (h ▸ (mem_sdiff.mp hγ2').1)
        have hgw1_nu : γw1 ∉ usedb := by
          simp only [usedb, hused1_eq, mem_insert, mem_singleton, not_or]
          exact ⟨hγ2_ne.symm, hγ1_ne.symm, hgw12⟩
        have hrem1 : 1 ≤ ((free0 u₁ ∩ free0 u₂) \ usedb).card := by
          have hsub : usedb ∩ (free0 u₁ ∩ free0 u₂) ⊆ {γ₁, γ₂} := fun x hx => by
            have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
            simp only [usedb, hused1_eq, mem_insert, mem_singleton] at hx1
            rcases hx1 with rfl | rfl | rfl
            · exact mem_insert_of_mem (mem_singleton_self _)
            · exact mem_insert_self _ _
            · exact absurd (mem_inter.mp hx2).2 hgw2_not_f2
          have h1 := card_sdiff_add_card_inter (free0 u₁ ∩ free0 u₂) usedb
          rw [inter_comm] at hsub
          have h2 : ((free0 u₁ ∩ free0 u₂) ∩ usedb).card ≤ 2 := (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
          omega
        refine ⟨Nb, usedb, (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega)),
          hgw1_nu, hrem1, hNbc, hNbs, hNbu, fun x => by rw [hNbd x, hNad x]; omega,
          fun e he hnot => by
            rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
            · exact mem_insert_self _ _
            · rw [absorbed_addEdgeN] at he'; rcases mem_insert.mp he' with rfl | he''
              · exact mem_insert_self _ _
              · exact absurd he'' hnot,
          hdu3'⟩
      · obtain ⟨γ₂, hγ2', z₂, hz2, hNbc, hNbs, hNbu, hNbd, hdu3'⟩ :=
          hfinish_1 N1 used1 u₁ v hN1c hN1s hN1u hu1R1 hvu h1e hdu2 (by omega)
        let Nb := addEdgeN N1 γ₂ {u₁, z₂}
        let usedb := insert γ₂ used1
        have hγ2_ne : γ₂ ≠ γw1 := fun h => hgw1_not_f1 (h ▸ (mem_sdiff.mp hγ2').1)
        have hgw1_nu : γw1 ∉ usedb := by
          simp only [usedb, hused1_eq, mem_insert, mem_singleton, not_or]; exact ⟨hγ2_ne.symm, hgw12⟩
        have hrem1 : 1 ≤ ((free0 u₁ ∩ free0 u₂) \ usedb).card := by
          have h1 := card_sdiff_add_card_inter (free0 u₁ ∩ free0 u₂) usedb
          have h2 : ((free0 u₁ ∩ free0 u₂) ∩ usedb).card ≤ usedb.card := card_le_card inter_subset_right
          have h3 : usedb.card ≤ 2 := (card_insert_le _ _).trans (by omega)
          omega
        refine ⟨Nb, usedb, (card_insert_le _ _).trans (by omega), hgw1_nu, hrem1, hNbc, hNbs, hNbu,
          fun x => by rw [hNbd x]; omega,
          fun e he hnot => by
            rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
            · exact mem_insert_self _ _
            · exact absurd he' hnot,
          hdu3'⟩
    obtain ⟨N2, used2, _, hgw1_nu2, hrem1, hN2c, hN2s, hN2u, hmono2, hnew2, hdu1_3⟩ := hu1_step
    obtain ⟨γc, hγc⟩ := card_pos.mp hrem1
    have hγc_in : γc ∈ free0 u₂ \ insert γw1 used2 :=
      mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hγc).1).2, fun hm => by
        rcases mem_insert.mp hm with rfl | hm2
        · exact hgw1_not_f1 (mem_inter.mp (mem_sdiff.mp hγc).1).1
        · exact (mem_sdiff.mp hγc).2 hm2⟩
    have hu2_st2 := hstate_pres u₁ u₂ N1 N2 hu12 hnew2 hP12 hN2c
      (by rcases hu_state u₂ hu2R1 with h0 | ⟨v, _, hvu, h1, hd⟩; exact Or.inl h0; exact Or.inr ⟨v, hvu, h1, hd⟩) hmono2
    obtain ⟨N3, _, _, hN3c, hN3s, _, hmono3, _, hdu2_3⟩ := hstep_excl u₂ u₁ γw1 N2 used2 hu2R1 hu2t hu1t hu12 hγw1 hgw1_in_f2 hgw1_nu2
      hN2c hN2s hN2u (fun _ _ => hu2_st2) ((hwd1 u₂ (hR1_sub hu2R1)).trans (hmono2 u₂)) ⟨γc, hγc_in, trivial⟩
    exact ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
        (fun u hu => by
          change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
          · exact hdu1_3.trans (hmono3 u₁)
          · exact hdu2_3)
        (fun x hx => ((hU2d1 x hx).trans (hmono2 x)).trans (hmono3 x))⟩
  · by_cases hgw1u : γw1 ∈ used1
    · -- Symmetric to γw2 ∈ used1: swap u₁ ↔ u₂!
      have hused1_eq : used1 = {γw1} := eq_of_subset_of_card_le
        (fun x hx => by
          by_contra hne; rw [mem_singleton] at hne
          have : 2 ≤ used1.card := by have hc := card_le_card (show ({x, γw1} : Finset (Fin 6)) ⊆ used1 from fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl|rfl; exact hx; exact hgw1u); rw [card_pair hne] at hc; exact hc
          omega) (by rw [card_singleton]; exact card_pos.mpr ⟨γw1, hgw1u⟩)
      have hI21_disj : free0 u₂ \ used1 = free0 u₁ ∩ free0 u₂ := by
        rw [hused1_eq]; ext γ; simp only [mem_sdiff, mem_singleton, mem_inter]
        constructor
        · rintro ⟨h2, hne1⟩
          have hne_t : γ ≠ γt := fun h => (mem_sdiff.mp (mem_erase.mp (mem_filter.mp h2).2).2).2 ((hu2_in_S γ).mpr h)
          refine ⟨mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne1 (hw_inj (h.symm.trans hγw1.symm)),
            mem_sdiff.mpr ⟨(mem_filter.mp hu1R1).1, fun h => hne_t ((hu1_in_S γ).mp h)⟩⟩⟩, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => hgw1_not_f1 (h ▸ h1)⟩
      have hf2_3 : 3 ≤ (free0 u₂ \ used1).card := by rw [hI21_disj, hI12_card]
      have hu2_step : ∃ N2 : Fin 6 → Space, ∃ used2 : Finset (Fin 6),
          γw2 ∉ used2 ∧ 1 ≤ ((free0 u₁ ∩ free0 u₂) \ used2).card ∧
          Compatible L c N2 ∧ (∀ i, ({v₀, w i} : Block) ∈ N2 i) ∧ (∀ i ∉ used2, N2 i = {{v₀, w i}}) ∧
          (∀ x, deg (Absorbed N1) x ≤ deg (Absorbed N2) x) ∧
          (∀ e ∈ Absorbed N2, e ∉ Absorbed N1 → u₂ ∈ e) ∧ 3 ≤ deg (Absorbed N2) u₂ := by
        rcases hu_state u₂ hu2R1 with h0e | ⟨v, _, hvu, h1e, hdu2⟩
        · obtain ⟨γ₁, hγ1'⟩ := card_pos.mp (by omega : 0 < (free0 u₂ \ used1).card)
          obtain ⟨z₁, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
            (mem_filter.mp hu2R1).1 (mem_filter.mp hu2R1).2 h0e (mem_filter.mp (mem_sdiff.mp hγ1').1).2
          let Na := addEdgeN N1 γ₁ {u₂, z₁}
          have hNac := addUntouched_compat hN1c (hN1u γ₁ (mem_sdiff.mp hγ1').2) (mem_filter.mp (mem_sdiff.mp hγ1').1).2 hz1 he1
          have hNas : ∀ i, ({v₀, w i} : Block) ∈ Na i := fun i => by
            dsimp only [Na, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN1s i); exact hN1s i
          have hNau : ∀ i ∉ insert γ₁ used1, Na i = {{v₀, w i}} := fun i hi => by
            dsimp only [Na, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
            exact hN1u i (fun h => hi (mem_insert_of_mem h))
          have hNad : ∀ x, deg (Absorbed Na) x = deg (Absorbed N1) x + if x ∈ ({u₂, z₁} : Block) then 1 else 0 :=
            fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
          have h1ea : ∀ e ∈ Absorbed Na, u₂ ∈ e → v₀ ∈ e ∨ z₁ ∈ e := fun e he hu2e => by
            rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
            · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
            · exact Or.inl (h0e e he' hu2e)
          have hf2a : 2 ≤ (free0 u₂ \ insert γ₁ used1).card := by
            have heq : free0 u₂ \ insert γ₁ used1 = (free0 u₂ \ used1).erase γ₁ := by ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
            rw [heq, card_erase_of_mem hγ1']; omega
          obtain ⟨γ₂, hγ2', z₂, hz2, hNbc, hNbs, hNbu, hNbd, hdu3'⟩ :=
            hfinish_1 Na (insert γ₁ used1) u₂ z₁ hNac hNas hNau hu2R1 (mem_erase.mp hz1).1 h1ea
              (by rw [hNad u₂, if_pos (mem_insert_self _ _)]; have := hwd1 u₂ (hR1_sub hu2R1); omega) hf2a
          let Nb := addEdgeN Na γ₂ {u₂, z₂}
          let usedb := insert γ₂ (insert γ₁ used1)
          have hγ1_ne : γ₁ ≠ γw2 := fun h => hgw2_not_f2 (h ▸ (mem_sdiff.mp hγ1').1)
          have hγ2_ne : γ₂ ≠ γw2 := fun h => hgw2_not_f2 (h ▸ (mem_sdiff.mp hγ2').1)
          have hgw2_nu : γw2 ∉ usedb := by
            simp only [usedb, hused1_eq, mem_insert, mem_singleton, not_or]
            exact ⟨hγ2_ne.symm, hγ1_ne.symm, hgw12.symm⟩
          have hrem1 : 1 ≤ ((free0 u₁ ∩ free0 u₂) \ usedb).card := by
            have hsub : usedb ∩ (free0 u₁ ∩ free0 u₂) ⊆ {γ₁, γ₂} := fun x hx => by
              have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
              simp only [usedb, hused1_eq, mem_insert, mem_singleton] at hx1
              rcases hx1 with rfl | rfl | rfl
              · exact mem_insert_of_mem (mem_singleton_self _)
              · exact mem_insert_self _ _
              · exact absurd (mem_inter.mp hx2).1 hgw1_not_f1
            have h1 := card_sdiff_add_card_inter (free0 u₁ ∩ free0 u₂) usedb
            rw [inter_comm] at hsub
            have h2 : ((free0 u₁ ∩ free0 u₂) ∩ usedb).card ≤ 2 := (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
            omega
          refine ⟨Nb, usedb, hgw2_nu, hrem1, hNbc, hNbs, hNbu, fun x => by rw [hNbd x, hNad x]; omega,
            fun e he hnot => by
              rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
              · exact mem_insert_self _ _
              · rw [absorbed_addEdgeN] at he'; rcases mem_insert.mp he' with rfl | he''
                · exact mem_insert_self _ _
                · exact absurd he'' hnot,
            hdu3'⟩
        · obtain ⟨γ₂, hγ2', z₂, hz2, hNbc, hNbs, hNbu, hNbd, hdu3'⟩ :=
            hfinish_1 N1 used1 u₂ v hN1c hN1s hN1u hu2R1 hvu h1e hdu2 (by omega)
          let Nb := addEdgeN N1 γ₂ {u₂, z₂}
          let usedb := insert γ₂ used1
          have hγ2_ne : γ₂ ≠ γw2 := fun h => hgw2_not_f2 (h ▸ (mem_sdiff.mp hγ2').1)
          have hgw2_nu : γw2 ∉ usedb := by
            simp only [usedb, hused1_eq, mem_insert, mem_singleton, not_or]; exact ⟨hγ2_ne.symm, hgw12.symm⟩
          have hrem1 : 1 ≤ ((free0 u₁ ∩ free0 u₂) \ usedb).card := by
            have h1 := card_sdiff_add_card_inter (free0 u₁ ∩ free0 u₂) usedb
            have h2 : ((free0 u₁ ∩ free0 u₂) ∩ usedb).card ≤ usedb.card := card_le_card inter_subset_right
            have h3 : usedb.card ≤ 2 := (card_insert_le _ _).trans (by omega)
            omega
          refine ⟨Nb, usedb, hgw2_nu, hrem1, hNbc, hNbs, hNbu, fun x => by rw [hNbd x]; omega,
            fun e he hnot => by
              rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
              · exact mem_insert_self _ _
              · exact absurd he' hnot,
            hdu3'⟩
      obtain ⟨N2, used2, hgw2_nu2, hrem1, hN2c, hN2s, hN2u, hmono2, hnew2, hdu2_3⟩ := hu2_step
      obtain ⟨γc, hγc⟩ := card_pos.mp hrem1
      have hγc_in : γc ∈ free0 u₁ \ insert γw2 used2 :=
        mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hγc).1).1, fun hm => by
          rcases mem_insert.mp hm with rfl | hm2
          · exact hgw2_not_f2 (mem_inter.mp (mem_sdiff.mp hγc).1).2
          · exact (mem_sdiff.mp hγc).2 hm2⟩
      have hP21 : ({u₂, u₁} : Block) ∉ PSet L := by rw [pair_comm]; exact hP12
      have hu1_st2 := hstate_pres u₂ u₁ N1 N2 hu12.symm hnew2 hP21 hN2c
        (by rcases hu_state u₁ hu1R1 with h0 | ⟨v, _, hvu, h1, hd⟩; exact Or.inl h0; exact Or.inr ⟨v, hvu, h1, hd⟩) hmono2
      obtain ⟨N3, _, _, hN3c, hN3s, _, hmono3, _, hdu1_3⟩ := hstep_excl u₁ u₂ γw2 N2 used2 hu1R1 hu1t hu2t hu12.symm hγw2 hgw2_in_f1 hgw2_nu2
        hN2c hN2s hN2u (fun _ _ => hu1_st2) ((hwd1 u₁ (hR1_sub hu1R1)).trans (hmono2 u₁)) ⟨γc, hγc_in, trivial⟩
      exact ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
          (fun u hu => by
            change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
            · exact hdu1_3
            · exact hdu2_3.trans (hmono3 u₂))
          (fun x hx => ((hU2d1 x hx).trans (hmono2 x)).trans (hmono3 x))⟩
    · -- Neither γw1 nor γw2 is in used1! (free0 u₁ ∩ free0 u₂) \ used1 has card ≥ 2!
      have hrem2 : 2 ≤ ((free0 u₁ ∩ free0 u₂) \ used1).card := by
        have := card_sdiff_add_card_inter (free0 u₁ ∩ free0 u₂) used1
        have : ((free0 u₁ ∩ free0 u₂) ∩ used1).card ≤ used1.card := card_le_card inter_subset_right
        omega
      obtain ⟨γa, h1, γb, h2, hab⟩ := one_lt_card.mp (by omega : 1 < ((free0 u₁ ∩ free0 u₂) \ used1).card)
      have hγa_in : γa ∈ free0 u₁ \ insert γw2 used1 := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h1).1).1, fun hm => by
        rcases mem_insert.mp hm with rfl | h; exact hgw2_not_f2 (mem_inter.mp (mem_sdiff.mp h1).1).2; exact (mem_sdiff.mp h1).2 h⟩
      obtain ⟨N2, used2, ⟨γc, hγc, hused2_eq⟩, hN2c, hN2s, hN2u, hmono2, hnew2, hdu1_3⟩ := hstep_excl u₁ u₂ γw2 N1 used1 hu1R1 hu1t hu2t hu12.symm hγw2 hgw2_in_f1 hgw2u
        hN1c hN1s hN1u (fun _ _ => by rcases hu_state u₁ hu1R1 with h0 | ⟨v, _, hvu, h1, hd⟩; exact Or.inl h0; exact Or.inr ⟨v, hvu, h1, hd⟩)
        (hwd1 u₁ (hR1_sub hu1R1)) ⟨γa, hγa_in, trivial⟩
      -- Note γc might not be γa? No, we passed ⟨γa, hγa_in, trivial⟩ so hstep_excl returned γc = γa! Wait: let's just use `γc = γa` by taking `γb` not equal to `γc`!
        -- Better: since (free0 u₁ ∩ free0 u₂) \ used1 has card ≥ 2, pick γd ∈ ((free0 u₁ ∩ free0 u₂) \ used1).erase γc!
      have hposd : 0 < (((free0 u₁ ∩ free0 u₂) \ used1).erase γc).card := by
        by_cases hm : γc ∈ (free0 u₁ ∩ free0 u₂) \ used1
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨γd, hγd⟩ := card_pos.mp hposd
      have hγd_ne_c := (mem_erase.mp hγd).1; have hγd_m := (mem_erase.mp hγd).2
      have hgw1_nu2 : γw1 ∉ used2 := by
        rw [hused2_eq]; simp only [mem_insert, not_or]
        exact ⟨hgw12, fun h => hgw1_not_f1 (h ▸ (mem_sdiff.mp hγc).1), hgw1u⟩
      have hγd_in : γd ∈ free0 u₂ \ insert γw1 used2 := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hγd_m).1).2, fun hm => by
        rw [hused2_eq] at hm; simp only [mem_insert] at hm
        rcases hm with rfl | rfl | rfl | hm1
        · exact hgw1_not_f1 (mem_inter.mp (mem_sdiff.mp hγd_m).1).1
        · exact hgw2_not_f2 (mem_inter.mp (mem_sdiff.mp hγd_m).1).2
        · exact hγd_ne_c rfl
        · exact (mem_sdiff.mp hγd_m).2 hm1⟩
      have hu2_st2 := hstate_pres u₁ u₂ N1 N2 hu12 hnew2 hP12 hN2c
        (by rcases hu_state u₂ hu2R1 with h0 | ⟨v, _, hvu, h1, hd⟩; exact Or.inl h0; exact Or.inr ⟨v, hvu, h1, hd⟩) hmono2
      obtain ⟨N3, _, _, hN3c, hN3s, _, hmono3, _, hdu2_3⟩ := hstep_excl u₂ u₁ γw1 N2 used2 hu2R1 hu2t hu1t hu12 hγw1 hgw1_in_f2 hgw1_nu2
        hN2c hN2s hN2u (fun _ _ => hu2_st2) ((hwd1 u₂ (hR1_sub hu2R1)).trans (hmono2 u₂)) ⟨γd, hγd_in, trivial⟩
      exact ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
          (fun u hu => by
            change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_singleton] at hu; rcases hu with h | h <;> subst u
            · exact hdu1_3.trans (hmono3 u₁)
            · exact hdu2_3)
          (fun x hx => ((hU2d1 x hx).trans (hmono2 x)).trans (hmono3 x))⟩


set_option maxHeartbeats 2400000 in
private lemma build_feas_r3 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    (hr1_3 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 3) :
    ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
      ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  change R₁.card ≤ 3 ∧ (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) at hrb
  have hR1_le3 : R₁.card ≤ 3 := hrb.1
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hU2u_card_bound : U2u.card ≤ if R₁.card + R₂.card ≤ 5 then 0 else R₁.card + R₂.card - 5 := by
    by_cases hne : U2u.Nonempty
    · have hge5 := hU2_bound hne
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at hge5
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card +
          ((R₁ ∪ R₂) \ univ.image w).card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by
          ext v; simp [mem_filter, mem_inter]
        rw [h1, add_comm]; exact (card_sdiff_add_card_inter (R₁ ∪ R₂) (univ.image w)).symm
      have hU2eq : (R₁ ∪ R₂) \ univ.image w = U2u := by
        ext v; simp only [U2u, mem_sdiff, mem_union]
        exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩,
               fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
      rw [card_union_of_disjoint hR12_disj, hU2eq] at hpart
      split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  -- Helper: free0 u = colors where u ∈ (V11 \ SCol6 c γ).erase (w γ)
  let free0 (u : Point) : Finset (Fin 6) := univ.filter fun γ : Fin 6 => u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ)
  have hfree0_R1 : ∀ u ∈ R₁, (free0 u).card = 4 := by
    intro u hu
    have huV11 := (mem_filter.mp hu).1; have hdu1 := (mem_filter.mp hu).2
    obtain ⟨γw, _, hγw⟩ := mem_image.mp (hR1_sub hu)
    have h1 := count_SCol6_eq_deg hc u
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => u ∈ SCol6 c γ)
    rw [card_univ, Fintype.card_fin, h1, hdu1] at h2
    have hfilt : free0 u = (univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ).erase γw := by
      ext γ; simp only [free0, mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hne, _, hns⟩; exact ⟨fun h => hne (h ▸ hγw.symm), hns⟩
      · rintro ⟨hne, hns⟩; exact ⟨fun h => hne (hw_inj (h.symm.trans hγw.symm)), ⟨(mem_erase.mp huV11).1, trivial⟩, hns⟩
    have hγw_in : γw ∈ univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ :=
      mem_filter.mpr ⟨mem_univ _, hγw ▸ (mem_sdiff.mp (hw_av γw)).2⟩
    rw [hfilt, card_erase_of_mem hγw_in]; omega
  -- Base starSeed N0
  let N0 := starSeed v₀ w
  have hN0_c : Compatible L c N0 := starSeed_compat hsize hlin hcov hmax hv₀ hw_inj hw_av
  have hN0_star : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N0 γ := fun γ => mem_singleton_self _
  have hN0_deg_w : ∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N0) v := by
    intro v hv; obtain ⟨γ, _, rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨{v₀, w γ}, mem_filter.mpr ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hN0_star γ⟩, by simp⟩⟩
  have hN0_only_v0 : ∀ e ∈ Absorbed N0, v₀ ∈ e := by
    intro e he; obtain ⟨γ, _, heγ⟩ := mem_biUnion.mp he
    dsimp only [N0] at heγ; rw [starSeed, mem_singleton] at heγ; rw [heγ]; exact mem_insert_self _ _
  -- Helper: given N with star edges and u ∈ R₁, finish u using untouched colors!
  -- (a) If u has 1 extra edge {u, z₀} (z₀ ≠ u) and 2 untouched colors in free0 u:
  have hfinish_1 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u z₀ : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → z₀ ≠ u → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ z₀ ∈ e) → 2 ≤ deg (Absorbed N) u →
      2 ≤ (free0 u \ used).card →
      ∃ γ ∈ free0 u \ used, ∃ z ∈ ((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u,
        let N' := addEdgeN N γ {u, z}
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ used, N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N') x = deg (Absorbed N) x + if x ∈ ({u, z} : Block) then 1 else 0) ∧
        3 ≤ deg (Absorbed N') u := by
    intro N used u z₀ hNc hNs hNu huR1 hz0u hNu_e hdu2 hfree2
    obtain ⟨γ₁, h1, γ₂, h2, h12⟩ := one_lt_card.mp (by omega : 1 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp h1).1; have hγ1u := (mem_sdiff.mp h1).2
    have hγ2f := (mem_sdiff.mp h2).1; have hγ2u := (mem_sdiff.mp h2).2
    have hu1 := (mem_filter.mp hγ1f).2; have hu2 := (mem_filter.mp hγ2f).2
    rcases untouched_R1_step1 hsize hlin hcov hmax hv₀ hc hpair hw_av (mem_filter.mp huR1).1
        (mem_filter.mp huR1).2 hz0u hNu_e h12 hu1 hu2 with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · refine ⟨γ₁, h1, z, hz, addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
    · refine ⟨γ₂, h2, z, hz, addUntouched_compat hNc (hNu γ₂ hγ2u) hu2 hz he, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
      · intro i hi; dsimp only [addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
        exact hNu i (fun hm => hi (mem_insert_of_mem hm))
      · intro x; exact deg_absorbed_addEdgeN (mem_sdiff.mp he).2 x
      · rw [deg_absorbed_addEdgeN (mem_sdiff.mp he).2 u, if_pos (mem_insert_self _ _)]; omega
  -- (b) If u has 0 extra edges and 3 untouched colors in free0 u:
  have hfinish_0 : ∀ (N : Fin 6 → Space) (used : Finset (Fin 6)) (u : Point),
      Compatible L c N → (∀ γ, ({v₀, w γ} : Block) ∈ N γ) → (∀ γ ∉ used, N γ = {{v₀, w γ}}) →
      u ∈ R₁ → (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) → 1 ≤ deg (Absorbed N) u →
      3 ≤ (free0 u \ used).card →
      ∃ N' : Fin 6 → Space, ∃ γ₁ γ₂ : Fin 6, γ₁ ∈ free0 u \ used ∧ γ₂ ∈ free0 u \ used ∧
        Compatible L c N' ∧ (∀ i, ({v₀, w i} : Block) ∈ N' i) ∧
        (∀ i ∉ insert γ₂ (insert γ₁ used), N' i = {{v₀, w i}}) ∧
        (∀ x, deg (Absorbed N) x ≤ deg (Absorbed N') x) ∧ 3 ≤ deg (Absorbed N') u := by
    intro N used u hNc hNs hNu huR1 hNu_e hdu1 hfree3
    obtain ⟨γ₁, hγ1⟩ := card_pos.mp (by omega : 0 < (free0 u \ used).card)
    have hγ1f := (mem_sdiff.mp hγ1).1; have hγ1u := (mem_sdiff.mp hγ1).2
    have hu1 := (mem_filter.mp hγ1f).2
    obtain ⟨z₁, hz1, he1⟩ := untouched_R1_step0 hsize hlin hcov hmax hv₀ hc hpair hw_av
      (mem_filter.mp huR1).1 (mem_filter.mp huR1).2 hNu_e hu1
    let N1 := addEdgeN N γ₁ {u, z₁}
    have hN1c := addUntouched_compat hNc (hNu γ₁ hγ1u) hu1 hz1 he1
    have hN1s : ∀ i, ({v₀, w i} : Block) ∈ N1 i := fun i => by
      dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hNs i); exact hNs i
    have hN1u : ∀ i ∉ insert γ₁ used, N1 i = {{v₀, w i}} := fun i hi => by
      dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_insert_self _ _))]
      exact hNu i (fun hm => hi (mem_insert_of_mem hm))
    have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N) x + if x ∈ ({u, z₁} : Block) then 1 else 0 :=
      fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he1).2 x
    have hN1_e : ∀ e ∈ Absorbed N1, u ∈ e → v₀ ∈ e ∨ z₁ ∈ e := by
      intro e he hue; rw [absorbed_addEdgeN] at he
      rcases mem_insert.mp he with rfl | he'
      · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inl (hNu_e e he' hue)
    have hfree2 : 2 ≤ (free0 u \ insert γ₁ used).card := by
      have heq : free0 u \ insert γ₁ used = (free0 u \ used).erase γ₁ := by
        ext γ; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [heq, card_erase_of_mem hγ1]; omega
    have hdu2 : 2 ≤ deg (Absorbed N1) u := by rw [hN1d u, if_pos (mem_insert_self _ _)]; omega
    obtain ⟨γ₂, hγ2, z₂, hz2, hN2c, hN2s, hN2u, hN2d, hdu3⟩ :=
      hfinish_1 N1 (insert γ₁ used) u z₁ hN1c hN1s hN1u huR1 (mem_erase.mp hz1).1 hN1_e hdu2 hfree2
    refine ⟨addEdgeN N1 γ₂ {u, z₂}, γ₁, γ₂, hγ1,
            mem_sdiff.mpr ⟨(mem_sdiff.mp hγ2).1, fun hm => (mem_sdiff.mp hγ2).2 (mem_insert_of_mem hm)⟩,
            hN2c, hN2s, hN2u, fun x => by rw [hN2d x, hN1d x]; omega, hdu3⟩
  -- Helper: handle 0 or 1 vertex of U2u using at most 1 color!
  have hhandle_le1_U2u : U2u.card ≤ 1 →
    ∃ N : Fin 6 → Space, ∃ used : Finset (Fin 6), used.card ≤ 1 ∧
        Compatible L c N ∧ (∀ i, ({v₀, w i} : Block) ∈ N i) ∧
        (∀ i ∉ used, N i = {{v₀, w i}}) ∧
        (∀ v ∈ U2u, 1 ≤ deg (Absorbed N) v) ∧
        (∀ v ∈ univ.image w, 1 ≤ deg (Absorbed N) v) ∧
        (∀ e ∈ Absorbed N, v₀ ∈ e ∨ ∃ v ∈ U2u, v ∈ e) ∧
        (∀ u ∈ R₁, (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e) ∨
          (∃ v ∈ U2u, v ≠ u ∧ (∀ e ∈ Absorbed N, u ∈ e → v₀ ∈ e ∨ v ∈ e) ∧ 2 ≤ deg (Absorbed N) u)) := by
    intro hle1
    by_cases h0 : U2u.card = 0
    · refine ⟨N0, ∅, by simp, hN0_c, hN0_star, fun _ _ => rfl,
              fun v hv => absurd (card_pos.mpr ⟨v, hv⟩) (by omega),
              hN0_deg_w, fun e he => Or.inl (hN0_only_v0 e he),
              fun u _ => Or.inl fun e he _ => hN0_only_v0 e he⟩
    · have h1 : U2u.card = 1 := by omega
      obtain ⟨v₁, hv1_eq⟩ := card_eq_one.mp h1
      have hv1m : v₁ ∈ U2u := hv1_eq ▸ mem_singleton_self _
      have hv1R2 := (mem_sdiff.mp hv1m).1; have hv1nw := (mem_sdiff.mp hv1m).2
      obtain ⟨γ, hv1γ, z, hz, hP⟩ := uncov_R2_one_color hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp hv1R2).1 (mem_filter.mp hv1R2).2 hv1nw
      have hnotN0 : ({v₁, z} : Block) ∉ Absorbed N0 := fun hm => by
        have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
        rcases hv0m with h | h
        · exact (mem_erase.mp (mem_filter.mp hv1R2).1).1 h.symm
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hz).2).2).1).1 h.symm
      let N1 := addEdgeN N0 γ {v₁, z}
      have hN1c := addUntouched_compat hN0_c rfl hv1γ hz (mem_sdiff.mpr ⟨hP, hnotN0⟩)
      have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({v₁, z} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnotN0 x
      refine ⟨N1, {γ}, by simp, hN1c,
        fun i => by dsimp only [N1, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN0_star i); exact hN0_star i,
        fun i hi => by dsimp only [N1, addEdgeN]; rw [if_neg (fun h => hi (by subst h; exact mem_singleton_self _))]; rfl,
        fun v hv => by rw [hv1_eq, mem_singleton] at hv; subst v; rw [hN1d v₁, if_pos (mem_insert_self _ _)]; omega,
        fun v hv => by rw [hN1d v]; have := hN0_deg_w v hv; omega,
        fun e he => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr ⟨v₁, hv1m, mem_insert_self _ _⟩
          · exact Or.inl (hN0_only_v0 e he'),
        fun u huR1 => ?_⟩
      by_cases huz : u = z
      · subst huz; right
        have hv1u : v₁ ≠ u := (mem_erase.mp hz).1.symm
        refine ⟨v₁, hv1m, hv1u, fun e he _ => ?_, ?_⟩
        · rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr (mem_insert_self _ _)
          · exact Or.inl (hN0_only_v0 e he')
        · rw [hN1d u, if_pos (mem_insert_of_mem (mem_singleton_self _))]
          have := hN0_deg_w u (hR1_sub huR1); omega
      · left; intro e he hue
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | h
          · exact absurd huR1 (disjoint_right.mp hR12_disj hv1R2)
          · exact absurd h huz
        · exact hN0_only_v0 e he'
  -- Split by R₁.card ∈ {0, 1, 2, 3}!
  have hr1_cases : R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2 ∨ R₁.card = 3 := by omega
  -- CASE r₁ = 3! R₂.card ≤ 1, so U2u = ∅!
  have hr2_le1 : R₂.card ≤ 1 := hrb.2.1 hr1_3
  have hU2_0 : U2u.card = 0 := by split_ifs at hU2u_card_bound <;> omega
  have hU2_vac : ∀ v ∈ U2u, 1 ≤ deg (Absorbed N0) v := fun v hv => absurd (card_pos.mpr ⟨v, hv⟩) (by omega)
  change R₁.card = 3 at hr1_3
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hR1_eq⟩ := card_eq_three.mp hr1_3
  have hu1R1 : u₁ ∈ R₁ := by rw [hR1_eq]; simp
  have hu2R1 : u₂ ∈ R₁ := by rw [hR1_eq]; simp
  have hu3R1 : u₃ ∈ R₁ := by rw [hR1_eq]; simp
  have hnot_in_N0 : ∀ a b : Point, a ∈ R₁ → b ∈ R₁ → ({a, b} : Block) ∉ Absorbed N0 := fun a b ha hb hm => by
    have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
    rcases hv0m with h | h
    · exact (mem_erase.mp (mem_filter.mp ha).1).1 h.symm
    · exact (mem_erase.mp (mem_filter.mp hb).1).1 h.symm
  -- Helper for Case 3c: a, b share a triple ({a, b} ∉ PSet L), while {a, c} ∈ PSet L and {b, c} ∈ PSet L!
  have hcase3c : ∀ a b c0 : Point, a ≠ b → a ≠ c0 → b ≠ c0 → R₁ = {a, b, c0} →
      ({a, b} : Block) ∉ PSet L → ({a, c0} : Block) ∈ PSet L → ({b, c0} : Block) ∈ PSet L →
      ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ, ({v₀, w γ} : Block) ∈ N γ) ∧
        ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
    intro a b c0 hab hac hbc hR1abc hPab hPac hPbc
    have haR1 : a ∈ R₁ := hR1abc ▸ by simp
    have hbR1 : b ∈ R₁ := hR1abc ▸ by simp
    have hcR1 : c0 ∈ R₁ := hR1abc ▸ by simp
    have hfa4 := hfree0_R1 a haR1; have hfb4 := hfree0_R1 b hbR1; have hfc4 := hfree0_R1 c0 hcR1
    have hex_t : ∃ t ∈ TSet L, ({a, b} : Block) ⊆ t := by
      by_contra hno; push Not at hno; exact hPab (pair_mem_of_not_in_triple hsize hlin hcov hab hno)
    obtain ⟨tab, htabT, hsubab⟩ := hex_t
    have hat : a ∈ tab := hsubab (by simp); have hbt : b ∈ tab := hsubab (by simp)
    obtain ⟨γa, _, hγa⟩ := mem_image.mp (hR1_sub haR1)
    obtain ⟨γb, _, hγb⟩ := mem_image.mp (hR1_sub hbR1)
    have hgab : γa ≠ γb := fun h => hab (hγa.symm.trans (h ▸ hγb))
    let γt := c ⟨tab, htabT⟩
    have ha_in_S : ∀ γ, a ∈ SCol6 c γ ↔ γ = γt := fun γ => ⟨fun h => by
      obtain ⟨A, hcA, haA⟩ := mem_SCol6.mp h
      obtain ⟨t0, ht0⟩ := card_eq_one.mp (mem_filter.mp haR1).2
      have h1 : A.1 = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨A.2, haA⟩)
      have h2 : tab = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htabT, hat⟩)
      exact hcA.symm.trans (congrArg c (Subtype.ext (h1.trans h2.symm))),
      fun h => h ▸ mem_SCol6.mpr ⟨⟨tab, htabT⟩, rfl, hat⟩⟩
    have hb_in_S : ∀ γ, b ∈ SCol6 c γ ↔ γ = γt := fun γ => ⟨fun h => by
      obtain ⟨A, hcA, hbA⟩ := mem_SCol6.mp h
      obtain ⟨t0, ht0⟩ := card_eq_one.mp (mem_filter.mp hbR1).2
      have h1 : A.1 = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨A.2, hbA⟩)
      have h2 : tab = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htabT, hbt⟩)
      exact hcA.symm.trans (congrArg c (Subtype.ext (h1.trans h2.symm))),
      fun h => h ▸ mem_SCol6.mpr ⟨⟨tab, htabT⟩, rfl, hbt⟩⟩
    have hga_nt : γa ≠ γt := fun h => (mem_sdiff.mp (hw_av γa)).2 (hγa.symm ▸ (ha_in_S γa).mpr h)
    have hgb_nt : γb ≠ γt := fun h => (mem_sdiff.mp (hw_av γb)).2 (hγb.symm ▸ (hb_in_S γb).mpr h)
    have hgb_fa : γb ∈ free0 a := mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hγb.symm ▸ hab,
      mem_sdiff.mpr ⟨(mem_filter.mp haR1).1, fun h => hgb_nt ((ha_in_S γb).mp h)⟩⟩⟩
    have hga_fb : γa ∈ free0 b := mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hγa.symm ▸ hab.symm,
      mem_sdiff.mpr ⟨(mem_filter.mp hbR1).1, fun h => hga_nt ((hb_in_S γa).mp h)⟩⟩⟩
    have hga_nfa : γa ∉ free0 a := fun hm => (mem_erase.mp (mem_filter.mp hm).2).1 hγa.symm
    have hgb_nfb : γb ∉ free0 b := fun hm => (mem_erase.mp (mem_filter.mp hm).2).1 hγb.symm
    -- Pick g1 ∈ free0 a ∩ free0 c0 and g2 ∈ free0 b ∩ free0 c0 with g1 ≠ g2!
    -- Specifically: if γb ∈ free0 c0, set g1 = γb; else if γa ∈ free0 c0, set g2 = γa; else both γa, γb ∉ free0 c0!
    have hi_ac : 2 ≤ (free0 a ∩ free0 c0).card := by
      have := card_union_add_card_inter (free0 a) (free0 c0)
      have : (free0 a ∪ free0 c0).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp); omega
    have hi_bc : 2 ≤ (free0 b ∩ free0 c0).card := by
      have := card_union_add_card_inter (free0 b) (free0 c0)
      have : (free0 b ∪ free0 c0).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp); omega
    have hadd2 : ∀ g1 g2 : Fin 6, g1 ≠ g2 → g1 ∈ free0 a ∩ free0 c0 → g2 ∈ free0 b ∩ free0 c0 →
        let N1 := addEdgeN N0 g1 {a, c0}
        let N2 := addEdgeN N1 g2 {b, c0}
        Compatible L c N2 ∧ (∀ i, ({v₀, w i} : Block) ∈ N2 i) ∧
        (∀ i ∉ ({g1, g2} : Finset (Fin 6)), N2 i = {{v₀, w i}}) ∧
        (∀ e ∈ Absorbed N2, a ∈ e → v₀ ∈ e ∨ c0 ∈ e) ∧
        (∀ e ∈ Absorbed N2, b ∈ e → v₀ ∈ e ∨ c0 ∈ e) ∧
        2 ≤ deg (Absorbed N2) a ∧ 2 ≤ deg (Absorbed N2) b ∧ 3 ≤ deg (Absorbed N2) c0 := by
      intro g1 g2 hg12 hg1 hg2
      have hnot1 := hnot_in_N0 a c0 haR1 hcR1
      let N1 := addEdgeN N0 g1 {a, c0}
      have hN1c := addUntouched_compat hN0_c rfl (mem_filter.mp (mem_inter.mp hg1).1).2
        (mem_erase.mpr ⟨hac.symm, (mem_filter.mp (mem_inter.mp hg1).2).2⟩) (mem_sdiff.mpr ⟨hPac, hnot1⟩)
      have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({a, c0} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnot1 x
      have hnot2 : ({b, c0} : Block) ∉ Absorbed N1 := fun hm => by
        rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm0
        · have : b ∈ ({a, c0} : Block) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hab h.symm; exact hbc h
        · exact hnot_in_N0 b c0 hbR1 hcR1 hm0
      have hg2u : N1 g2 = {{v₀, w g2}} := by dsimp only [N1, addEdgeN]; rw [if_neg hg12.symm]; rfl
      let N2 := addEdgeN N1 g2 {b, c0}
      have hN2c := addUntouched_compat hN1c hg2u (mem_filter.mp (mem_inter.mp hg2).1).2
        (mem_erase.mpr ⟨hbc.symm, (mem_filter.mp (mem_inter.mp hg2).2).2⟩) (mem_sdiff.mpr ⟨hPbc, hnot2⟩)
      have hN2d : ∀ x, deg (Absorbed N2) x = deg (Absorbed N1) x + if x ∈ ({b, c0} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN hnot2 x
      refine ⟨hN2c, fun i => by exact addEdgeN_mem_of_mem (addEdgeN_mem_of_mem (hN0_star i)),
        fun i hi => by
          simp only [mem_insert, mem_singleton, not_or] at hi
          dsimp only [N2, N1, addEdgeN]; rw [if_neg hi.2, if_neg hi.1]; rfl,
        fun e he hae => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · simp only [mem_insert, mem_singleton] at hae; rcases hae with h | h; exact absurd h hab; exact absurd h hac
          · rw [absorbed_addEdgeN] at he'; rcases mem_insert.mp he' with rfl | he0
            · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
            · exact Or.inl (hN0_only_v0 e he0),
        fun e he hbe => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
          · rw [absorbed_addEdgeN] at he'; rcases mem_insert.mp he' with rfl | he0
            · simp only [mem_insert, mem_singleton] at hbe; rcases hbe with h | h; exact absurd h hab.symm; exact absurd h hbc
            · exact Or.inl (hN0_only_v0 e he0),
        by rw [hN2d a, hN1d a, if_pos (mem_insert_self _ _)]; have := hN0_deg_w a (hR1_sub haR1); omega,
        by rw [hN2d b, if_pos (mem_insert_self _ _), hN1d b]; have := hN0_deg_w b (hR1_sub hbR1); omega,
        by rw [hN2d c0, if_pos (mem_insert_of_mem (mem_singleton_self _)), hN1d c0, if_pos (mem_insert_of_mem (mem_singleton_self _))]
           have := hN0_deg_w c0 (hR1_sub hcR1); omega⟩
    by_cases hgb_fc : γb ∈ free0 c0
    · have hpos2 : 0 < ((free0 b ∩ free0 c0).erase γb).card := by
        rw [erase_eq_of_notMem (fun hm => hgb_nfb (mem_inter.mp hm).1)]; omega
      obtain ⟨g2, hg2⟩ := card_pos.mp hpos2
      have hg12 : γb ≠ g2 := (mem_erase.mp hg2).1.symm
      obtain ⟨hN2c, hN2s, hN2u, hae2, hbe2, hda2, hdb2, hdc3⟩ :=
        hadd2 γb g2 hg12 (mem_inter.mpr ⟨hgb_fa, hgb_fc⟩) (mem_erase.mp hg2).2
      let N2 := addEdgeN (addEdgeN N0 γb {a, c0}) g2 {b, c0}
      have hfa_ge2 : 2 ≤ (free0 a \ ({γb, g2} : Finset (Fin 6))).card := by
        have := card_sdiff_add_card_inter (free0 a) {γb, g2}
        have : (free0 a ∩ {γb, g2}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hg12])
        omega
      obtain ⟨g3, _, z3, _, hN3c, hN3s, hN3u, hN3d, hda3⟩ :=
        hfinish_1 N2 {γb, g2} a c0 hN2c hN2s hN2u haR1 hac.symm hae2 hda2 hfa_ge2
      let N3 := addEdgeN N2 g3 {a, z3}
      have hfb_ge2 : 2 ≤ (free0 b \ insert g3 {γb, g2}).card := by
        have hsub : free0 b ∩ insert g3 {γb, g2} ⊆ {g3, g2} := fun x hx => by
          have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
          simp only [mem_insert, mem_singleton] at hx2
          rcases hx2 with rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact absurd hx1 hgb_nfb
          · exact mem_insert_of_mem (mem_singleton_self _)
        have := card_sdiff_add_card_inter (free0 b) (insert g3 {γb, g2})
        have : (free0 b ∩ insert g3 {γb, g2}).card ≤ 2 := (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
        omega
      have hbe3 : ∀ e ∈ Absorbed N3, b ∈ e → v₀ ∈ e ∨ c0 ∈ e := fun e he hbe => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
        · exfalso
          have hz3b : z3 = b := by simp only [mem_insert, mem_singleton] at hbe; exact (hbe.resolve_left hab.symm).symm
          have hP := (Compatible.pairs hN3c) g3 (by dsimp only [N3, addEdgeN]; rw [if_pos rfl]; exact mem_insert_self _ _)
          exact hPab (hz3b ▸ hP)
        · exact hbe2 e he' hbe
      obtain ⟨g4, _, z4, _, hN4c, hN4s, _, hN4d, hdb3⟩ :=
        hfinish_1 N3 (insert g3 {γb, g2}) b c0 hN3c hN3s hN3u hbR1 hbc.symm hbe3 (by rw [hN3d b]; change 2 ≤ deg (Absorbed N2) b at hdb2; omega) hfb_ge2
      exact ⟨addEdgeN N3 g4 {b, z4}, hN4c, hN4s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
        (fun u hu => by
          change u ∈ R₁ at hu; rw [hR1abc, mem_insert, mem_insert, mem_singleton] at hu; rcases hu with h | h | h <;> subst u
          · rw [hN4d a]; change 3 ≤ deg (Absorbed N3) a at hda3; omega
          · exact hdb3
          · rw [hN4d c0, hN3d c0]; change 3 ≤ deg (Absorbed N2) c0 at hdc3; omega)
        (fun v hv => by change v ∈ U2u at hv; exact absurd (card_pos.mpr ⟨v, hv⟩) (by omega))⟩
    · by_cases hga_fc : γa ∈ free0 c0
      · have hpos1 : 0 < ((free0 a ∩ free0 c0).erase γa).card := by
          rw [erase_eq_of_notMem (fun hm => hga_nfa (mem_inter.mp hm).1)]; omega
        obtain ⟨g1, hg1⟩ := card_pos.mp hpos1
        have hg12 : g1 ≠ γa := (mem_erase.mp hg1).1
        obtain ⟨hN2c, hN2s, hN2u, hae2, hbe2, hda2, hdb2, hdc3⟩ :=
          hadd2 g1 γa hg12 (mem_erase.mp hg1).2 (mem_inter.mpr ⟨hga_fb, hga_fc⟩)
        let N2 := addEdgeN (addEdgeN N0 g1 {a, c0}) γa {b, c0}
        have hfb_ge2 : 2 ≤ (free0 b \ ({g1, γa} : Finset (Fin 6))).card := by
          have := card_sdiff_add_card_inter (free0 b) {g1, γa}
          have : (free0 b ∩ {g1, γa}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hg12])
          omega
        obtain ⟨g3, _, z3, _, hN3c, hN3s, hN3u, hN3d, hdb3⟩ :=
          hfinish_1 N2 {g1, γa} b c0 hN2c hN2s hN2u hbR1 hbc.symm hbe2 hdb2 hfb_ge2
        let N3 := addEdgeN N2 g3 {b, z3}
        have hfa_ge2 : 2 ≤ (free0 a \ insert g3 {g1, γa}).card := by
          have hsub : free0 a ∩ insert g3 {g1, γa} ⊆ {g3, g1} := fun x hx => by
            have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
            simp only [mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
            · exact absurd hx1 hga_nfa
          have := card_sdiff_add_card_inter (free0 a) (insert g3 {g1, γa})
          have : (free0 a ∩ insert g3 {g1, γa}).card ≤ 2 := (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
          omega
        have hae3 : ∀ e ∈ Absorbed N3, a ∈ e → v₀ ∈ e ∨ c0 ∈ e := fun e he hae => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exfalso
            have hz3a : z3 = a := by simp only [mem_insert, mem_singleton] at hae; exact (hae.resolve_left hab).symm
            have hP := (Compatible.pairs hN3c) g3 (by dsimp only [N3, addEdgeN]; rw [if_pos rfl]; exact mem_insert_self _ _)
            rw [hz3a, pair_comm] at hP; exact hPab hP
          · exact hae2 e he' hae
        obtain ⟨g4, _, z4, _, hN4c, hN4s, _, hN4d, hda3⟩ :=
          hfinish_1 N3 (insert g3 {g1, γa}) a c0 hN3c hN3s hN3u haR1 hac.symm hae3 (by rw [hN3d a]; change 2 ≤ deg (Absorbed N2) a at hda2; omega) hfa_ge2
        exact ⟨addEdgeN N3 g4 {a, z4}, hN4c, hN4s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
          (fun u hu => by
            change u ∈ R₁ at hu; rw [hR1abc, mem_insert, mem_insert, mem_singleton] at hu; rcases hu with h | h | h <;> subst u
            · exact hda3
            · rw [hN4d b]; change 3 ≤ deg (Absorbed N3) b at hdb3; omega
            · rw [hN4d c0, hN3d c0]; change 3 ≤ deg (Absorbed N2) c0 at hdc3; omega)
          (fun v hv => by change v ∈ U2u at hv; exact absurd (card_pos.mpr ⟨v, hv⟩) (by omega))⟩
      · -- Neither γa nor γb is in free0 c0! Pick g1 ∈ free0 a ∩ free0 c0, g2 ∈ (free0 b ∩ free0 c0).erase g1; then γb finishes a and γa finishes b!
        obtain ⟨g1, hg1⟩ := card_pos.mp (by omega : 0 < (free0 a ∩ free0 c0).card)
        have hpos2 : 0 < ((free0 b ∩ free0 c0).erase g1).card := by
          by_cases hm : g1 ∈ free0 b ∩ free0 c0; · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨g2, hg2⟩ := card_pos.mp hpos2
        have hg12 : g1 ≠ g2 := (mem_erase.mp hg2).1.symm
        obtain ⟨hN2c, hN2s, hN2u, hae2, hbe2, hda2, hdb2, hdc3⟩ := hadd2 g1 g2 hg12 hg1 (mem_erase.mp hg2).2
        let N2 := addEdgeN (addEdgeN N0 g1 {a, c0}) g2 {b, c0}
        have hgb_nu : γb ∉ ({g1, g2} : Finset (Fin 6)) := fun hm => by
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hgb_fc (mem_inter.mp hg1).2
          · exact hgb_fc (mem_inter.mp (mem_erase.mp hg2).2).2
        have hga_nu : γa ∉ ({g1, g2} : Finset (Fin 6)) := fun hm => by
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hga_fc (mem_inter.mp hg1).2
          · exact hga_fc (mem_inter.mp (mem_erase.mp hg2).2).2
        have hb_out : b ∉ ((V11 v₀ \ SCol6 c γb).erase (w γb)).erase a := fun hm =>
          (mem_erase.mp (mem_erase.mp hm).2).1 hγb.symm
        obtain ⟨z3, hz3, he3⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
          (mem_filter.mp haR1).1 (mem_filter.mp haR1).2 hac.symm hae2 (mem_filter.mp hgb_fa).2
          (Or.inr ⟨tab, htabT, hat, b, mem_erase.mpr ⟨hab.symm, hbt⟩, hb_out⟩)
        let N3 := addEdgeN N2 γb {a, z3}
        have hN3c := addUntouched_compat hN2c (hN2u γb hgb_nu) (mem_filter.mp hgb_fa).2 hz3 he3
        have hN3s : ∀ i, ({v₀, w i} : Block) ∈ N3 i := fun i => by
          dsimp only [N3, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN2s i); exact hN2s i
        have hN3u : N3 γa = {{v₀, w γa}} := by dsimp only [N3, addEdgeN]; rw [if_neg hgab]; exact hN2u γa hga_nu
        have hN3d : ∀ x, deg (Absorbed N3) x = deg (Absorbed N2) x + if x ∈ ({a, z3} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he3).2 x
        have hbe3 : ∀ e ∈ Absorbed N3, b ∈ e → v₀ ∈ e ∨ c0 ∈ e := fun e he hbe => by
          rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he'
          · exfalso
            have hz3b : z3 = b := by simp only [mem_insert, mem_singleton] at hbe; exact (hbe.resolve_left hab.symm).symm
            exact hPab (hz3b ▸ (mem_sdiff.mp he3).1)
          · exact hbe2 e he' hbe
        have ha_out : a ∉ ((V11 v₀ \ SCol6 c γa).erase (w γa)).erase b := fun hm =>
          (mem_erase.mp (mem_erase.mp hm).2).1 hγa.symm
        obtain ⟨z4, hz4, he4⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
          (mem_filter.mp hbR1).1 (mem_filter.mp hbR1).2 hbc.symm hbe3 (mem_filter.mp hga_fb).2
          (Or.inr ⟨tab, htabT, hbt, a, mem_erase.mpr ⟨hab, hat⟩, ha_out⟩)
        let N4 := addEdgeN N3 γa {b, z4}
        have hN4c := addUntouched_compat hN3c hN3u (mem_filter.mp hga_fb).2 hz4 he4
        have hN4s : ∀ i, ({v₀, w i} : Block) ∈ N4 i := fun i => by
          dsimp only [N4, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN3s i); exact hN3s i
        have hN4d : ∀ x, deg (Absorbed N4) x = deg (Absorbed N3) x + if x ∈ ({b, z4} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he4).2 x
        exact ⟨N4, hN4c, hN4s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
          (fun u hu => by
            change u ∈ R₁ at hu; rw [hR1abc, mem_insert, mem_insert, mem_singleton] at hu; rcases hu with h | h | h <;> subst u
            · rw [hN4d a, hN3d a, if_pos (mem_insert_self _ _)]; change 2 ≤ deg (Absorbed N2) a at hda2; omega
            · rw [hN4d b, if_pos (mem_insert_self _ _), hN3d b]; change 2 ≤ deg (Absorbed N2) b at hdb2; omega
            · rw [hN4d c0, hN3d c0]; change 3 ≤ deg (Absorbed N2) c0 at hdc3; omega)
          (fun v hv => by change v ∈ U2u at hv; exact absurd (card_pos.mpr ⟨v, hv⟩) (by omega))⟩
  -- Now dispatch on ({u₁,u₂}, {u₁,u₃}, {u₂,u₃} ∈ PSet L)!
  by_cases h12 : ({u₁, u₂} : Block) ∈ PSet L
  · by_cases h13 : ({u₁, u₃} : Block) ∈ PSet L
    · by_cases h23 : ({u₂, u₃} : Block) ∈ PSet L
      · -- Case 3b: ALL 3 pairs in PSet L! Use hall_three_4sets!
        obtain ⟨g12, g13, g23, h1, h2, h3, hm12, hm13, hm23⟩ :=
          hall_three_4sets (free0 u₁) (free0 u₂) (free0 u₃) (hfree0_R1 u₁ hu1R1) (hfree0_R1 u₂ hu2R1) (hfree0_R1 u₃ hu3R1)
        have hnot1 := hnot_in_N0 u₁ u₂ hu1R1 hu2R1
        let N1 := addEdgeN N0 g12 {u₁, u₂}
        have hN1c := addUntouched_compat hN0_c rfl (mem_filter.mp (mem_inter.mp hm12).1).2
          (mem_erase.mpr ⟨hu12.symm, (mem_filter.mp (mem_inter.mp hm12).2).2⟩) (mem_sdiff.mpr ⟨h12, hnot1⟩)
        have hN1d : ∀ x, deg (Absorbed N1) x = deg (Absorbed N0) x + if x ∈ ({u₁, u₂} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN hnot1 x
        have hnot2 : ({u₁, u₃} : Block) ∉ Absorbed N1 := fun hm => by
          rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm0
          · have : u₃ ∈ ({u₁, u₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu13 h.symm; exact hu23 h.symm
          · exact hnot_in_N0 u₁ u₃ hu1R1 hu3R1 hm0
        let N2 := addEdgeN N1 g13 {u₁, u₃}
        have hN2c := addUntouched_compat hN1c (by dsimp only [N1, addEdgeN]; rw [if_neg h1.symm]; rfl)
          (mem_filter.mp (mem_inter.mp hm13).1).2
          (mem_erase.mpr ⟨hu13.symm, (mem_filter.mp (mem_inter.mp hm13).2).2⟩) (mem_sdiff.mpr ⟨h13, hnot2⟩)
        have hN2d : ∀ x, deg (Absorbed N2) x = deg (Absorbed N1) x + if x ∈ ({u₁, u₃} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN hnot2 x
        have hnot3 : ({u₂, u₃} : Block) ∉ Absorbed N2 := fun hm => by
          rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm1
          · have : u₂ ∈ ({u₁, u₃} : Block) := heq ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu12 h.symm; exact hu23 h
          · rw [absorbed_addEdgeN] at hm1; rcases mem_insert.mp hm1 with heq | hm0
            · have : u₃ ∈ ({u₁, u₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu13 h.symm; exact hu23 h.symm
            · exact hnot_in_N0 u₂ u₃ hu2R1 hu3R1 hm0
        let N3 := addEdgeN N2 g23 {u₂, u₃}
        have hN3c := addUntouched_compat hN2c (by dsimp only [N2, N1, addEdgeN]; rw [if_neg h3.symm, if_neg h2.symm]; rfl)
          (mem_filter.mp (mem_inter.mp hm23).1).2
          (mem_erase.mpr ⟨hu23.symm, (mem_filter.mp (mem_inter.mp hm23).2).2⟩) (mem_sdiff.mpr ⟨h23, hnot3⟩)
        have hN3s : ∀ i, ({v₀, w i} : Block) ∈ N3 i := fun i => by
          exact addEdgeN_mem_of_mem (addEdgeN_mem_of_mem (addEdgeN_mem_of_mem (hN0_star i)))
        have hN3d : ∀ x, deg (Absorbed N3) x = deg (Absorbed N2) x + if x ∈ ({u₂, u₃} : Block) then 1 else 0 :=
          fun x => deg_absorbed_addEdgeN hnot3 x
        exact ⟨N3, hN3c, hN3s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN3c hN3s hR1_sub
          (fun u hu => by
            change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_insert, mem_singleton] at hu; rcases hu with h | h | h <;> subst u
            · rw [hN3d u₁, hN2d u₁, if_pos (mem_insert_self _ _), hN1d u₁, if_pos (mem_insert_self _ _)]
              have := hN0_deg_w u₁ (hR1_sub hu1R1); omega
            · rw [hN3d u₂, if_pos (mem_insert_self _ _), hN2d u₂, hN1d u₂, if_pos (mem_insert_of_mem (mem_singleton_self _))]
              have := hN0_deg_w u₂ (hR1_sub hu2R1); omega
            · rw [hN3d u₃, if_pos (mem_insert_of_mem (mem_singleton_self _)), hN2d u₃, if_pos (mem_insert_of_mem (mem_singleton_self _)), hN1d u₃]
              have := hN0_deg_w u₃ (hR1_sub hu3R1); omega)
          (fun v hv => by change v ∈ U2u at hv; exact absurd (card_pos.mpr ⟨v, hv⟩) (by omega))⟩
      · exact hcase3c u₂ u₃ u₁ hu23 hu12.symm hu13.symm (by rw [hR1_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h|h|h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h), fun h => by rcases h with h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩) h23 (by rw [pair_comm]; exact h12) (by rw [pair_comm]; exact h13)
    · by_cases h23 : ({u₂, u₃} : Block) ∈ PSet L
      · exact hcase3c u₁ u₃ u₂ hu13 hu12 hu23.symm (by rw [hR1_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) h13 h12 (by rw [pair_comm]; exact h23)
      · -- Both {u₁, u₃} and {u₂, u₃} ∉ PSet L => u₃'s unique triple contains BOTH u₁ and u₂ => contradicts {u₁, u₂} ∈ PSet L!
        exfalso
        obtain ⟨t0, ht0⟩ := card_eq_one.mp (mem_filter.mp hu3R1).2
        have hex13 : ∃ t ∈ TSet L, ({u₁, u₃} : Block) ⊆ t := by by_contra hno; push Not at hno; exact h13 (pair_mem_of_not_in_triple hsize hlin hcov hu13 hno)
        have hex23 : ∃ t ∈ TSet L, ({u₂, u₃} : Block) ⊆ t := by by_contra hno; push Not at hno; exact h23 (pair_mem_of_not_in_triple hsize hlin hcov hu23 hno)
        obtain ⟨ta, htaT, hsuba⟩ := hex13; obtain ⟨tb, htbT, hsubb⟩ := hex23
        have hta0 : ta = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htaT, hsuba (by simp)⟩)
        have htb0 : tb = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htbT, hsubb (by simp)⟩)
        have hsub12 : ({u₁, u₂} : Block) ⊆ t0 := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact hta0 ▸ hsuba (by simp)
          · exact htb0 ▸ hsubb (by simp)
        have hle := hlin {u₁, u₂} (mem_filter.mp h12).1 t0 (mem_filter.mp (hta0 ▸ htaT)).1 (fun heq => by
          have h2c : ({u₁, u₂} : Block).card = 2 := card_pair hu12
          have h3c := triple_card_eq3 hmax (hta0 ▸ htaT); rw [heq] at h2c; omega)
        have : ({u₁, u₂} : Block) ∩ t0 = {u₁, u₂} := inter_eq_left.mpr hsub12
        rw [this, card_pair hu12] at hle; omega
  · by_cases h13 : ({u₁, u₃} : Block) ∈ PSet L
    · by_cases h23 : ({u₂, u₃} : Block) ∈ PSet L
      · exact hcase3c u₁ u₂ u₃ hu12 hu13 hu23 hR1_eq h12 h13 h23
      · exfalso
        obtain ⟨t0, ht0⟩ := card_eq_one.mp (mem_filter.mp hu2R1).2
        have hex12 : ∃ t ∈ TSet L, ({u₁, u₂} : Block) ⊆ t := by by_contra hno; push Not at hno; exact h12 (pair_mem_of_not_in_triple hsize hlin hcov hu12 hno)
        have hex23 : ∃ t ∈ TSet L, ({u₂, u₃} : Block) ⊆ t := by by_contra hno; push Not at hno; exact h23 (pair_mem_of_not_in_triple hsize hlin hcov hu23 hno)
        obtain ⟨ta, htaT, hsuba⟩ := hex12; obtain ⟨tb, htbT, hsubb⟩ := hex23
        have hta0 : ta = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htaT, hsuba (by simp)⟩)
        have htb0 : tb = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htbT, hsubb (by simp)⟩)
        have hsub13 : ({u₁, u₃} : Block) ⊆ t0 := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact hta0 ▸ hsuba (by simp)
          · exact htb0 ▸ hsubb (by simp)
        have hle := hlin {u₁, u₃} (mem_filter.mp h13).1 t0 (mem_filter.mp (hta0 ▸ htaT)).1 (fun heq => by
          have h2c : ({u₁, u₃} : Block).card = 2 := card_pair hu13
          have h3c := triple_card_eq3 hmax (hta0 ▸ htaT); rw [heq] at h2c; omega)
        have : ({u₁, u₃} : Block) ∩ t0 = {u₁, u₃} := inter_eq_left.mpr hsub13
        rw [this, card_pair hu13] at hle; omega
    · -- Case 3a: BOTH {u₁, u₂} and {u₁, u₃} ∉ PSet L => t123 = {u₁, u₂, u₃} is the UNIQUE triple of u₁, u₂, u₃!
      obtain ⟨t0, ht0⟩ := card_eq_one.mp (mem_filter.mp hu1R1).2
      have hex12 : ∃ t ∈ TSet L, ({u₁, u₂} : Block) ⊆ t := by by_contra hno; push Not at hno; exact h12 (pair_mem_of_not_in_triple hsize hlin hcov hu12 hno)
      have hex13 : ∃ t ∈ TSet L, ({u₁, u₃} : Block) ⊆ t := by by_contra hno; push Not at hno; exact h13 (pair_mem_of_not_in_triple hsize hlin hcov hu13 hno)
      obtain ⟨ta, htaT, hsuba⟩ := hex12; obtain ⟨tb, htbT, hsubb⟩ := hex13
      have hta0 : ta = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htaT, hsuba (by simp)⟩)
      have htb0 : tb = t0 := mem_singleton.mp (ht0 ▸ mem_filter.mpr ⟨htbT, hsubb (by simp)⟩)
      have ht0T : t0 ∈ TSet L := hta0 ▸ htaT
      have ht0_eq : t0 = {u₁, u₂, u₃} := (eq_of_subset_of_card_le
        (fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
          · exact hta0 ▸ hsuba (by simp)
          · exact hta0 ▸ hsuba (by simp)
          · exact htb0 ▸ hsubb (by simp))
        (by rw [triple_card_eq3 hmax ht0T, card_insert_of_notMem (by simp [hu12, hu13]), card_pair hu23])).symm
      -- Every z ∈ V11 \ {u₁, u₂, u₃} has {u_i, z} ∈ PSet L for i = 1, 2, 3!
      have hP_out : ∀ u ∈ ({u₁, u₂, u₃} : Block), ∀ z ∈ V11 v₀, z ∉ ({u₁, u₂, u₃} : Block) → ({u, z} : Block) ∈ PSet L := by
        intro u hu z _ hzn
        have huR1 : u ∈ R₁ := by rw [hR1_eq]; exact hu
        have huz : u ≠ z := fun h => hzn (h ▸ hu)
        refine pair_mem_of_not_in_triple hsize hlin hcov huz fun t ht hsub => ?_
        obtain ⟨t', ht'⟩ := card_eq_one.mp (mem_filter.mp huR1).2
        have h1 : t = t' := mem_singleton.mp (ht' ▸ mem_filter.mpr ⟨ht, hsub (by simp)⟩)
        have h2 : t0 = t' := mem_singleton.mp (ht' ▸ mem_filter.mpr ⟨ht0T, ht0_eq.symm ▸ hu⟩)
        have hzt0 : z ∈ t0 := (h1.trans h2.symm) ▸ hsub (by simp)
        exact hzn (ht0_eq ▸ hzt0)
      -- Pick γ₁, γ₂, γ₃ with w γ_i = u_i!
      obtain ⟨γ₁, _, hγ1⟩ := mem_image.mp (hR1_sub hu1R1)
      obtain ⟨γ₂, _, hγ2⟩ := mem_image.mp (hR1_sub hu2R1)
      obtain ⟨γ₃, _, hγ3⟩ := mem_image.mp (hR1_sub hu3R1)
      have h12g : γ₁ ≠ γ₂ := fun h => hu12 (hγ1.symm.trans (h ▸ hγ2))
      have h13g : γ₁ ≠ γ₃ := fun h => hu13 (hγ1.symm.trans (h ▸ hγ3))
      have h23g : γ₂ ≠ γ₃ := fun h => hu23 (hγ2.symm.trans (h ▸ hγ3))
      let γt := c ⟨t0, ht0T⟩
      have hS_eq : ∀ u ∈ ({u₁, u₂, u₃} : Block), ∀ γ : Fin 6, u ∈ SCol6 c γ ↔ γ = γt := by
        intro u hu γ; have huR1 : u ∈ R₁ := by rw [hR1_eq]; exact hu
        constructor
        · intro h; obtain ⟨A, hcA, huA⟩ := mem_SCol6.mp h
          obtain ⟨t', ht'⟩ := card_eq_one.mp (mem_filter.mp huR1).2
          have h1 : A.1 = t' := mem_singleton.mp (ht' ▸ mem_filter.mpr ⟨A.2, huA⟩)
          have h2 : t0 = t' := mem_singleton.mp (ht' ▸ mem_filter.mpr ⟨ht0T, ht0_eq.symm ▸ hu⟩)
          exact hcA.symm.trans (congrArg c (Subtype.ext (h1.trans h2.symm)))
        · rintro rfl; exact mem_SCol6.mpr ⟨⟨t0, ht0T⟩, rfl, ht0_eq.symm ▸ hu⟩
      have hg1t : γ₁ ≠ γt := fun h => (mem_sdiff.mp (hw_av γ₁)).2 (hγ1.symm ▸ (hS_eq u₁ (by simp) γ₁).mpr h)
      have hg2t : γ₂ ≠ γt := fun h => (mem_sdiff.mp (hw_av γ₂)).2 (hγ2.symm ▸ (hS_eq u₂ (by simp) γ₂).mpr h)
      have hg3t : γ₃ ≠ γt := fun h => (mem_sdiff.mp (hw_av γ₃)).2 (hγ3.symm ▸ (hS_eq u₃ (by simp) γ₃).mpr h)
      have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have hSc_le6 : ∀ γ : Fin 6, (SCol6 c γ).card ≤ 6 := fun γ => by rw [SCol6_card hmax hc γ]; have := hpair γ; omega
      -- Helper: for i ∈ {1, 2}, A_i = (V11 \ SCol6 c γ_i) \ {u₁, u₂, u₃} has card ≥ 2!
      have hA_ge2 : ∀ γ : Fin 6, γ ≠ γt → 2 ≤ ((V11 v₀ \ SCol6 c γ) \ ({u₁, u₂, u₃} : Block)).card := fun γ hnt => by
        have hsub : ({u₁, u₂, u₃} : Block) ⊆ V11 v₀ \ SCol6 c γ := fun u hu =>
          mem_sdiff.mpr ⟨(mem_filter.mp (show u ∈ R₁ from hR1_eq.symm ▸ hu)).1, fun hs => hnt ((hS_eq u hu γ).mp hs)⟩
        rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11,
            card_insert_of_notMem (by simp [hu12, hu13]), card_pair hu23]
        have := hSc_le6 γ; omega
      -- In γ₁: pick z₁ ≠ z₂ in A₁, add {u₂, z₁} and {u₃, z₂} to N0 γ₁!
      obtain ⟨z₁, hz1, z₂, hz2, hz12⟩ := one_lt_card.mp (by have := hA_ge2 γ₁ hg1t; omega : 1 < ((V11 v₀ \ SCol6 c γ₁) \ ({u₁, u₂, u₃} : Block)).card)
      have hz1S := mem_sdiff.mp (mem_sdiff.mp hz1).1; have hz1n := (mem_sdiff.mp hz1).2
      have hz2S := mem_sdiff.mp (mem_sdiff.mp hz2).1; have hz2n := (mem_sdiff.mp hz2).2
      have hu2_av1 : u₂ ∈ (V11 v₀ \ SCol6 c γ₁).erase (w γ₁) := mem_erase.mpr ⟨hγ1.symm ▸ hu12.symm,
        mem_sdiff.mpr ⟨(mem_filter.mp hu2R1).1, fun h => hg1t ((hS_eq u₂ (by simp) γ₁).mp h)⟩⟩
      have hu3_av1 : u₃ ∈ (V11 v₀ \ SCol6 c γ₁).erase (w γ₁) := mem_erase.mpr ⟨hγ1.symm ▸ hu13.symm,
        mem_sdiff.mpr ⟨(mem_filter.mp hu3R1).1, fun h => hg1t ((hS_eq u₃ (by simp) γ₁).mp h)⟩⟩
      have hnot_e1 : ({u₂, z₁} : Block) ∉ Absorbed N0 := fun hm => by
        have hv0m := hN0_only_v0 _ hm; simp only [mem_insert, mem_singleton] at hv0m
        rcases hv0m with h | h; exact (mem_erase.mp (mem_filter.mp hu2R1).1).1 h.symm; exact (mem_erase.mp hz1S.1).1 h.symm
      let N1a := addEdgeN N0 γ₁ {u₂, z₁}
      have hN1ac := addUntouched_compat hN0_c rfl hu2_av1
        (mem_erase.mpr ⟨fun h => hz1n (h ▸ by simp), mem_erase.mpr ⟨fun h => hz1n (by rw [h, hγ1]; simp), mem_sdiff.mpr hz1S⟩⟩)
        (mem_sdiff.mpr ⟨hP_out u₂ (by simp) z₁ hz1S.1 hz1n, hnot_e1⟩)
      have hnot_e2 : ({u₃, z₂} : Block) ∉ Absorbed N1a := fun hm => by
        rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm0
        · have : u₃ ∈ ({u₂, z₁} : Block) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu23 h.symm; exact hz1n (h ▸ by simp)
        · have hv0m := hN0_only_v0 _ hm0; simp only [mem_insert, mem_singleton] at hv0m
          rcases hv0m with h | h; exact (mem_erase.mp (mem_filter.mp hu3R1).1).1 h.symm; exact (mem_erase.mp hz2S.1).1 h.symm
      let N1 := addEdgeN N1a γ₁ {u₃, z₂}
      have hN1c : Compatible L c N1 := addEdgeN_compat hN1ac (hP_out u₃ (by simp) z₂ hz2S.1 hz2n) hnot_e2
        (disjoint_left.mpr fun x hx hxs => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact (mem_sdiff.mp (mem_erase.mp hu3_av1).2).2 hxs
          · exact hz2S.2 hxs)
        (fun f hf => by
          dsimp only [N1a, addEdgeN] at hf; rw [if_pos rfl] at hf
          rcases mem_insert.mp hf with rfl | hf0
          · exact disjoint_left.mpr fun x h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact hu23 h.symm
              · exact hz1n (h ▸ by simp)
              · exact hz2n (h ▸ by simp)
              · exact hz12 h.symm
          · dsimp only [N0] at hf0; rw [starSeed, mem_singleton] at hf0; subst hf0
            exact disjoint_left.mpr fun x h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact (mem_erase.mp (mem_filter.mp hu3R1).1).1 h
              · exact (mem_erase.mp hu3_av1).1 h
              · exact (mem_erase.mp hz2S.1).1 h
              · exact hz2n (h ▸ hγ1.symm ▸ by simp))
      -- In γ₂: pick z₄ ≠ z₂ in A₂, and z₃ ≠ z₄ in A₂; add {u₁, z₃} and {u₃, z₄} to N1 γ₂!
      have hA2_ge2 := hA_ge2 γ₂ hg2t
      have hpos_z4 : 0 < (((V11 v₀ \ SCol6 c γ₂) \ ({u₁, u₂, u₃} : Block)).erase z₂).card := by
        by_cases hm : z₂ ∈ (V11 v₀ \ SCol6 c γ₂) \ ({u₁, u₂, u₃} : Block)
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨z₄, hz4'⟩ := card_pos.mp hpos_z4
      have hz42 : z₄ ≠ z₂ := (mem_erase.mp hz4').1; have hz4 := (mem_erase.mp hz4').2
      have hpos_z3 : 0 < (((V11 v₀ \ SCol6 c γ₂) \ ({u₁, u₂, u₃} : Block)).erase z₄).card := by
        rw [card_erase_of_mem hz4]; omega
      obtain ⟨z₃, hz3'⟩ := card_pos.mp hpos_z3
      have hz34 : z₃ ≠ z₄ := (mem_erase.mp hz3').1; have hz3 := (mem_erase.mp hz3').2
      have hz3S := mem_sdiff.mp (mem_sdiff.mp hz3).1; have hz3n := (mem_sdiff.mp hz3).2
      have hz4S := mem_sdiff.mp (mem_sdiff.mp hz4).1; have hz4n := (mem_sdiff.mp hz4).2
      have hu1_av2 : u₁ ∈ (V11 v₀ \ SCol6 c γ₂).erase (w γ₂) := mem_erase.mpr ⟨hγ2.symm ▸ hu12,
        mem_sdiff.mpr ⟨(mem_filter.mp hu1R1).1, fun h => hg2t ((hS_eq u₁ (by simp) γ₂).mp h)⟩⟩
      have hu3_av2 : u₃ ∈ (V11 v₀ \ SCol6 c γ₂).erase (w γ₂) := mem_erase.mpr ⟨hγ2.symm ▸ hu23.symm,
        mem_sdiff.mpr ⟨(mem_filter.mp hu3R1).1, fun h => hg2t ((hS_eq u₃ (by simp) γ₂).mp h)⟩⟩
      have hnot_e3 : ({u₁, z₃} : Block) ∉ Absorbed N1 := fun hm => by
        rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm1
        · have : u₁ ∈ ({u₃, z₂} : Block) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu13 h; exact hz2n (h ▸ by simp)
        · rw [absorbed_addEdgeN] at hm1; rcases mem_insert.mp hm1 with heq | hm0
          · have : u₁ ∈ ({u₂, z₁} : Block) := heq ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu12 h; exact hz1n (h ▸ by simp)
          · have hv0m := hN0_only_v0 _ hm0; simp only [mem_insert, mem_singleton] at hv0m
            rcases hv0m with h | h; exact (mem_erase.mp (mem_filter.mp hu1R1).1).1 h.symm; exact (mem_erase.mp hz3S.1).1 h.symm
      let N2a := addEdgeN N1 γ₂ {u₁, z₃}
      have hN2ac := addUntouched_compat hN1c (by dsimp only [N1, N1a, addEdgeN]; rw [if_neg h12g.symm, if_neg h12g.symm]; rfl) hu1_av2
        (mem_erase.mpr ⟨fun h => hz3n (h ▸ by simp), mem_erase.mpr ⟨fun h => hz3n (by rw [h, hγ2]; simp), mem_sdiff.mpr hz3S⟩⟩)
        (mem_sdiff.mpr ⟨hP_out u₁ (by simp) z₃ hz3S.1 hz3n, hnot_e3⟩)
      have hnot_e4 : ({u₃, z₄} : Block) ∉ Absorbed N2a := fun hm => by
        rw [absorbed_addEdgeN] at hm; rcases mem_insert.mp hm with heq | hm1
        · have : u₃ ∈ ({u₁, z₃} : Block) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu13 h.symm; exact hz3n (h ▸ by simp)
        · rw [absorbed_addEdgeN] at hm1; rcases mem_insert.mp hm1 with heq | hm2
          · have : z₄ ∈ ({u₃, z₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hz4n (h ▸ by simp); exact hz42 h
          · rw [absorbed_addEdgeN] at hm2; rcases mem_insert.mp hm2 with heq | hm0
            · have : u₃ ∈ ({u₂, z₁} : Block) := heq ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu23 h.symm; exact hz1n (h ▸ by simp)
            · have hv0m := hN0_only_v0 _ hm0; simp only [mem_insert, mem_singleton] at hv0m
              rcases hv0m with h | h; exact (mem_erase.mp (mem_filter.mp hu3R1).1).1 h.symm; exact (mem_erase.mp hz4S.1).1 h.symm
      let N2 := addEdgeN N2a γ₂ {u₃, z₄}
      have hN2c : Compatible L c N2 := addEdgeN_compat hN2ac (hP_out u₃ (by simp) z₄ hz4S.1 hz4n) hnot_e4
        (disjoint_left.mpr fun x hx hxs => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact (mem_sdiff.mp (mem_erase.mp hu3_av2).2).2 hxs
          · exact hz4S.2 hxs)
        (fun f hf => by
          dsimp only [N2a, addEdgeN] at hf; rw [if_pos rfl] at hf
          rcases mem_insert.mp hf with rfl | hf1
          · exact disjoint_left.mpr fun x h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact hu13 h.symm
              · exact hz3n (h ▸ by simp)
              · exact hz4n (h ▸ by simp)
              · exact hz34 h.symm
          · dsimp only [N1, N1a, N0, addEdgeN] at hf1; rw [if_neg h12g.symm, if_neg h12g.symm, starSeed, mem_singleton] at hf1
            subst hf1
            exact disjoint_left.mpr fun x h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact (mem_erase.mp (mem_filter.mp hu3R1).1).1 h
              · exact (mem_erase.mp hu3_av2).1 h
              · exact (mem_erase.mp hz4S.1).1 h
              · exact hz4n (h ▸ hγ2.symm ▸ by simp))
      have hN2s : ∀ i, ({v₀, w i} : Block) ∈ N2 i := fun i => by
        exact addEdgeN_mem_of_mem (addEdgeN_mem_of_mem (addEdgeN_mem_of_mem (addEdgeN_mem_of_mem (hN0_star i))))
      have hN2u : ∀ i ∉ ({γ₁, γ₂} : Finset (Fin 6)), N2 i = {{v₀, w i}} := fun i hi => by
        simp only [mem_insert, mem_singleton, not_or] at hi
        dsimp only [N2, N2a, N1, N1a, addEdgeN]; rw [if_neg hi.2, if_neg hi.2, if_neg hi.1, if_neg hi.1]; rfl
      have hN2d : ∀ x, deg (Absorbed N2) x = deg (Absorbed N0) x +
          (if x ∈ ({u₂, z₁} : Block) then 1 else 0) + (if x ∈ ({u₃, z₂} : Block) then 1 else 0) +
          (if x ∈ ({u₁, z₃} : Block) then 1 else 0) + (if x ∈ ({u₃, z₄} : Block) then 1 else 0) := fun x => by
        rw [deg_absorbed_addEdgeN hnot_e4, deg_absorbed_addEdgeN hnot_e3, deg_absorbed_addEdgeN hnot_e2, deg_absorbed_addEdgeN hnot_e1]
      -- Finish u₁ in γ₃ using untouched_R1_step1_excl (since u₃ = w γ₃ ∈ t0.erase u₁ is excluded)!
      have hu1_e2 : ∀ e ∈ Absorbed N2, u₁ ∈ e → v₀ ∈ e ∨ z₃ ∈ e := fun e he hu1e => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he1
        · simp only [mem_insert, mem_singleton] at hu1e; rcases hu1e with h | h; exact absurd h hu13; exact absurd h (fun h => hz4n (h ▸ by simp))
        · rw [absorbed_addEdgeN] at he1; rcases mem_insert.mp he1 with rfl | he2
          · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
          · rw [absorbed_addEdgeN] at he2; rcases mem_insert.mp he2 with rfl | he3
            · simp only [mem_insert, mem_singleton] at hu1e; rcases hu1e with h | h; exact absurd h hu13; exact absurd h (fun h => hz2n (h ▸ by simp))
            · rw [absorbed_addEdgeN] at he3; rcases mem_insert.mp he3 with rfl | he0
              · simp only [mem_insert, mem_singleton] at hu1e; rcases hu1e with h | h; exact absurd h hu12; exact absurd h (fun h => hz1n (h ▸ by simp))
              · exact Or.inl (hN0_only_v0 e he0)
      have hu1_av3 : u₁ ∈ (V11 v₀ \ SCol6 c γ₃).erase (w γ₃) := mem_erase.mpr ⟨hγ3.symm ▸ hu13,
        mem_sdiff.mpr ⟨(mem_filter.mp hu1R1).1, fun h => hg3t ((hS_eq u₁ (by simp) γ₃).mp h)⟩⟩
      have hu3_out3 : u₃ ∉ ((V11 v₀ \ SCol6 c γ₃).erase (w γ₃)).erase u₁ := fun hm =>
        (mem_erase.mp (mem_erase.mp hm).2).1 hγ3.symm
      obtain ⟨z₅, hz5, he5⟩ := untouched_R1_step1_excl hsize hlin hcov hmax hv₀ hc hpair hw_av
        (mem_filter.mp hu1R1).1 (mem_filter.mp hu1R1).2 (fun h => hz3n (h ▸ by simp)) hu1_e2 hu1_av3
        (Or.inr ⟨t0, ht0T, (by rw [ht0_eq]; simp), u₃, mem_erase.mpr ⟨hu13.symm, (by rw [ht0_eq]; simp)⟩, hu3_out3⟩)
      let N3 := addEdgeN N2 γ₃ {u₁, z₅}
      have hN3c := addUntouched_compat hN2c (hN2u γ₃ (by simp [h13g.symm, h23g.symm])) hu1_av3 hz5 he5
      have hN3s : ∀ i, ({v₀, w i} : Block) ∈ N3 i := fun i => by
        dsimp only [N3, addEdgeN]; split_ifs; exact mem_insert_of_mem (hN2s i); exact hN2s i
      have hN3u : ∀ i ∉ ({γ₁, γ₂, γ₃} : Finset (Fin 6)), N3 i = {{v₀, w i}} := fun i hi => by
        simp only [mem_insert, mem_singleton, not_or] at hi
        dsimp only [N3, addEdgeN]; rw [if_neg hi.2.2]; exact hN2u i (by simp [hi.1, hi.2.1])
      have hN3d : ∀ x, deg (Absorbed N3) x = deg (Absorbed N2) x + if x ∈ ({u₁, z₅} : Block) then 1 else 0 :=
        fun x => deg_absorbed_addEdgeN (mem_sdiff.mp he5).2 x
      -- Finish u₂ in free0 u₂ \ {γ₁, γ₂, γ₃} (card = 2, since γ₂ ∉ free0 u₂ and γ₁, γ₃ ∈ free0 u₂)!
      have hu2_e3 : ∀ e ∈ Absorbed N3, u₂ ∈ e → v₀ ∈ e ∨ z₁ ∈ e := fun e he hu2e => by
        rw [absorbed_addEdgeN] at he; rcases mem_insert.mp he with rfl | he1
        · exfalso
          have hz5_u2 : z₅ = u₂ := by simp only [mem_insert, mem_singleton] at hu2e; exact (hu2e.resolve_left hu12.symm).symm
          exact h12 (hz5_u2 ▸ (mem_sdiff.mp he5).1)
        · rw [absorbed_addEdgeN] at he1; rcases mem_insert.mp he1 with rfl | he2
          · simp only [mem_insert, mem_singleton] at hu2e; rcases hu2e with h | h; exact absurd h hu23; exact absurd h (fun h => hz4n (h ▸ by simp))
          · rw [absorbed_addEdgeN] at he2; rcases mem_insert.mp he2 with rfl | he3
            · simp only [mem_insert, mem_singleton] at hu2e; rcases hu2e with h | h; exact absurd h hu12.symm; exact absurd h (fun h => hz3n (h ▸ by simp))
            · rw [absorbed_addEdgeN] at he3; rcases mem_insert.mp he3 with rfl | he4
              · simp only [mem_insert, mem_singleton] at hu2e; rcases hu2e with h | h; exact absurd h hu23; exact absurd h (fun h => hz2n (h ▸ by simp))
              · rw [absorbed_addEdgeN] at he4; rcases mem_insert.mp he4 with rfl | he0
                · exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
                · exact Or.inl (hN0_only_v0 e he0)
      have hf2_ge2 : 2 ≤ (free0 u₂ \ ({γ₁, γ₂, γ₃} : Finset (Fin 6))).card := by
        have hsub : free0 u₂ ∩ {γ₁, γ₂, γ₃} ⊆ {γ₁, γ₃} := fun x hx => by
          have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
          simp only [mem_insert, mem_singleton] at hx2
          rcases hx2 with rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact absurd (mem_erase.mp (mem_filter.mp hx1).2).1 (by rw [hγ2]; exact fun h => h rfl)
          · exact mem_insert_of_mem (mem_singleton_self _)
        have h4 := hfree0_R1 u₂ hu2R1
        have := card_sdiff_add_card_inter (free0 u₂) {γ₁, γ₂, γ₃}
        have : (free0 u₂ ∩ {γ₁, γ₂, γ₃}).card ≤ 2 := (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
        omega
      obtain ⟨g6, _, z₆, _, hN4c, hN4s, _, hN4d, hdu2_3⟩ :=
        hfinish_1 N3 {γ₁, γ₂, γ₃} u₂ z₁ hN3c hN3s hN3u hu2R1 (fun h => hz1n (h ▸ by simp)) hu2_e3
          (by rw [hN3d u₂, hN2d u₂, if_pos (mem_insert_self _ _)]; have := hN0_deg_w u₂ (hR1_sub hu2R1); omega) hf2_ge2
      exact ⟨addEdgeN N3 g6 {u₂, z₆}, hN4c, hN4s, deg_le6_of_extras hsize hlin hcov hmax hv₀ hsupp11 hw_inj hw_av hN4c hN4s hR1_sub
        (fun u hu => by
          change u ∈ R₁ at hu; rw [hR1_eq, mem_insert, mem_insert, mem_singleton] at hu; rcases hu with h | h | h <;> subst u
          · rw [hN4d u₁, hN3d u₁, if_pos (mem_insert_self _ _), hN2d u₁, if_pos (mem_insert_self _ _)]
            have := hN0_deg_w u₁ (hR1_sub hu1R1); omega
          · exact hdu2_3
          · rw [hN4d u₃, hN3d u₃, hN2d u₃, if_pos (mem_insert_self _ _), if_pos (mem_insert_self _ _)]
            have := hN0_deg_w u₃ (hR1_sub hu3R1); omega)
        (fun v hv => by change v ∈ U2u at hv; exact absurd (card_pos.mpr ⟨v, hv⟩) (by omega))⟩


private lemma build_feas_k6 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w)
    (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card) :
    ∃ N : Fin 6 → Space, Compatible L c N ∧
      (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
      ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6 := by
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  have hr1_le3 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card ≤ 3 := hrb.1
  by_cases hle1 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card ≤ 1
  · exact build_feas_r01 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hle1
  · by_cases h2 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 2
    · by_cases hall : ∀ a ∈ (V11 v₀).filter (fun v => deg (TSet L) v = 1),
          ∀ b ∈ (V11 v₀).filter (fun v => deg (TSet L) v = 1), a ≠ b → ({a, b} : Block) ∈ PSet L
      · exact build_feas_r2a hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound h2 hall
      · push Not at hall
        exact build_feas_r2b hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound h2 hall
    · exact build_feas_r3 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound (by omega)

end E19H2H4H2H1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro L v₀ hbase c hc hpair w hw_inj hw_av hR1_sub hU2_bound
  exact E19H2H4H2H1.build_feas_k6 (BaseHyp.size hbase) (BaseHyp.linear hbase) (BaseHyp.covers hbase)
    (BaseHyp.maxSize hbase) (BaseHyp.cone hbase) (BaseHyp.supp11 hbase)
    (BaseHyp.m_ge10 hbase) (BaseHyp.m_le11 hbase) hc hpair hw_inj hw_av hR1_sub hU2_bound
