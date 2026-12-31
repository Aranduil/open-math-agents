import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1`

If the triples `K = Triples L` are 6-colorable in an `H4Core L M` configuration, then `M`
admits a proper 12-coloring. We absorb pairs of `M` into the 6 triple colors in two stages
(first eliminating vertices of remaining pair degree 7, then eliminating tight cycles of
remaining pair degree 6) and invoke Fournier's theorem.
-/

namespace E19H4R1H1

open Finset
open scoped Classical

private abbrev Pt := Fin 12
private abbrev Blk := Finset Pt
private abbrev Spc := Finset Blk

private def pd (L2 : Spc) (v : Pt) : ℕ := (L2.filter fun e => v ∈ e).card
private def td (K : Spc) (v : Pt) : ℕ := (K.filter fun a => v ∈ a).card

private def ValidC3 (K : Spc) (c3 : ↑K → Fin 6) : Prop :=
  ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

private def ValidF (K L2 : Spc) (c3 : ↑K → Fin 6) (f : ↑L2 → Option (Fin 6)) : Prop :=
  (∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 6, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
  (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)

private abbrev State (K L2 : Spc) :=
  { p : (↑K → Fin 6) × (↑L2 → Option (Fin 6)) // ValidC3 K p.1 ∧ ValidF K L2 p.1 p.2 }

private def ac (L2 : Spc) (f : ↑L2 → Option (Fin 6)) (v : Pt) : ℕ :=
  (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card

private def absCount (L2 : Spc) (f : ↑L2 → Option (Fin 6)) : ℕ :=
  (univ.filter fun e : ↑L2 => (f e).isSome).card

private def tCols (K : Spc) (c3 : ↑K → Fin 6) (v : Pt) : Finset (Fin 6) :=
  (univ.filter fun A : ↑K => v ∈ A.1).image c3

private def pCols (L2 : Spc) (f : ↑L2 → Option (Fin 6)) (v : Pt) : Finset (Fin 6) :=
  (univ.filter fun e : ↑L2 => v ∈ e.1).biUnion fun e =>
    match f e with
    | none => ∅
    | some c => {c}

private def usedCols (K L2 : Spc) (c3 : ↑K → Fin 6) (f : ↑L2 → Option (Fin 6)) (v : Pt) :
    Finset (Fin 6) :=
  tCols K c3 v ∪ pCols L2 f v

private lemma mem_tCols_iff {K : Spc} {c3 : ↑K → Fin 6} {v : Pt} {c : Fin 6} :
    c ∈ tCols K c3 v ↔ ∃ A : ↑K, v ∈ A.1 ∧ c3 A = c := by
  simp [tCols]

private lemma mem_pCols_iff {L2 : Spc} {f : ↑L2 → Option (Fin 6)} {v : Pt} {c : Fin 6} :
    c ∈ pCols L2 f v ↔ ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c := by
  simp only [pCols, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e, hv, hc⟩
    cases hfe : f e with
    | none => simp [hfe] at hc
    | some d => simp [hfe] at hc; exact ⟨e, hv, hc ▸ hfe⟩
  · rintro ⟨e, hv, hfe⟩; exact ⟨e, hv, by simp [hfe]⟩

private lemma mem_usedCols_iff {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    {v : Pt} {c : Fin 6} :
    c ∈ usedCols K L2 c3 f v ↔
      (∃ A : ↑K, v ∈ A.1 ∧ c3 A = c) ∨ (∃ e : ↑L2, v ∈ e.1 ∧ f e = some c) := by
  simp [usedCols, mem_tCols_iff, mem_pCols_iff]

private lemma not_mem_usedCols_iff {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    {v : Pt} {c : Fin 6} :
    c ∉ usedCols K L2 c3 f v ↔
      (∀ A : ↑K, v ∈ A.1 → c3 A ≠ c) ∧ (∀ e : ↑L2, v ∈ e.1 → f e ≠ some c) := by
  rw [mem_usedCols_iff]; push Not; rfl

private lemma disjoint_tCols_pCols {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (hf : ValidF K L2 c3 f) (v : Pt) : Disjoint (tCols K c3 v) (pCols L2 f v) := by
  rw [disjoint_left]
  intro c ht hp
  obtain ⟨A, hvA, rfl⟩ := mem_tCols_iff.mp ht
  obtain ⟨e, hve, hfe⟩ := mem_pCols_iff.mp hp
  exact disjoint_left.mp (hf.2 A e hfe) hvA hve

private lemma card_tCols {K : Spc} {c3 : ↑K → Fin 6} (hc3 : ValidC3 K c3) (v : Pt) :
    (tCols K c3 v).card = td K v := by
  unfold tCols td
  rw [card_image_of_injOn]
  · refine card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA; exact mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩
    · intro A _ B _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩
  · intro A hA B hB heq
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ heq

private lemma card_pCols {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (hf : ValidF K L2 c3 f) (v : Pt) : (pCols L2 f v).card = ac L2 f v := by
  unfold ac
  refine (card_bij (fun (e : ↑L2) (he : e ∈ univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) =>
    (f e).get (mem_filter.mp he).2.2) ?_ ?_ ?_).symm
  · intro e he
    have hv := (mem_filter.mp he).2.1
    have hs := (mem_filter.mp he).2.2
    exact mem_pCols_iff.mpr ⟨e, hv, (Option.some_get hs).symm⟩
  · intro e1 h1 e2 h2 heq
    by_contra hne
    have h1s := (Option.some_get (mem_filter.mp h1).2.2).symm
    have h2s : f e2 = some ((f e1).get (mem_filter.mp h1).2.2) := by
      rw [heq]; exact (Option.some_get (mem_filter.mp h2).2.2).symm
    exact disjoint_left.mp (hf.1 e1 e2 hne _ h1s h2s) (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  · intro c hc
    obtain ⟨e, hv, hfe⟩ := mem_pCols_iff.mp hc
    refine ⟨e, mem_filter.mpr ⟨mem_univ _, hv, by simp [hfe]⟩, ?_⟩
    simp [hfe]

private lemma card_usedCols {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (hc3 : ValidC3 K c3) (hf : ValidF K L2 c3 f) (v : Pt) :
    (usedCols K L2 c3 f v).card = td K v + ac L2 f v := by
  rw [usedCols, card_union_of_disjoint (disjoint_tCols_pCols hf v), card_tCols hc3 v, card_pCols hf v]

private lemma ac_le_pd {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (v : Pt) : ac L2 f v ≤ pd L2 v := by
  unfold ac pd
  refine card_le_card_of_injOn Subtype.val ?_ ?_
  · intro e he; exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2.1⟩
  · intro _ _ _ _ h; exact Subtype.ext h

private lemma validF_setNone {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) : ValidF K L2 c3 (Function.update f e₀ none) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne c h1 h2
    by_cases h10 : e1 = e₀
    · subst h10; simp at h1
    · by_cases h20 : e2 = e₀
      · subst h20; simp at h2
      · rw [Function.update_of_ne h10] at h1; rw [Function.update_of_ne h20] at h2
        exact hf.1 e1 e2 hne c h1 h2
  · intro A e h
    by_cases he0 : e = e₀
    · subst he0; simp at h
    · rw [Function.update_of_ne he0] at h; exact hf.2 A e h

private lemma validF_setSome {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 6)
    (hfree : ∀ v ∈ e₀.1, c ∉ usedCols K L2 c3 f v) :
    ValidF K L2 c3 (Function.update f e₀ (some c)) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases h10 : e1 = e₀
    · subst h10; simp at h1; subst h1
      rw [Function.update_of_ne hne.symm] at h2
      rw [disjoint_left]; intro v hv1 hv2
      exact ((not_mem_usedCols_iff.mp (hfree v hv1)).2 e2 hv2) h2
    · by_cases h20 : e2 = e₀
      · subst h20; simp at h2; subst h2
        rw [Function.update_of_ne h10] at h1
        rw [disjoint_right]; intro v hv2 hv1
        exact ((not_mem_usedCols_iff.mp (hfree v hv2)).2 e1 hv1) h1
      · rw [Function.update_of_ne h10] at h1; rw [Function.update_of_ne h20] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e h
    by_cases he0 : e = e₀
    · subst he0; simp at h
      rw [disjoint_right]; intro v hve hvA
      exact ((not_mem_usedCols_iff.mp (hfree v hve)).1 A hvA) h.symm
    · rw [Function.update_of_ne he0] at h; exact hf.2 A e h

private lemma ac_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) (v : Pt) :
    ac L2 (Function.update f e₀ none) v = if v ∈ e₀.1 then ac L2 f v - 1 else ac L2 f v := by
  unfold ac
  have hS : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ none e).isSome) =
      (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).erase e₀ := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  rw [hS]
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv, hsome⟩)]
  · rw [if_neg hv, erase_eq_of_notMem (by simp [hv])]

private lemma ac_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (e₀ : ↑L2) (c : Fin 6)
    (hnone : f e₀ = none) (v : Pt) :
    ac L2 (Function.update f e₀ (some c)) v = if v ∈ e₀.1 then ac L2 f v + 1 else ac L2 f v := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hS : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ (some c) e).isSome) =
        insert e₀ (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases h : e = e₀
      · subst h; simp [hv]
      · simp [h]
    rw [hS, card_insert_of_notMem (by simp [hnone])]
  · rw [if_neg hv]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases h : e = e₀
    · subst h; simp [hv]
    · simp [h]

private lemma absCount_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) :
    absCount L2 (Function.update f e₀ none) = absCount L2 f - 1 := by
  unfold absCount
  have hS : (univ.filter fun e : ↑L2 => (Function.update f e₀ none e).isSome) =
      (univ.filter fun e : ↑L2 => (f e).isSome).erase e₀ := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  rw [hS]
  exact card_erase_of_mem (mem_filter.mpr ⟨mem_univ e₀, hsome⟩)

private lemma absCount_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (e₀ : ↑L2) (c : Fin 6)
    (hnone : f e₀ = none) :
    absCount L2 (Function.update f e₀ (some c)) = absCount L2 f + 1 := by
  unfold absCount
  have hS : (univ.filter fun e : ↑L2 => (Function.update f e₀ (some c) e).isSome) =
      insert e₀ (univ.filter fun e : ↑L2 => (f e).isSome) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  rw [hS, card_insert_of_notMem (by simp [hnone])]

private lemma ac_recolorEdge {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (e₀ : ↑L2) (d : Fin 6)
    (hsome : (f e₀).isSome) (v : Pt) :
    ac L2 (Function.update f e₀ (some d)) v = ac L2 f v := by
  unfold ac; congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
  by_cases h : e = e₀
  · subst h; simp [hsome]
  · simp [h]

private lemma absCount_recolorEdge {L2 : Spc} (f : ↑L2 → Option (Fin 6)) (e₀ : ↑L2) (d : Fin 6)
    (hsome : (f e₀).isSome) :
    absCount L2 (Function.update f e₀ (some d)) = absCount L2 f := by
  unfold absCount; congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
  by_cases h : e = e₀
  · subst h; simp [hsome]
  · simp [h]

private lemma valid_recolorTriple {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (hc3 : ValidC3 K c3) (hf : ValidF K L2 c3 f) (A₀ : ↑K) (d : Fin 6)
    (hfree : ∀ v ∈ A₀.1, d ∉ usedCols K L2 c3 f v) :
    ValidC3 K (Function.update c3 A₀ d) ∧ ValidF K L2 (Function.update c3 A₀ d) f := by
  refine ⟨?_, hf.1, ?_⟩
  · intro A B hne hmeet
    by_cases hA : A = A₀
    · subst hA; rw [Function.update_self, Function.update_of_ne hne.symm]
      obtain ⟨v, hv⟩ := hmeet
      exact ((not_mem_usedCols_iff.mp (hfree v (mem_inter.mp hv).1)).1 B (mem_inter.mp hv).2).symm
    · by_cases hB : B = A₀
      · subst hB; rw [Function.update_self, Function.update_of_ne hA]
        obtain ⟨v, hv⟩ := hmeet
        exact (not_mem_usedCols_iff.mp (hfree v (mem_inter.mp hv).2)).1 A (mem_inter.mp hv).1
      · rw [Function.update_of_ne hA, Function.update_of_ne hB]; exact hc3 A B hne hmeet
  · intro A e h
    by_cases hA : A = A₀
    · subst hA; rw [Function.update_self] at h
      rw [disjoint_left]; intro v hvA hve
      exact ((not_mem_usedCols_iff.mp (hfree v hvA)).2 e hve) h
    · rw [Function.update_of_ne hA] at h; exact hf.2 A e h

private lemma usedCols_setNone_subset {K L2 : Spc} {c3 : ↑K → Fin 6} {f : ↑L2 → Option (Fin 6)}
    (e₀ : ↑L2) (v : Pt) :
    usedCols K L2 c3 (Function.update f e₀ none) v ⊆ usedCols K L2 c3 f v := by
  intro c hc
  rw [mem_usedCols_iff] at hc ⊢
  rcases hc with h | ⟨e, hv, hfe⟩
  · exact Or.inl h
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact Or.inr ⟨e, hv, hfe⟩

private lemma not_mem_usedCols_setNone_self {K L2 : Spc} {c3 : ↑K → Fin 6}
    {f : ↑L2 → Option (Fin 6)} (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 6)
    (he₀ : f e₀ = some c) (v : Pt) (hv : v ∈ e₀.1) :
    c ∉ usedCols K L2 c3 (Function.update f e₀ none) v := by
  rw [not_mem_usedCols_iff]
  refine ⟨fun A hvA hA => disjoint_left.mp (hf.2 A e₀ (hA ▸ he₀)) hvA hv, fun e hve hfe => ?_⟩
  by_cases he : e = e₀
  · subst he; simp at hfe
  · rw [Function.update_of_ne he] at hfe
    exact disjoint_left.mp (hf.1 e e₀ he c hfe he₀) hve hv

private lemma not_mem_usedCols_recolorTriple_self {K L2 : Spc} {c3 : ↑K → Fin 6}
    {f : ↑L2 → Option (Fin 6)} (hc3 : ValidC3 K c3) (hf : ValidF K L2 c3 f) (A₀ : ↑K) (d : Fin 6)
    (hd : d ≠ c3 A₀) (v : Pt) (hv : v ∈ A₀.1) :
    c3 A₀ ∉ usedCols K L2 (Function.update c3 A₀ d) f v := by
  rw [not_mem_usedCols_iff]
  refine ⟨fun A hvA hA => ?_, fun e hve hfe => disjoint_left.mp (hf.2 A₀ e hfe) hv hve⟩
  by_cases heq : A = A₀
  · subst heq; simp [hd] at hA
  · rw [Function.update_of_ne heq] at hA
    exact hc3 A A₀ heq ⟨v, mem_inter.mpr ⟨hvA, hv⟩⟩ hA

/-- Pair-counting on any subset `S` for a linear family `H` of triples. -/
private lemma four_sum_td_le {H : Spc} (h3 : ∀ a ∈ H, a.card = 3)
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1) (S : Finset Pt) :
    4 * (∑ v ∈ S, (H.filter fun a => v ∈ a).card) ≤ 6 * H.card + S.card * (S.card - 1) := by
  have hswap : ∑ v ∈ S, (H.filter fun a => v ∈ a).card = ∑ a ∈ H, (a ∩ S).card := by
    calc ∑ v ∈ S, (H.filter fun a => v ∈ a).card
        = ∑ v ∈ S, ∑ a ∈ H, if v ∈ a then 1 else 0 := by
          refine sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ a ∈ H, ∑ v ∈ S, if v ∈ a then 1 else 0 := sum_comm
      _ = ∑ a ∈ H, (a ∩ S).card := by
          refine sum_congr rfl fun a _ => ?_
          rw [← card_filter]; congr 1; ext v; simp [and_comm]
  rw [hswap]
  have hpoint : ∀ a ∈ H, 4 * (a ∩ S).card ≤ 6 + (a ∩ S).offDiag.card := fun a ha => by
    rw [offDiag_card]
    have hle : (a ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans (h3 a ha).le
    have hmul : (a ∩ S).card * (a ∩ S).card - (a ∩ S).card =
        (a ∩ S).card * ((a ∩ S).card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    interval_cases hk : (a ∩ S).card <;> omega
  have hsum1 : 4 * (∑ a ∈ H, (a ∩ S).card) ≤ 6 * H.card + ∑ a ∈ H, (a ∩ S).offDiag.card := by
    calc 4 * (∑ a ∈ H, (a ∩ S).card)
        = ∑ a ∈ H, 4 * (a ∩ S).card := mul_sum ..
      _ ≤ ∑ a ∈ H, (6 + (a ∩ S).offDiag.card) := sum_le_sum hpoint
      _ = 6 * H.card + ∑ a ∈ H, (a ∩ S).offDiag.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hdisj : (H : Set Blk).PairwiseDisjoint (fun a => (a ∩ S).offDiag) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro p hpa hpb
    obtain ⟨hpa1, hpa2, hpne⟩ := mem_offDiag.mp hpa
    obtain ⟨hpb1, hpb2, _⟩ := mem_offDiag.mp hpb
    have hsub : ({p.1, p.2} : Finset Pt) ⊆ a ∩ b := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨(mem_inter.mp hpa1).1, (mem_inter.mp hpb1).1⟩
      · rw [mem_singleton.mp hx]
        exact mem_inter.mpr ⟨(mem_inter.mp hpa2).1, (mem_inter.mp hpb2).1⟩
    have h2 : 2 ≤ (a ∩ b).card := by
      have := card_le_card hsub; rwa [card_pair hpne] at this
    have := hlin a ha b hb hab; omega
  have hsubU : H.biUnion (fun a => (a ∩ S).offDiag) ⊆ S.offDiag := by
    intro p hp; obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpa
    exact mem_offDiag.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2, hne⟩
  have hoff : ∑ a ∈ H, (a ∩ S).offDiag.card ≤ S.card * (S.card - 1) := by
    rw [← card_biUnion hdisj]
    have h1 := card_le_card hsubU
    rw [offDiag_card] at h1
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  omega

/-- Edge helper: any 2-element block containing `x` has a unique other endpoint `y ≠ x`. -/
private lemma pair_other {e : Blk} {x : Pt} (h2 : e.card = 2) (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨b, hab.symm, rfl⟩
  · rw [mem_singleton.mp hx]; exact ⟨a, hab, pair_comm a b⟩


private abbrev NCond (tdF pF t4 a4 t5 a5 : ℤ) : Prop :=
  0 ≤ tdF ∧ tdF ≤ 4 ∧ pF = 4 - tdF ∧
  (t4 = 0 ∨ t4 = 1) ∧ (a4 = 0 ∨ a4 = 1) ∧ t4 + a4 ≤ 1 ∧
  (t5 = 0 ∨ t5 = 1) ∧ (a5 = 0 ∨ a5 = 1) ∧ t5 + a5 ≤ 1 ∧
  2 ≤ tdF + t4 + t5 ∧ tdF + t4 + t5 ≤ 5 ∧
  2 * (tdF + t4 + t5) + (pF + a4 + a5) + 1 ≤ 11

private abbrev RCond (tdF t a rcF rc : ℤ) : Prop :=
  0 ≤ tdF ∧ tdF ≤ 4 ∧ (t = 0 ∨ t = 1) ∧ (a = 0 ∨ a = 1) ∧ t + a ≤ 1 ∧
  2 ≤ tdF + 1 + t ∧ tdF + 1 + t ≤ 5 ∧
  (rcF = 0 ∨ (rcF = 1 ∧ tdF + 1 + t = 2 ∧ a = 0)) ∧
  (rc = 0 ∨ (rc = 1 ∧ a = 1 ∧ tdF + 1 + t = 2 ∧ rcF = 0))

private lemma fN_00 {tdF pF t4 a4 t5 a5 : ℤ} (h : NCond tdF pF t4 a4 t5 a5) :
    -24 - 2 * tdF + 4 * t4 + 4 * t5 + 9 * pF + 12 * a4 + 12 * a5 +
    2 * (tdF + t4 + t5) + 6 * tdF -
    3 * ((t4 + a4) * tdF - (if tdF = 4 ∧ t4 = 1 then 2 else 0)) -
    3 * ((t5 + a5) * tdF - (if tdF = 4 ∧ t5 = 1 then 2 else 0)) ≥ 0 := by
  rcases h with ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩
  rcases ht4 with rfl | rfl <;> rcases ha4 with rfl | rfl <;>
    rcases ht5 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> (try split_ifs) <;> omega

private lemma fR_00 {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    20 - 2 * tdF + 4 * t - 9 * rcF + 12 * a - 24 * rc - 3 * tdF - 3 * ((t + a) * tdF) ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> omega

private lemma fN_01a {tdF pF t4 a4 t5 a5 : ℤ} (h : NCond tdF pF t4 a4 t5 a5) :
    -20 + 3 * tdF + 27 * t4 + 4 * t5 + 8 * pF + 32 * a4 + 12 * a5 +
    2 * (tdF + t4 + t5) -
    8 * ((t4 + a4) * tdF - (if tdF = 4 ∧ t4 = 1 then 2 else 0)) -
    3 * ((t5 + a5) * tdF - (if tdF = 4 ∧ t5 = 1 then 2 else 0)) -
    8 * (if t4 + a4 = 1 then pF else 0) ≥ 0 := by
  rcases h with ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩
  rcases ht4 with rfl | rfl <;> rcases ha4 with rfl | rfl <;>
    rcases ht5 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> (try split_ifs) <;> omega

private lemma fR4_01a {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    20 + 3 * tdF + 4 * t - 8 * rcF + 12 * a - 24 * rc - 8 * tdF - 3 * ((t + a) * tdF) ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> omega

private lemma fR5_01a {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    3 * tdF + 27 * t - 8 * rcF + 32 * a - 24 * rc -
    8 * ((t + a) * tdF) - 3 * tdF + 8 * (if rcF = 1 ∧ t = 0 then (1 : ℤ) else 0) ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> (try split_ifs) <;> omega

private lemma fN_01b {tdF pF t4 a4 t5 a5 : ℤ} (h : NCond tdF pF t4 a4 t5 a5) :
    -28 - 5 * tdF - 6 * t4 - 6 * t5 + 15 * pF + 12 * a5 +
    12 * (tdF + t4 + t5) -
    3 * ((t5 + a5) * tdF - (if tdF = 4 ∧ t5 = 1 then 2 else 0)) ≥ 0 := by
  rcases h with ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩
  rcases ht4 with rfl | rfl <;> rcases ha4 with rfl | rfl <;>
    rcases ht5 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> (try split_ifs) <;> omega

private lemma fR4_01b {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    20 - 5 * tdF - 6 * t - 15 * rcF + 12 * a - 24 * rc - 3 * ((t + a) * tdF) + 10 * t ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> omega

private lemma fR5_01b {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    32 - 5 * tdF - 6 * t - 15 * rcF - 24 * rc - 3 * tdF ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> omega

private lemma fN_02 {tdF pF t4 a4 t5 a5 : ℤ} (h : NCond tdF pF t4 a4 t5 a5) :
    -48 - 2 * tdF - 4 * t4 - 14 * t5 + 12 * pF + 8 * a4 +
    14 * (tdF + t4 + t5) -
    2 * ((t4 + a4) * tdF - (if tdF = 4 ∧ t4 = 1 then 2 else 0)) -
    2 * (if t4 + a4 = 1 then pF else 0) ≥ 0 := by
  rcases h with ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩
  rcases ht4 with rfl | rfl <;> rcases ha4 with rfl | rfl <;>
    rcases ht5 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> (try split_ifs) <;> omega

private lemma fR4_02 {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    26 - 2 * tdF - 14 * t - 12 * rcF - 2 * tdF ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> omega

private lemma fR5_02 {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    12 - 2 * tdF - 4 * t - 12 * rcF + 8 * a - 16 * rc -
    2 * ((t + a) * tdF) + 4 * t + 2 * (if rcF = 1 ∧ t = 0 then (1 : ℤ) else 0) ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> (try split_ifs) <;> omega

private lemma fN_PN3 {tdF pF t4 a4 t5 a5 : ℤ} (h : NCond tdF pF t4 a4 t5 a5) :
    -36 - 5 * tdF - 8 * t4 - 8 * t5 + 12 * pF + 12 * a4 + 12 * a5 +
    14 * (tdF + t4 + t5) -
    3 * ((t4 + a4) * tdF - (if tdF = 4 ∧ t4 = 1 then 2 else 0)) -
    3 * ((t5 + a5) * tdF - (if tdF = 4 ∧ t5 = 1 then 2 else 0)) ≥ 0 := by
  rcases h with ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩
  rcases ht4 with rfl | rfl <;> rcases ha4 with rfl | rfl <;>
    rcases ht5 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> (try split_ifs) <;> omega

private lemma fR_PN3 {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    41 - 5 * tdF - 8 * t - 33 * rcF + 12 * a - 24 * rc - 3 * tdF - 3 * ((t + a) * tdF) ≥ 0 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> omega

private lemma fR_ub {tdF t a rcF rc : ℤ} (h : RCond tdF t a rcF rc) :
    tdF + t + 3 * rcF + 3 * rc ≤ 4 := by
  rcases h with ⟨h0, h4, ht, ha, hin, hge2, hle5, hrcF, hrc⟩
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hrcF with rfl | ⟨rfl, _, _⟩ <;> rcases hrc with rfl | ⟨rfl, _, _, _⟩ <;> omega

private lemma NCond_symm {tdF pF t4 a4 t5 a5 : ℤ} (h : NCond tdF pF t4 a4 t5 a5) :
    NCond tdF pF t5 a5 t4 a4 := by
  rcases h with ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩
  exact ⟨h0, h4, hp, ht5, ha5, hin5, ht4, ha4, hin4, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- Stage 1: eliminate all vertices with `pd = 7 ∧ ac = 0` when `K` is 6-colorable. -/
private lemma exists_cap6 (L M K L2 : Spc)
    (hK_eq : K = L.filter fun a => 3 ≤ a.card)
    (hL2_eq : L2 = M.filter fun e => e.card = 2)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Pt, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hupper : ∀ a ∈ L, a.card ≤ 3)
    (h15 : K.card ≤ 15)
    (h7 : ∀ v : Pt, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hML : M ⊆ L)
    (hcol6 : ∃ c : ↑K → Fin 6, ValidC3 K c) :
    ∃ s : State K L2, ∀ v : Pt, pd L2 v - ac L2 s.1.2 v ≤ 6 := by
  have hK_mem : ∀ a, a ∈ K ↔ a ∈ L ∧ 3 ≤ a.card := fun a => by rw [hK_eq, mem_filter]
  have hL2_mem : ∀ e, e ∈ L2 ↔ e ∈ M ∧ e.card = 2 := fun e => by rw [hL2_eq, mem_filter]
  have hK3 : ∀ a ∈ K, a.card = 3 := fun a ha => by
    obtain ⟨h1, h2⟩ := (hK_mem a).mp ha; have h3 := hupper a h1; omega
  have hKlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a ((hK_mem a).mp ha).1 b ((hK_mem b).mp hb).1
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => ((hL2_mem e).mp he).2
  have hrel_K : ∀ v : Pt, (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * td K v = 11 := fun v => by
    have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hupper v
    have h1 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := rfl
    have h2 : td K v = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
      unfold td; rw [hK_eq]
    rw [h2]; convert hrel using 2
  have hbudget : ∀ v : Pt, pd L2 v + 2 * td K v ≤ 11 := fun v => by
    have hrel := hrel_K v
    have hle : pd L2 v ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
      refine card_le_card fun e he => ?_
      obtain ⟨heL2, hve⟩ := mem_filter.mp he
      obtain ⟨heM, he2⟩ := (hL2_mem e).mp heL2
      exact mem_filter.mpr ⟨hML heM, he2, hve⟩
    omega
  have htd_ge2 : ∀ v : Pt, 2 ≤ td K v := fun v => by
    have hrel := hrel_K v; have hv := h7 v; omega
  have hpd_le7 : ∀ v : Pt, pd L2 v ≤ 7 := fun v => by
    have := hbudget v; have := htd_ge2 v; omega
  have htd_le5 : ∀ v : Pt, td K v ≤ 5 := fun v => by
    have := hbudget v; omega
  obtain ⟨c3₀, hc3₀⟩ := hcol6
  let s₀ : State K L2 := ⟨(c3₀, fun _ => none), hc3₀,
    ⟨fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩⟩
  let ov (f : ↑L2 → Option (Fin 6)) (v : Pt) : ℤ :=
    if pd L2 v = 7 ∧ ac L2 f v = 0 then 1 else 0
  let score1 (s : State K L2) : ℤ :=
    -(1000 : ℤ) * (∑ v : Pt, ov s.1.2 v) - (absCount L2 s.1.2 : ℤ)
  have hne : (univ : Finset (State K L2)).Nonempty := ⟨s₀, mem_univ _⟩
  obtain ⟨s, _, hs_max⟩ := exists_max_image (univ : Finset (State K L2)) score1 hne
  refine ⟨s, ?_⟩
  by_contra hbad; push Not at hbad
  obtain ⟨v₀, hv₀_gt⟩ := hbad
  set c3 := s.1.1
  set f := s.1.2
  have hc3 : ValidC3 K c3 := s.2.1
  have hf : ValidF K L2 c3 f := s.2.2
  have hpd0 : pd L2 v₀ = 7 := by have := hpd_le7 v₀; omega
  have hac0 : ac L2 f v₀ = 0 := by omega
  have htd0 : td K v₀ = 2 := by have := hbudget v₀; have := htd_ge2 v₀; omega
  -- Helper: optimality comparison
  have hopt : ∀ (c3' : ↑K → Fin 6) (f' : ↑L2 → Option (Fin 6)),
      ValidC3 K c3' → ValidF K L2 c3' f' →
      -(1000 : ℤ) * (∑ v : Pt, ov f' v) - (absCount L2 f' : ℤ) ≤
      -(1000 : ℤ) * (∑ v : Pt, ov f v) - (absCount L2 f : ℤ) := fun c3' f' h1 h2 =>
    hs_max ⟨(c3', f'), h1, h2⟩ (mem_univ _)
  -- Helper: any absorbed edge has a crit endpoint (pd = 7 ∧ ac = 1)
  let crit (v : Pt) : Prop := pd L2 v = 7 ∧ ac L2 f v = 1
  have hcrit_td : ∀ v, crit v → td K v = 2 := fun v hv => by
    have := hbudget v; have := htd_ge2 v; omega
  have h_edge_crit : ∀ e : ↑L2, (f e).isSome → ∃ x ∈ e.1, crit x := fun e hsome => by
    by_contra hno; push Not at hno
    let f' := Function.update f e none
    have hle := hopt c3 f' hc3 (validF_setNone hf e)
    have hover_le : ∀ v : Pt, ov f' v ≤ ov f v := fun v => by
      dsimp only [ov, f']
      rw [ac_setNone f e hsome v]
      by_cases hv_mem : v ∈ e.1
      · rw [if_pos hv_mem]
        by_cases h1 : pd L2 v = 7 ∧ ac L2 f v - 1 = 0
        · by_cases h2 : pd L2 v = 7 ∧ ac L2 f v = 0
          · simp [h1, h2]
          · exfalso
            have hpos : 0 < ac L2 f v := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hv_mem, hsome⟩⟩
            exact hno v hv_mem ⟨h1.1, by omega⟩
        · rw [if_neg h1]; split_ifs <;> omega
      · rw [if_neg hv_mem]
    have hsum_le : ∑ v : Pt, ov f' v ≤ ∑ v : Pt, ov f v := sum_le_sum fun v _ => hover_le v
    have habs_lt : absCount L2 f' < absCount L2 f := by
      rw [absCount_setNone f e hsome]
      have hpos : 0 < absCount L2 f := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hsome⟩⟩
      omega
    linarith
  -- Direct add at v0: for every pair {v0, u} ∈ L2, usedCols v0 ∪ usedCols u = univ
  have h_no_add0 : ∀ e : ↑L2, v₀ ∈ e.1 → ∀ c : Fin 6, ∃ x ∈ e.1, c ∈ usedCols K L2 c3 f x := by
    intro e hv0e c
    have hfe_none : f e = none := by
      by_contra hne
      have hpos : 0 < ac L2 f v₀ :=
        card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hv0e, Option.isSome_iff_ne_none.mpr hne⟩⟩
      omega
    by_contra hfree; push Not at hfree
    let f' := Function.update f e (some c)
    have hle := hopt c3 f' hc3 (validF_setSome hf e c hfree)
    have hover_le : ∀ v : Pt, ov f' v ≤ ov f v := fun v => by
      dsimp only [ov, f']; rw [ac_setSome f e c hfe_none v]
      by_cases hv_mem : v ∈ e.1
      · rw [if_pos hv_mem, if_neg (by omega : ¬(pd L2 v = 7 ∧ ac L2 f v + 1 = 0))]; split_ifs <;> omega
      · rw [if_neg hv_mem]
    have hv0_drop : ov f' v₀ < ov f v₀ := by
      dsimp only [ov, f']; rw [ac_setSome f e c hfe_none v₀, if_pos hv0e, if_neg (by omega), if_pos ⟨hpd0, hac0⟩]
      omega
    have hsum_lt : ∑ v : Pt, ov f' v < ∑ v : Pt, ov f v :=
      sum_lt_sum (fun v _ => hover_le v) ⟨v₀, mem_univ _, hv0_drop⟩
    have habs_eq : absCount L2 f' = absCount L2 f + 1 := absCount_setSome f e c hfe_none
    linarith
  -- Unpack the two triples T4, T5 through v0, their colors c4 ≠ c5, and the partition {v0} ∪ N ∪ R4 ∪ R5
  have hK0_card : (K.filter fun a => v₀ ∈ a).card = 2 := htd0
  obtain ⟨T4, T5, hT45_ne, hK0_eq⟩ := card_eq_two.mp hK0_card
  have hT4_mem : T4 ∈ K ∧ v₀ ∈ T4 := mem_filter.mp (hK0_eq ▸ mem_insert_self T4 {T5})
  have hT5_mem : T5 ∈ K ∧ v₀ ∈ T5 := mem_filter.mp (hK0_eq ▸ mem_insert_of_mem (mem_singleton_self T5))
  let A4 : ↑K := ⟨T4, hT4_mem.1⟩
  let A5 : ↑K := ⟨T5, hT5_mem.1⟩
  let c4 : Fin 6 := c3 A4
  let c5 : Fin 6 := c3 A5
  have hc45 : c4 ≠ c5 := hc3 A4 A5 (fun h => hT45_ne (congrArg Subtype.val h))
    ⟨v₀, mem_inter.mpr ⟨hT4_mem.2, hT5_mem.2⟩⟩
  let F0 : Finset (Fin 6) := (univ : Finset (Fin 6)) \ {c4, c5}
  have hF0_card : F0.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc45]
  have hused0 : usedCols K L2 c3 f v₀ = {c4, c5} := by
    ext c; rw [mem_usedCols_iff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨A, hvA, rfl⟩ | ⟨e, hve, hfe⟩)
      · have hAm : A.1 ∈ K.filter fun a => v₀ ∈ a := mem_filter.mpr ⟨A.2, hvA⟩
        rw [hK0_eq, mem_insert, mem_singleton] at hAm
        rcases hAm with h | h
        · left; exact congrArg c3 (Subtype.ext h)
        · right; exact congrArg c3 (Subtype.ext h)
      · exfalso
        have hpos : 0 < ac L2 f v₀ := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hve, by simp [hfe]⟩⟩
        omega
    · rintro (rfl | rfl)
      · exact Or.inl ⟨A4, hT4_mem.2, rfl⟩
      · exact Or.inl ⟨A5, hT5_mem.2, rfl⟩
  let R4 : Finset Pt := T4.erase v₀
  let R5 : Finset Pt := T5.erase v₀
  let N : Finset Pt := univ.filter fun u => u ≠ v₀ ∧ ({v₀, u} : Blk) ∈ L2
  have hR4_card : R4.card = 2 := by rw [card_erase_of_mem hT4_mem.2, hK3 T4 hT4_mem.1]
  have hR5_card : R5.card = 2 := by rw [card_erase_of_mem hT5_mem.2, hK3 T5 hT5_mem.1]
  have hN_card : N.card = 7 := by
    rw [← hpd0]; unfold pd
    refine card_bij (fun u _ => ({v₀, u} : Blk)) ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2.2, mem_insert_self v₀ {u}⟩
    · intro u1 h1 u2 h2 heq
      have hne1 := (mem_filter.mp h1).2.1
      have hne2 := (mem_filter.mp h2).2.1
      have hmem : u1 ∈ ({v₀, u2} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self u1)
      rcases mem_insert.mp hmem with h | h
      · exact absurd h hne1
      · exact mem_singleton.mp h
    · intro e he
      obtain ⟨heL2, hv0e⟩ := mem_filter.mp he
      obtain ⟨u, huv, rfl⟩ := pair_other (h2L2 e heL2) hv0e
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, huv, heL2⟩, rfl⟩
  have hR4_R5_disj : Disjoint R4 R5 := by
    rw [disjoint_left]; intro x hx4 hx5
    have h4 := mem_erase.mp hx4; have h5 := mem_erase.mp hx5
    have hsub : ({v₀, x} : Blk) ⊆ T4 ∩ T5 := by
      intro y hy; rcases mem_insert.mp hy with rfl | hy
      · exact mem_inter.mpr ⟨hT4_mem.2, hT5_mem.2⟩
      · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨h4.2, h5.2⟩
    have h2 := card_le_card hsub; rw [card_pair h4.1.symm] at h2
    have := hKlin T4 hT4_mem.1 T5 hT5_mem.1 hT45_ne; omega
  have hN_R4_disj : Disjoint N R4 := by
    rw [disjoint_left]; intro x hxN hx4
    obtain ⟨_, hne, heL2⟩ := mem_filter.mp hxN
    obtain ⟨_, hxT4⟩ := mem_erase.mp hx4
    have hne_blk : ({v₀, x} : Blk) ≠ T4 := fun h => by
      have := congrArg card h; rw [card_pair hne.symm, hK3 T4 hT4_mem.1] at this; omega
    have hsub : ({v₀, x} : Blk) ⊆ ({v₀, x} : Blk) ∩ T4 :=
      subset_inter Subset.rfl (fun y hy => by
        rcases mem_insert.mp hy with rfl | hy; exact hT4_mem.2; exact (mem_singleton.mp hy) ▸ hxT4)
    have h2 := card_le_card hsub; rw [card_pair hne.symm] at h2
    have := hlin _ (hML ((hL2_mem _).mp heL2).1) T4 ((hK_mem _).mp hT4_mem.1).1 hne_blk; omega
  have hN_R5_disj : Disjoint N R5 := by
    rw [disjoint_left]; intro x hxN hx5
    obtain ⟨_, hne, heL2⟩ := mem_filter.mp hxN
    obtain ⟨_, hxT5⟩ := mem_erase.mp hx5
    have hne_blk : ({v₀, x} : Blk) ≠ T5 := fun h => by
      have := congrArg card h; rw [card_pair hne.symm, hK3 T5 hT5_mem.1] at this; omega
    have hsub : ({v₀, x} : Blk) ⊆ ({v₀, x} : Blk) ∩ T5 :=
      subset_inter Subset.rfl (fun y hy => by
        rcases mem_insert.mp hy with rfl | hy; exact hT5_mem.2; exact (mem_singleton.mp hy) ▸ hxT5)
    have h2 := card_le_card hsub; rw [card_pair hne.symm] at h2
    have := hlin _ (hML ((hL2_mem _).mp heL2).1) T5 ((hK_mem _).mp hT5_mem.1).1 hne_blk; omega
  have hv0_notN : v₀ ∉ N := fun h => (mem_filter.mp h).2.1 rfl
  have hv0_notR4 : v₀ ∉ R4 := notMem_erase v₀ T4
  have hv0_notR5 : v₀ ∉ R5 := notMem_erase v₀ T5
  have hpart_univ : ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    have d1 : Disjoint ({v₀} : Finset Pt) N := disjoint_singleton_left.mpr hv0_notN
    have d2 : Disjoint ({v₀} ∪ N) R4 := disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR4, hN_R4_disj⟩
    have d3 : Disjoint ({v₀} ∪ N ∪ R4) R5 :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR5, hN_R5_disj⟩, hR4_R5_disj⟩
    rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1,
      card_singleton, hN_card, hR4_card, hR5_card, card_univ, Fintype.card_fin]
  -- Every u ∈ N has F0 ⊆ usedCols u and is NOT crit
  have hN_F0 : ∀ u ∈ N, F0 ⊆ usedCols K L2 c3 f u := fun u hu c hc => by
    have heL2 : ({v₀, u} : Blk) ∈ L2 := (mem_filter.mp hu).2.2
    obtain ⟨x, hx, hcx⟩ := h_no_add0 ⟨{v₀, u}, heL2⟩ (mem_insert_self v₀ {u}) c
    rcases mem_insert.mp hx with hxv | hx
    · exfalso; rw [hxv, hused0] at hcx; exact (mem_sdiff.mp hc).2 hcx
    · exact (mem_singleton.mp hx) ▸ hcx
  have hN_not_crit : ∀ u ∈ N, ¬ crit u := fun u hu hcu => by
    have h4 : 4 ≤ (usedCols K L2 c3 f u).card := hF0_card ▸ card_le_card (hN_F0 u hu)
    rw [card_usedCols hc3 hf u, hcrit_td u hcu, hcu.2] at h4; omega
  -- Swap & 1-edge-recolor for any F0-absorbed edge incident to u ∈ N:
  -- The other endpoint w MUST be crit (hence w ∈ R4 ∪ R5) AND usedCols u ∪ usedCols w = univ!
  have hN_F0_edge : ∀ u ∈ N, ∀ e : ↑L2, u ∈ e.1 → ∀ c ∈ F0, f e = some c →
      ∃ w : Pt, w ≠ u ∧ e.1 = {u, w} ∧ crit w ∧ w ∈ R4 ∪ R5 ∧
        ∀ d : Fin 6, d ∈ usedCols K L2 c3 f u ∨ d ∈ usedCols K L2 c3 f w := by
    intro u hu e hue c hc hfe
    obtain ⟨w, hwu, he_eq⟩ := pair_other (h2L2 e.1 e.2) hue
    have hv0e_mem : ({v₀, u} : Blk) ∈ L2 := (mem_filter.mp hu).2.2
    let e0 : ↑L2 := ⟨{v₀, u}, hv0e_mem⟩
    have he0_none : f e0 = none := by
      by_contra hne
      have hpos : 0 < ac L2 f v₀ := card_pos.mpr ⟨e0, mem_filter.mpr
        ⟨mem_univ _, mem_insert_self v₀ {u}, Option.isSome_iff_ne_none.mpr hne⟩⟩
      omega
    have hc_not0 : c ∉ usedCols K L2 c3 f v₀ := by rw [hused0]; exact (mem_sdiff.mp hc).2
    -- First show crit w via 1-for-1 swap (unabsorb e, absorb e0 with c)
    have hcrit_w : crit w := by
      by_contra hnc
      let f1 := Function.update f e none
      have hf1 : ValidF K L2 c3 f1 := validF_setNone hf e
      have hc_free_e0 : ∀ x ∈ e0.1, c ∉ usedCols K L2 c3 f1 x := fun x hx => by
        rcases mem_insert.mp hx with hxv | hx
        · rw [hxv]; exact fun h => hc_not0 (usedCols_setNone_subset e v₀ h)
        · rw [mem_singleton.mp hx]; exact not_mem_usedCols_setNone_self hf e c hfe u hue
      have he0_ne_e : e0 ≠ e := fun h => by rw [h, hfe] at he0_none; simp at he0_none
      have hf1_e0 : f1 e0 = none := by dsimp only [f1]; rw [Function.update_of_ne he0_ne_e]; exact he0_none
      let f2 := Function.update f1 e0 (some c)
      have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 e0 c hc_free_e0
      have hle := hopt c3 f2 hc3 hf2
      have hsome_e : (f e).isSome := by simp [hfe]
      have hw_ne_v0 : w ≠ v₀ := fun h => by
        have hv0_e : v₀ ∈ e.1 := he_eq ▸ (h ▸ mem_insert_of_mem (mem_singleton_self w))
        have hpos : 0 < ac L2 f v₀ := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hv0_e, hsome_e⟩⟩
        omega
      have hover_le : ∀ v : Pt, ov f2 v ≤ ov f v := fun v => by
        dsimp only [ov, f2, f1]
        rw [ac_setSome f1 e0 c hf1_e0 v, ac_setNone f e hsome_e v]
        by_cases hv0 : v = v₀
        · rw [hv0]
          have hv0_ne : v₀ ∉ e.1 := by rw [he_eq]; simp [hw_ne_v0.symm, (mem_filter.mp hu).2.1.symm]
          simp [e0, hv0_ne, hpd0, hac0]
        · by_cases hvu : v = u
          · rw [hvu]
            have hu_pos : 0 < ac L2 f u := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hue, hsome_e⟩⟩
            have hu_e0 : u ∈ e0.1 := mem_insert_of_mem (mem_singleton_self u)
            rw [if_pos hu_e0, if_pos hue]
            have hcancel : ac L2 f u - 1 + 1 = ac L2 f u := by omega
            rw [hcancel]
          · have hv_e0 : v ∉ e0.1 := by simp [e0, hv0, hvu]
            rw [if_neg hv_e0]
            by_cases hvw : v = w
            · rw [hvw]
              have hw_e : w ∈ e.1 := he_eq ▸ mem_insert_of_mem (mem_singleton_self w)
              rw [if_pos hw_e]
              by_cases h1 : pd L2 w = 7 ∧ ac L2 f w - 1 = 0
              · by_cases h2 : pd L2 w = 7 ∧ ac L2 f w = 0
                · simp [h1, h2]
                · exfalso
                  have hw_pos : 0 < ac L2 f w := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hw_e, hsome_e⟩⟩
                  exact hnc ⟨h1.1, by omega⟩
              · rw [if_neg h1]; split_ifs <;> omega
            · have hv_ne : v ∉ e.1 := by rw [he_eq]; simp [hvu, hvw]
              rw [if_neg hv_ne]
      have hv0_drop : ov f2 v₀ < ov f v₀ := by
        dsimp only [ov, f2, f1]
        rw [ac_setSome f1 e0 c hf1_e0 v₀, ac_setNone f e hsome_e v₀]
        have hv0_ne : v₀ ∉ e.1 := by rw [he_eq]; simp [hw_ne_v0.symm, (mem_filter.mp hu).2.1.symm]
        simp [e0, hv0_ne, hpd0, hac0]
      have hsum_lt : ∑ v : Pt, ov f2 v < ∑ v : Pt, ov f v :=
        sum_lt_sum (fun v _ => hover_le v) ⟨v₀, mem_univ _, hv0_drop⟩
      have habs_eq : absCount L2 f2 = absCount L2 f := by
        dsimp only [f2, f1]; rw [absCount_setSome f1 e0 c hf1_e0, absCount_setNone f e hsome_e]
        have hpos : 0 < absCount L2 f := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hsome_e⟩⟩
        omega
      linarith
    have hw_R : w ∈ R4 ∪ R5 := by
      have hw_univ : w ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ w
      rcases mem_union.mp hw_univ with h1 | hR5
      · rcases mem_union.mp h1 with h2 | hR4
        · rcases mem_union.mp h2 with hv0 | hN
          · exfalso; rw [mem_singleton.mp hv0] at hcrit_w; omega
          · exact absurd hcrit_w (hN_not_crit w hN)
        · exact mem_union_left R5 hR4
      · exact mem_union_right R4 hR5
    -- Second show usedCols u ∪ usedCols w = univ via 1-edge-recolor
    refine ⟨w, hwu, he_eq, hcrit_w, hw_R, fun d => ?_⟩
    by_contra hboth; push Not at hboth
    let f1 := Function.update f e (some d)
    have hf1 : ValidF K L2 c3 f1 := validF_setSome hf e d (fun x hx => by
      rw [he_eq] at hx; rcases mem_insert.mp hx with rfl | hx
      · exact hboth.1
      · exact (mem_singleton.mp hx) ▸ hboth.2)
    have hdc : d ≠ c := fun h => hboth.1 (h ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hue, hfe⟩))
    have hc_free_e0 : ∀ x ∈ e0.1, c ∉ usedCols K L2 c3 f1 x := fun x hx => by
      rcases mem_insert.mp hx with hxv | hx
      · rw [hxv, not_mem_usedCols_iff]
        refine ⟨(not_mem_usedCols_iff.mp hc_not0).1, fun e' hv0e' hfe' => ?_⟩
        by_cases he' : e' = e
        · subst he'; simp [f1] at hfe'; exact hdc hfe'
        · dsimp only [f1] at hfe'; rw [Function.update_of_ne he'] at hfe'
          exact (not_mem_usedCols_iff.mp hc_not0).2 e' hv0e' hfe'
      · rw [mem_singleton.mp hx, not_mem_usedCols_iff]
        refine ⟨fun A huA hA => disjoint_left.mp (hf.2 A e (hA ▸ hfe)) huA hue, fun e' hue' hfe' => ?_⟩
        by_cases he' : e' = e
        · subst he'; simp [f1] at hfe'; exact hdc hfe'
        · dsimp only [f1] at hfe'; rw [Function.update_of_ne he'] at hfe'
          exact disjoint_left.mp (hf.1 e' e he' c hfe' hfe) hue' hue
    have he0_ne_e : e0 ≠ e := fun h => by rw [h, hfe] at he0_none; simp at he0_none
    have hf1_e0 : f1 e0 = none := by dsimp only [f1]; rw [Function.update_of_ne he0_ne_e]; exact he0_none
    let f2 := Function.update f1 e0 (some c)
    have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 e0 c hc_free_e0
    have hle := hopt c3 f2 hc3 hf2
    have hsome_e : (f e).isSome := by simp [hfe]
    have hover_le : ∀ v : Pt, ov f2 v ≤ ov f v := fun v => by
      dsimp only [ov, f2, f1]
      rw [ac_setSome f1 e0 c hf1_e0 v, ac_recolorEdge f e d hsome_e v]
      by_cases hv_mem : v ∈ e0.1
      · rw [if_pos hv_mem, if_neg (by omega : ¬(pd L2 v = 7 ∧ ac L2 f v + 1 = 0))]; split_ifs <;> omega
      · rw [if_neg hv_mem]
    have hv0_drop : ov f2 v₀ < ov f v₀ := by
      dsimp only [ov, f2, f1]
      rw [ac_setSome f1 e0 c hf1_e0 v₀, ac_recolorEdge f e d hsome_e v₀]
      simp [e0, hpd0, hac0]
    have hsum_lt : ∑ v : Pt, ov f2 v < ∑ v : Pt, ov f v :=
      sum_lt_sum (fun v _ => hover_le v) ⟨v₀, mem_univ _, hv0_drop⟩
    have habs_eq : absCount L2 f2 = absCount L2 f + 1 := by
      dsimp only [f2, f1]; rw [absCount_setSome f1 e0 c hf1_e0, absCount_recolorEdge f e d hsome_e]
    linarith
  -- Every F0-triple intersects N, and by triple-recoloring intersects V4 and V5!
  let KF : Spc := K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ ∈ F0
  have hKF_hits_N : ∀ T ∈ KF, (T ∩ N).Nonempty := fun T hT => by
    obtain ⟨hTK, _, hcT⟩ := mem_filter.mp hT
    have hv0_notT : v₀ ∉ T := fun hv0 => by
      have hc : c3 ⟨T, hTK⟩ ∈ usedCols K L2 c3 f v₀ := mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, hv0, rfl⟩)
      rw [hused0] at hc; exact (mem_sdiff.mp hcT).2 hc
    have hR4_le1 : (T ∩ R4).card ≤ 1 := by
      have hne : T ≠ T4 := fun h => hv0_notT (h ▸ hT4_mem.2)
      exact (card_le_card (inter_subset_inter_left (erase_subset v₀ T4))).trans (hKlin T hTK T4 hT4_mem.1 hne)
    have hR5_le1 : (T ∩ R5).card ≤ 1 := by
      have hne : T ≠ T5 := fun h => hv0_notT (h ▸ hT5_mem.2)
      exact (card_le_card (inter_subset_inter_left (erase_subset v₀ T5))).trans (hKlin T hTK T5 hT5_mem.1 hne)
    have hsub : T ⊆ (T ∩ N) ∪ (T ∩ R4) ∪ (T ∩ R5) := fun x hx => by
      have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
      rcases mem_union.mp hxu with h1 | h5
      · rcases mem_union.mp h1 with h2 | h4
        · rcases mem_union.mp h2 with hv | hN
          · exact absurd (mem_singleton.mp hv ▸ hx) hv0_notT
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, hN⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, h4⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, h5⟩)
    have h3 : 3 ≤ (T ∩ N).card + (T ∩ R4).card + (T ∩ R5).card := by
      calc 3 = T.card := (hK3 T hTK).symm
        _ ≤ ((T ∩ N) ∪ (T ∩ R4) ∪ (T ∩ R5)).card := card_le_card hsub
        _ ≤ ((T ∩ N) ∪ (T ∩ R4)).card + (T ∩ R5).card := card_union_le _ _
        _ ≤ (T ∩ N).card + (T ∩ R4).card + (T ∩ R5).card := Nat.add_le_add_right (card_union_le _ _) _
    exact card_pos.mp (by omega)
  have hKF_hits_col : ∀ d : Fin 6, ∀ T ∈ KF, ∃ x ∈ T, d ∈ usedCols K L2 c3 f x := by
    intro d T hT
    obtain ⟨hTK, _, hcT⟩ := mem_filter.mp hT
    by_contra hfree; push Not at hfree
    obtain ⟨u, hu⟩ := hKF_hits_N T hT
    have huT := (mem_inter.mp hu).1; have huN := (mem_inter.mp hu).2
    let A₀ : ↑K := ⟨T, hTK⟩
    have hd_ne : d ≠ c3 A₀ := fun h => hfree u huT (h ▸ mem_usedCols_iff.mpr (Or.inl ⟨A₀, huT, rfl⟩))
    obtain ⟨hc3', hf'⟩ := valid_recolorTriple hc3 hf A₀ d hfree
    let c3' := Function.update c3 A₀ d
    let e0 : ↑L2 := ⟨{v₀, u}, (mem_filter.mp huN).2.2⟩
    have he0_none : f e0 = none := by
      by_contra hne
      have hpos : 0 < ac L2 f v₀ := card_pos.mpr ⟨e0, mem_filter.mpr
        ⟨mem_univ _, mem_insert_self v₀ {u}, Option.isSome_iff_ne_none.mpr hne⟩⟩
      omega
    have hc_not0 : c3 A₀ ∉ usedCols K L2 c3' f v₀ := by
      rw [not_mem_usedCols_iff]
      refine ⟨fun A hvA hA => ?_, fun e hve hfe => ?_⟩
      · by_cases hAA : A = A₀
        · subst hAA; simp [c3', hd_ne] at hA
        · dsimp only [c3'] at hA; rw [Function.update_of_ne hAA] at hA
          have hmem : c3 A₀ ∈ usedCols K L2 c3 f v₀ := mem_usedCols_iff.mpr (Or.inl ⟨A, hvA, hA⟩)
          rw [hused0] at hmem; exact (mem_sdiff.mp hcT).2 hmem
      · have hpos : 0 < ac L2 f v₀ := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hve, by simp [hfe]⟩⟩
        omega
    have hc_free_e0 : ∀ x ∈ e0.1, c3 A₀ ∉ usedCols K L2 c3' f x := fun x hx => by
      rcases mem_insert.mp hx with hxv | hx
      · rw [hxv]; exact hc_not0
      · rw [mem_singleton.mp hx]; exact not_mem_usedCols_recolorTriple_self hc3 hf A₀ d hd_ne u huT
    let f' := Function.update f e0 (some (c3 A₀))
    have hle := hopt c3' f' hc3' (validF_setSome hf' e0 (c3 A₀) hc_free_e0)
    have hover_le : ∀ v : Pt, ov f' v ≤ ov f v := fun v => by
      dsimp only [ov, f']; rw [ac_setSome f e0 (c3 A₀) he0_none v]
      by_cases hv_mem : v ∈ e0.1
      · rw [if_pos hv_mem, if_neg (by omega : ¬(pd L2 v = 7 ∧ ac L2 f v + 1 = 0))]; split_ifs <;> omega
      · rw [if_neg hv_mem]
    have hv0_drop : ov f' v₀ < ov f v₀ := by
      dsimp only [ov, f']; rw [ac_setSome f e0 (c3 A₀) he0_none v₀]
      simp [e0, hpd0, hac0]
    have hsum_lt : ∑ v : Pt, ov f' v < ∑ v : Pt, ov f v :=
      sum_lt_sum (fun v _ => hover_le v) ⟨v₀, mem_univ _, hv0_drop⟩
    have habs_eq : absCount L2 f' = absCount L2 f + 1 := absCount_setSome f e0 (c3 A₀) he0_none
    linarith
  -- Now set up the exact per-vertex integer quantities for Phase 1 Farkas!
  let tdF (v : Pt) : ℤ := ((tCols K c3 v) ∩ F0).card
  let pF (v : Pt) : ℤ := ((pCols L2 f v) ∩ F0).card
  let t4 (v : Pt) : ℤ := if c4 ∈ tCols K c3 v then 1 else 0
  let a4 (v : Pt) : ℤ := if c4 ∈ pCols L2 f v then 1 else 0
  let t5 (v : Pt) : ℤ := if c5 ∈ tCols K c3 v then 1 else 0
  let a5 (v : Pt) : ℤ := if c5 ∈ pCols L2 f v then 1 else 0
  let in4 (v : Pt) : ℤ := t4 v + a4 v
  let in5 (v : Pt) : ℤ := t5 v + a5 v
  let rcF (v : Pt) : ℤ := if crit v ∧ ∃ c ∈ F0, c ∈ pCols L2 f v then 1 else 0
  let rc4 (v : Pt) : ℤ := if crit v ∧ c4 ∈ pCols L2 f v then 1 else 0
  let rc5 (v : Pt) : ℤ := if crit v ∧ c5 ∈ pCols L2 f v then 1 else 0
  let o4 (v : Pt) : ℤ := if tdF v = 4 ∧ t4 v = 1 then 2 else 0
  let o5 (v : Pt) : ℤ := if tdF v = 4 ∧ t5 v = 1 then 2 else 0
  -- Basic per-vertex properties
  have htd_split : ∀ v : Pt, (td K v : ℤ) = tdF v + t4 v + t5 v := fun v => by
    rw [← card_tCols hc3 v]
    have h1 : tCols K c3 v = (tCols K c3 v ∩ F0) ∪ (tCols K c3 v ∩ {c4, c5}) := by
      ext c; simp [F0]; tauto
    have hd1 : Disjoint (tCols K c3 v ∩ F0) (tCols K c3 v ∩ {c4, c5}) := by
      rw [disjoint_left]; intro c h1 h2; exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have h2 : (tCols K c3 v ∩ {c4, c5}).card =
        (if c4 ∈ tCols K c3 v then 1 else 0) + (if c5 ∈ tCols K c3 v then 1 else 0) := by
      have : tCols K c3 v ∩ {c4, c5} = (if c4 ∈ tCols K c3 v then {c4} else ∅) ∪
          (if c5 ∈ tCols K c3 v then {c5} else ∅) := by
        by_cases h4 : c4 ∈ tCols K c3 v <;> by_cases h5 : c5 ∈ tCols K c3 v <;>
          (ext c; simp [h4, h5]; try tauto)
      rw [this, card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [hc45]
    dsimp only [tdF, t4, t5]
    have hcard : (tCols K c3 v).card = (tCols K c3 v ∩ F0).card + (tCols K c3 v ∩ {c4, c5}).card := by
      conv_lhs => rw [h1]; exact card_union_of_disjoint hd1
    rw [hcard, h2]; push_cast; split_ifs <;> omega
  have hac_split : ∀ v : Pt, (ac L2 f v : ℤ) = pF v + a4 v + a5 v := fun v => by
    rw [← card_pCols hf v]
    have h1 : pCols L2 f v = (pCols L2 f v ∩ F0) ∪ (pCols L2 f v ∩ {c4, c5}) := by
      ext c; simp [F0]; tauto
    have hd1 : Disjoint (pCols L2 f v ∩ F0) (pCols L2 f v ∩ {c4, c5}) := by
      rw [disjoint_left]; intro c h1 h2; exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have h2 : (pCols L2 f v ∩ {c4, c5}).card =
        (if c4 ∈ pCols L2 f v then 1 else 0) + (if c5 ∈ pCols L2 f v then 1 else 0) := by
      have : pCols L2 f v ∩ {c4, c5} = (if c4 ∈ pCols L2 f v then {c4} else ∅) ∪
          (if c5 ∈ pCols L2 f v then {c5} else ∅) := by
        by_cases h4 : c4 ∈ pCols L2 f v <;> by_cases h5 : c5 ∈ pCols L2 f v <;>
          (ext c; simp [h4, h5]; try tauto)
      rw [this, card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [hc45]
    dsimp only [pF, a4, a5]
    have hcard : (pCols L2 f v).card = (pCols L2 f v ∩ F0).card + (pCols L2 f v ∩ {c4, c5}).card := by
      conv_lhs => rw [h1]; exact card_union_of_disjoint hd1
    rw [hcard, h2]; push_cast; split_ifs <;> omega
  have hin4_le1 : ∀ v : Pt, in4 v ≤ 1 := fun v => by
    dsimp only [in4, t4, a4]
    split_ifs with h1 h2
    · exfalso; exact disjoint_left.mp (disjoint_tCols_pCols hf v) h1 h2
    · omega
    · omega
    · omega
  have hin5_le1 : ∀ v : Pt, in5 v ≤ 1 := fun v => by
    dsimp only [in5, t5, a5]
    split_ifs with h1 h2
    · exfalso; exact disjoint_left.mp (disjoint_tCols_pCols hf v) h1 h2
    · omega
    · omega
    · omega
  have hin4_iff : ∀ v : Pt, in4 v = 1 ↔ c4 ∈ usedCols K L2 c3 f v := fun v => by
    dsimp only [in4, t4, a4, usedCols]; rw [mem_union]
    by_cases h1 : c4 ∈ tCols K c3 v <;> by_cases h2 : c4 ∈ pCols L2 f v
    · exfalso; exact disjoint_left.mp (disjoint_tCols_pCols hf v) h1 h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hin5_iff : ∀ v : Pt, in5 v = 1 ↔ c5 ∈ usedCols K L2 c3 f v := fun v => by
    dsimp only [in5, t5, a5, usedCols]; rw [mem_union]
    by_cases h1 : c5 ∈ tCols K c3 v <;> by_cases h2 : c5 ∈ pCols L2 f v
    · exfalso; exact disjoint_left.mp (disjoint_tCols_pCols hf v) h1 h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hN_tdF_pF : ∀ u ∈ N, tdF u + pF u = 4 := fun u hu => by
    have hsub : F0 = (tCols K c3 u ∩ F0) ∪ (pCols L2 f u ∩ F0) := by
      ext c; simp only [mem_union, mem_inter]
      constructor
      · intro hc
        rcases mem_union.mp (hN_F0 u hu hc) with h | h
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
      · rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;> exact hc
    have hd : Disjoint (tCols K c3 u ∩ F0) (pCols L2 f u ∩ F0) :=
      (disjoint_tCols_pCols hf u).mono inter_subset_left inter_subset_left
    have hcard := congrArg card hsub
    rw [hF0_card, card_union_of_disjoint hd] at hcard
    dsimp only [tdF, pF]; omega
  have hN_budget : ∀ u ∈ N, 2 * (td K u : ℤ) + (ac L2 f u : ℤ) + 1 ≤ 11 := fun u hu => by
    have hb := hbudget u
    have h1 : ac L2 f u + 1 ≤ pd L2 u := by
      let e0 : ↑L2 := ⟨{v₀, u}, (mem_filter.mp hu).2.2⟩
      have he0_none : f e0 = none := by
        by_contra hne
        have hpos : 0 < ac L2 f v₀ := card_pos.mpr ⟨e0, mem_filter.mpr
          ⟨mem_univ _, mem_insert_self v₀ {u}, Option.isSome_iff_ne_none.mpr hne⟩⟩
        omega
      have hsub : insert e0 (univ.filter fun e : ↑L2 => u ∈ e.1 ∧ (f e).isSome) ⊆
          univ.filter fun e : ↑L2 => u ∈ e.1 := by
        intro e he; rcases mem_insert.mp he with rfl | he
        · exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self u)⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (by simp [he0_none])] at hcard
      have hpd_eq : (univ.filter fun e : ↑L2 => u ∈ e.1).card = pd L2 u := by
        unfold pd
        refine card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
      rw [hpd_eq] at hcard; exact hcard
    omega
  -- R4 has t4 = 1, a4 = 0; R5 has t5 = 1, a5 = 0
  have hR4_t4 : ∀ r ∈ R4, t4 r = 1 ∧ a4 r = 0 := fun r hr => by
    have h4 : c4 ∈ tCols K c3 r := mem_tCols_iff.mpr ⟨A4, (mem_erase.mp hr).2, rfl⟩
    have ha : c4 ∉ pCols L2 f r := fun h => disjoint_left.mp (disjoint_tCols_pCols hf r) h4 h
    simp [t4, a4, h4, ha]
  have hR5_t5 : ∀ r ∈ R5, t5 r = 1 ∧ a5 r = 0 := fun r hr => by
    have h5 : c5 ∈ tCols K c3 r := mem_tCols_iff.mpr ⟨A5, (mem_erase.mp hr).2, rfl⟩
    have ha : c5 ∉ pCols L2 f r := fun h => disjoint_left.mp (disjoint_tCols_pCols hf r) h5 h
    simp [t5, a5, h5, ha]
  -- Global counts
  let mF : ℤ := KF.card
  let K4 : Spc := (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c4).erase T4
  let K5 : Spc := (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c5).erase T5
  let m4m1 : ℤ := K4.card
  let m5m1 : ℤ := K5.card
  let e4 : ℤ := (univ.filter fun e : ↑L2 => f e = some c4).card
  let e5 : ℤ := (univ.filter fun e : ↑L2 => f e = some c5).card
  let PN : ℤ := ∑ u ∈ N, pF u
  -- 1. K <= 15 => mF + m4m1 + m5m1 <= 13
  have hK_le15 : mF + m4m1 + m5m1 ≤ 13 := by
    have hT4_in : T4 ∈ K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c4 :=
      mem_filter.mpr ⟨hT4_mem.1, hT4_mem.1, rfl⟩
    have hT5_in : T5 ∈ K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c5 :=
      mem_filter.mpr ⟨hT5_mem.1, hT5_mem.1, rfl⟩
    have h1 : K = KF ∪ (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c4) ∪
        (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c5) := by
      ext a; simp only [KF, mem_union, mem_filter, F0, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro ha
        by_cases h4 : c3 ⟨a, ha⟩ = c4
        · exact Or.inl (Or.inr ⟨ha, ha, h4⟩)
        · by_cases h5 : c3 ⟨a, ha⟩ = c5
          · exact Or.inr ⟨ha, ha, h5⟩
          · exact Or.inl (Or.inl ⟨ha, ha, by push Not; exact ⟨h4, h5⟩⟩)
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    have hd1 : Disjoint KF (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c4) := by
      rw [disjoint_left]; intro a ha1 ha2
      obtain ⟨_, _, hF⟩ := mem_filter.mp ha1; obtain ⟨_, _, h4⟩ := mem_filter.mp ha2
      exact (mem_sdiff.mp hF).2 (by rw [h4]; exact mem_insert_self c4 {c5})
    have hd2 : Disjoint (KF ∪ K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c4)
        (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c5) := by
      rw [disjoint_left]; intro a ha1 ha2
      obtain ⟨_, _, h5⟩ := mem_filter.mp ha2
      rcases mem_union.mp ha1 with h1 | h2
      · obtain ⟨_, _, hF⟩ := mem_filter.mp h1
        exact (mem_sdiff.mp hF).2 (by rw [h5]; exact mem_insert_of_mem (mem_singleton_self c5))
      · obtain ⟨_, _, h4⟩ := mem_filter.mp h2; exact hc45 (h4.symm.trans h5)
    have hcard := congrArg card h1
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hcard
    have hc4 : (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c4).card = K4.card + 1 := by
      dsimp only [K4]; have := card_erase_add_one hT4_in; omega
    have hc5 : (K.filter fun a => ∃ h : a ∈ K, c3 ⟨a, h⟩ = c5).card = K5.card + 1 := by
      dsimp only [K5]; have := card_erase_add_one hT5_in; omega
    dsimp only [mF, m4m1, m5m1]; omega
  -- 2. tdF sum = 3 * mF
  have htdF_eq_KF : ∀ v : Pt, tdF v = ((KF.filter fun a => v ∈ a).card : ℤ) := fun v => by
    dsimp only [tdF]; congr 1
    refine (card_bij (fun (a : Blk) (ha : a ∈ KF.filter fun a => v ∈ a) =>
      c3 ⟨a, (mem_filter.mp (mem_filter.mp ha).1).1⟩) ?_ ?_ ?_).symm
    · intro a ha
      obtain ⟨haKF, hva⟩ := mem_filter.mp ha
      obtain ⟨haK, _, hcF⟩ := mem_filter.mp haKF
      exact mem_inter.mpr ⟨mem_tCols_iff.mpr ⟨⟨a, haK⟩, hva, rfl⟩, hcF⟩
    · intro a1 h1 a2 h2 heq
      by_contra hne
      have h1K := (mem_filter.mp (mem_filter.mp h1).1).1
      have h2K := (mem_filter.mp (mem_filter.mp h2).1).1
      exact hc3 ⟨a1, h1K⟩ ⟨a2, h2K⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
    · intro c hc
      obtain ⟨hct, hcF⟩ := mem_inter.mp hc
      obtain ⟨A, hvA, rfl⟩ := mem_tCols_iff.mp hct
      exact ⟨A.1, mem_filter.mpr ⟨mem_filter.mpr ⟨A.2, A.2, hcF⟩, hvA⟩, rfl⟩
  have htdF_v0 : tdF v₀ = 0 := by
    dsimp only [tdF]
    have h0 : tCols K c3 v₀ ∩ F0 = ∅ := by
      ext c; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hct hcF
      have : c ∈ usedCols K L2 c3 f v₀ := mem_union_left _ hct
      rw [hused0] at this; exact (mem_sdiff.mp hcF).2 this
    rw [h0, card_empty]; rfl
  have hsum_tdF : (∑ u ∈ N, tdF u) + (∑ r ∈ R4, tdF r) + (∑ r ∈ R5, tdF r) = 3 * mF := by
    have hall : ∑ v : Pt, (KF.filter fun a => v ∈ a).card = 3 * KF.card := by
      calc ∑ v : Pt, (KF.filter fun a => v ∈ a).card
          = ∑ v : Pt, ∑ a ∈ KF, if v ∈ a then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ a ∈ KF, ∑ v : Pt, if v ∈ a then 1 else 0 := sum_comm
        _ = ∑ a ∈ KF, a.card := sum_congr rfl fun a _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ a ∈ KF, 3 := sum_congr rfl fun a ha => hK3 a (mem_filter.mp ha).1
        _ = 3 * KF.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsplit : ∑ v : Pt, tdF v = tdF v₀ + (∑ u ∈ N, tdF u) + (∑ r ∈ R4, tdF r) + (∑ r ∈ R5, tdF r) := by
      have d1 : Disjoint ({v₀} : Finset Pt) N := disjoint_singleton_left.mpr hv0_notN
      have d2 : Disjoint ({v₀} ∪ N) R4 := disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR4, hN_R4_disj⟩
      have d3 : Disjoint ({v₀} ∪ N ∪ R4) R5 :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR5, hN_R5_disj⟩, hR4_R5_disj⟩
      calc ∑ v : Pt, tdF v = ∑ v ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5, tdF v := by rw [hpart_univ]
        _ = tdF v₀ + (∑ u ∈ N, tdF u) + (∑ r ∈ R4, tdF r) + (∑ r ∈ R5, tdF r) := by
            rw [sum_union d3, sum_union d2, sum_union d1, sum_singleton]
    have hsum_z : ∑ v : Pt, tdF v = 3 * mF := by
      calc ∑ v : Pt, tdF v = ∑ v : Pt, ((KF.filter fun a => v ∈ a).card : ℤ) := sum_congr rfl fun v _ => htdF_eq_KF v
        _ = ((∑ v : Pt, (KF.filter fun a => v ∈ a).card : ℕ) : ℤ) := by push_cast; rfl
        _ = 3 * mF := by rw [hall]; dsimp only [mF]; push_cast; ring
    linarith [htdF_v0]
  -- 3. t4 sum ov N ∪ R5 = 3 * m4m1, t5 sum ov N ∪ R4 = 3 * m5m1
  have ht4_eq_K4 : ∀ v ∈ N ∪ R5, t4 v = ((K4.filter fun a => v ∈ a).card : ℤ) := fun v hv => by
    have hv_notT4 : v ∉ T4 := fun h => by
      rcases mem_union.mp hv with hN | hR5
      · exact disjoint_left.mp hN_R4_disj hN (mem_erase.mpr ⟨(mem_filter.mp hN).2.1, h⟩)
      · exact disjoint_left.mp hR4_R5_disj (mem_erase.mpr ⟨(mem_erase.mp hR5).1, h⟩) hR5
    dsimp only [t4]
    split_ifs with h
    · obtain ⟨A, hvA, hA4⟩ := mem_tCols_iff.mp h
      have hA_K4 : A.1 ∈ K4.filter fun a => v ∈ a := mem_filter.mpr
        ⟨mem_erase.mpr ⟨fun heq => hv_notT4 (heq ▸ hvA), mem_filter.mpr ⟨A.2, A.2, hA4⟩⟩, hvA⟩
      have hsub : K4.filter (fun a => v ∈ a) = {A.1} := by
        ext a; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨haK4, hva⟩
          obtain ⟨_, haF⟩ := mem_erase.mp haK4; obtain ⟨haK, _, ha4⟩ := mem_filter.mp haF
          by_contra hne
          exact hc3 ⟨a, haK⟩ A (fun h' => hne (congrArg Subtype.val h'))
            ⟨v, mem_inter.mpr ⟨hva, hvA⟩⟩ (ha4.trans hA4.symm)
        · rintro rfl; exact mem_filter.mp hA_K4
      rw [hsub, card_singleton]; rfl
    · have hemp : K4.filter (fun a => v ∈ a) = ∅ := by
        ext a; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro haK4 hva
        obtain ⟨_, haF⟩ := mem_erase.mp haK4
        obtain ⟨haK, _, ha4⟩ := mem_filter.mp haF
        exact h (mem_tCols_iff.mpr ⟨⟨a, haK⟩, hva, ha4⟩)
      rw [hemp, card_empty]; rfl
  have hsum_t4 : (∑ u ∈ N, t4 u) + (∑ r ∈ R5, t4 r) = 3 * m4m1 := by
    have hK4_sub : ∀ a ∈ K4, a ⊆ N ∪ R5 := fun a ha x hx => by
      obtain ⟨hne, haF⟩ := mem_erase.mp ha
      obtain ⟨haK, _, ha4⟩ := mem_filter.mp haF
      have hx_notT4 : x ∉ T4 := fun hxT4 =>
        hc3 ⟨a, haK⟩ A4 (fun h => hne (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hx, hxT4⟩⟩ ha4
      have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
      rcases mem_union.mp hxu with h1 | hR5
      · rcases mem_union.mp h1 with h2 | hR4
        · rcases mem_union.mp h2 with hv0 | hN
          · exact absurd (mem_singleton.mp hv0 ▸ hT4_mem.2) hx_notT4
          · exact mem_union_left _ hN
        · exact absurd (mem_erase.mp hR4).2 hx_notT4
      · exact mem_union_right _ hR5
    have hall : ∑ v ∈ N ∪ R5, (K4.filter fun a => v ∈ a).card = 3 * K4.card := by
      calc ∑ v ∈ N ∪ R5, (K4.filter fun a => v ∈ a).card
          = ∑ v ∈ N ∪ R5, ∑ a ∈ K4, if v ∈ a then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ a ∈ K4, ∑ v ∈ N ∪ R5, if v ∈ a then 1 else 0 := sum_comm
        _ = ∑ a ∈ K4, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hK4_sub a ha)]
        _ = ∑ a ∈ K4, 3 := sum_congr rfl fun a ha => hK3 a (mem_filter.mp (mem_erase.mp ha).2).1
        _ = 3 * K4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← sum_union hN_R5_disj]
    calc ∑ v ∈ N ∪ R5, t4 v = ∑ v ∈ N ∪ R5, ((K4.filter fun a => v ∈ a).card : ℤ) := sum_congr rfl ht4_eq_K4
      _ = ((∑ v ∈ N ∪ R5, (K4.filter fun a => v ∈ a).card : ℕ) : ℤ) := by push_cast; rfl
      _ = 3 * m4m1 := by rw [hall]; dsimp only [m4m1]; push_cast; ring
  have ht5_eq_K5 : ∀ v ∈ N ∪ R4, t5 v = ((K5.filter fun a => v ∈ a).card : ℤ) := fun v hv => by
    have hv_notT5 : v ∉ T5 := fun h => by
      rcases mem_union.mp hv with hN | hR4
      · exact disjoint_left.mp hN_R5_disj hN (mem_erase.mpr ⟨(mem_filter.mp hN).2.1, h⟩)
      · exact disjoint_left.mp hR4_R5_disj hR4 (mem_erase.mpr ⟨(mem_erase.mp hR4).1, h⟩)
    dsimp only [t5]
    split_ifs with h
    · obtain ⟨A, hvA, hA5⟩ := mem_tCols_iff.mp h
      have hA_K5 : A.1 ∈ K5.filter fun a => v ∈ a := mem_filter.mpr
        ⟨mem_erase.mpr ⟨fun heq => hv_notT5 (heq ▸ hvA), mem_filter.mpr ⟨A.2, A.2, hA5⟩⟩, hvA⟩
      have hsub : K5.filter (fun a => v ∈ a) = {A.1} := by
        ext a; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨haK5, hva⟩
          obtain ⟨_, haF⟩ := mem_erase.mp haK5; obtain ⟨haK, _, ha5⟩ := mem_filter.mp haF
          by_contra hne
          exact hc3 ⟨a, haK⟩ A (fun h' => hne (congrArg Subtype.val h'))
            ⟨v, mem_inter.mpr ⟨hva, hvA⟩⟩ (ha5.trans hA5.symm)
        · rintro rfl; exact mem_filter.mp hA_K5
      rw [hsub, card_singleton]; rfl
    · have hemp : K5.filter (fun a => v ∈ a) = ∅ := by
        ext a; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro haK5 hva
        obtain ⟨_, haF⟩ := mem_erase.mp haK5
        obtain ⟨haK, _, ha5⟩ := mem_filter.mp haF
        exact h (mem_tCols_iff.mpr ⟨⟨a, haK⟩, hva, ha5⟩)
      rw [hemp, card_empty]; rfl
  have hsum_t5 : (∑ u ∈ N, t5 u) + (∑ r ∈ R4, t5 r) = 3 * m5m1 := by
    have hK5_sub : ∀ a ∈ K5, a ⊆ N ∪ R4 := fun a ha x hx => by
      obtain ⟨hne, haF⟩ := mem_erase.mp ha
      obtain ⟨haK, _, ha5⟩ := mem_filter.mp haF
      have hx_notT5 : x ∉ T5 := fun hxT5 =>
        hc3 ⟨a, haK⟩ A5 (fun h => hne (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hx, hxT5⟩⟩ ha5
      have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
      rcases mem_union.mp hxu with h1 | hR5
      · rcases mem_union.mp h1 with h2 | hR4
        · rcases mem_union.mp h2 with hv0 | hN
          · exact absurd (mem_singleton.mp hv0 ▸ hT5_mem.2) hx_notT5
          · exact mem_union_left _ hN
        · exact mem_union_right _ hR4
      · exact absurd (mem_erase.mp hR5).2 hx_notT5
    have hall : ∑ v ∈ N ∪ R4, (K5.filter fun a => v ∈ a).card = 3 * K5.card := by
      calc ∑ v ∈ N ∪ R4, (K5.filter fun a => v ∈ a).card
          = ∑ v ∈ N ∪ R4, ∑ a ∈ K5, if v ∈ a then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ a ∈ K5, ∑ v ∈ N ∪ R4, if v ∈ a then 1 else 0 := sum_comm
        _ = ∑ a ∈ K5, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hK5_sub a ha)]
        _ = ∑ a ∈ K5, 3 := sum_congr rfl fun a ha => hK3 a (mem_filter.mp (mem_erase.mp ha).2).1
        _ = 3 * K5.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← sum_union hN_R4_disj]
    calc ∑ v ∈ N ∪ R4, t5 v = ∑ v ∈ N ∪ R4, ((K5.filter fun a => v ∈ a).card : ℤ) := sum_congr rfl ht5_eq_K5
      _ = ((∑ v ∈ N ∪ R4, (K5.filter fun a => v ∈ a).card : ℕ) : ℤ) := by push_cast; rfl
      _ = 3 * m5m1 := by rw [hall]; dsimp only [m5m1]; push_cast; ring
  -- 4. Linearity on R4, R5: t5_R4 <= m5m1 and t4_R5 <= m4m1
  have ht5_R4_le : ∑ r ∈ R4, t5 r ≤ m5m1 := by
    have h1 : ∑ r ∈ R4, (K5.filter fun a => r ∈ a).card ≤ K5.card := by
      calc ∑ r ∈ R4, (K5.filter fun a => r ∈ a).card
          = ∑ r ∈ R4, ∑ a ∈ K5, if r ∈ a then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ a ∈ K5, ∑ r ∈ R4, if r ∈ a then 1 else 0 := sum_comm
        _ = ∑ a ∈ K5, (a ∩ R4).card := sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext r; simp [and_comm]
        _ ≤ ∑ a ∈ K5, 1 := sum_le_sum fun a ha => by
            have haK := (mem_filter.mp (mem_erase.mp ha).2).1
            have hne : a ≠ T4 := fun h => by
              have h5 := (mem_filter.mp (mem_erase.mp ha).2).2.2
              subst h; exact hc45 h5
            exact (card_le_card (inter_subset_inter_left (erase_subset v₀ T4))).trans (hKlin a haK T4 hT4_mem.1 hne)
        _ = K5.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ r ∈ R4, t5 r = ((∑ r ∈ R4, (K5.filter fun a => r ∈ a).card : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun r hr => ht5_eq_K5 r (mem_union_right N hr)
    rw [h2]; exact Int.ofNat_le.mpr h1
  have ht4_R5_le : ∑ r ∈ R5, t4 r ≤ m4m1 := by
    have h1 : ∑ r ∈ R5, (K4.filter fun a => r ∈ a).card ≤ K4.card := by
      calc ∑ r ∈ R5, (K4.filter fun a => r ∈ a).card
          = ∑ r ∈ R5, ∑ a ∈ K4, if r ∈ a then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ a ∈ K4, ∑ r ∈ R5, if r ∈ a then 1 else 0 := sum_comm
        _ = ∑ a ∈ K4, (a ∩ R5).card := sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext r; simp [and_comm]
        _ ≤ ∑ a ∈ K4, 1 := sum_le_sum fun a ha => by
            have haK := (mem_filter.mp (mem_erase.mp ha).2).1
            have hne : a ≠ T5 := fun h => by
              have h4 := (mem_filter.mp (mem_erase.mp ha).2).2.2
              subst h; exact hc45 h4.symm
            exact (card_le_card (inter_subset_inter_left (erase_subset v₀ T5))).trans (hKlin a haK T5 hT5_mem.1 hne)
        _ = K4.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ r ∈ R5, t4 r = ((∑ r ∈ R5, (K4.filter fun a => r ∈ a).card : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun r hr => ht4_eq_K4 r (mem_union_right N hr)
    rw [h2]; exact Int.ofNat_le.mpr h1
  -- 5. Absorbed edges: a4 sum = 2*e4, a5 sum = 2*e5, e4 <= rc4, e5 <= rc5
  have hsum_a4 : (∑ u ∈ N, a4 u) + (∑ r ∈ R5, a4 r) = 2 * e4 := by
    let E4 := univ.filter fun e : ↑L2 => f e = some c4
    have ha4_cnt : ∀ v : Pt, a4 v = ((E4.filter fun e => v ∈ e.1).card : ℤ) := fun v => by
      dsimp only [a4]
      split_ifs with h
      · obtain ⟨e, hv, hfe⟩ := mem_pCols_iff.mp h
        have hsub : E4.filter (fun e' => v ∈ e'.1) = {e} := by
          ext e'; simp only [E4, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hfe', hve'⟩; by_contra hne
            exact disjoint_left.mp (hf.1 e' e hne c4 hfe' hfe) hve' hv
          · rintro rfl; exact ⟨hfe, hv⟩
        rw [hsub, card_singleton]; rfl
      · have hemp : E4.filter (fun e' => v ∈ e'.1) = ∅ := by
          ext e'; simp only [E4, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro hfe' hve'; exact h (mem_pCols_iff.mpr ⟨e', hve', hfe'⟩)
        rw [hemp, card_empty]; rfl
    have hE4_sub : ∀ e ∈ E4, e.1 ⊆ N ∪ R5 := fun e he x hx => by
      have hfe := (mem_filter.mp he).2
      have hx_notT4 : x ∉ T4 := fun hxT4 => disjoint_left.mp (hf.2 A4 e hfe) hxT4 hx
      have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
      rcases mem_union.mp hxu with h1 | hR5
      · rcases mem_union.mp h1 with h2 | hR4
        · rcases mem_union.mp h2 with hv0 | hN
          · exact absurd (mem_singleton.mp hv0 ▸ hT4_mem.2) hx_notT4
          · exact mem_union_left _ hN
        · exact absurd (mem_erase.mp hR4).2 hx_notT4
      · exact mem_union_right _ hR5
    have hall : ∑ v ∈ N ∪ R5, (E4.filter fun e => v ∈ e.1).card = 2 * E4.card := by
      calc ∑ v ∈ N ∪ R5, (E4.filter fun e => v ∈ e.1).card
          = ∑ v ∈ N ∪ R5, ∑ e ∈ E4, if v ∈ e.1 then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ e ∈ E4, ∑ v ∈ N ∪ R5, if v ∈ e.1 then 1 else 0 := sum_comm
        _ = ∑ e ∈ E4, e.1.card := sum_congr rfl fun e he => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hE4_sub e he)]
        _ = ∑ e ∈ E4, 2 := sum_congr rfl fun e _ => h2L2 e.1 e.2
        _ = 2 * E4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← sum_union hN_R5_disj]
    calc ∑ v ∈ N ∪ R5, a4 v = ∑ v ∈ N ∪ R5, ((E4.filter fun e => v ∈ e.1).card : ℤ) :=
          sum_congr rfl fun v _ => ha4_cnt v
      _ = ((∑ v ∈ N ∪ R5, (E4.filter fun e => v ∈ e.1).card : ℕ) : ℤ) := by push_cast; rfl
      _ = 2 * e4 := by rw [hall]; dsimp only [e4, E4]; push_cast; ring
  have hsum_a5 : (∑ u ∈ N, a5 u) + (∑ r ∈ R4, a5 r) = 2 * e5 := by
    let E5 := univ.filter fun e : ↑L2 => f e = some c5
    have ha5_cnt : ∀ v : Pt, a5 v = ((E5.filter fun e => v ∈ e.1).card : ℤ) := fun v => by
      dsimp only [a5]
      split_ifs with h
      · obtain ⟨e, hv, hfe⟩ := mem_pCols_iff.mp h
        have hsub : E5.filter (fun e' => v ∈ e'.1) = {e} := by
          ext e'; simp only [E5, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hfe', hve'⟩; by_contra hne
            exact disjoint_left.mp (hf.1 e' e hne c5 hfe' hfe) hve' hv
          · rintro rfl; exact ⟨hfe, hv⟩
        rw [hsub, card_singleton]; rfl
      · have hemp : E5.filter (fun e' => v ∈ e'.1) = ∅ := by
          ext e'; simp only [E5, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro hfe' hve'; exact h (mem_pCols_iff.mpr ⟨e', hve', hfe'⟩)
        rw [hemp, card_empty]; rfl
    have hE5_sub : ∀ e ∈ E5, e.1 ⊆ N ∪ R4 := fun e he x hx => by
      have hfe := (mem_filter.mp he).2
      have hx_notT5 : x ∉ T5 := fun hxT5 => disjoint_left.mp (hf.2 A5 e hfe) hxT5 hx
      have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
      rcases mem_union.mp hxu with h1 | hR5
      · rcases mem_union.mp h1 with h2 | hR4
        · rcases mem_union.mp h2 with hv0 | hN
          · exact absurd (mem_singleton.mp hv0 ▸ hT5_mem.2) hx_notT5
          · exact mem_union_left _ hN
        · exact mem_union_right _ hR4
      · exact absurd (mem_erase.mp hR5).2 hx_notT5
    have hall : ∑ v ∈ N ∪ R4, (E5.filter fun e => v ∈ e.1).card = 2 * E5.card := by
      calc ∑ v ∈ N ∪ R4, (E5.filter fun e => v ∈ e.1).card
          = ∑ v ∈ N ∪ R4, ∑ e ∈ E5, if v ∈ e.1 then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ e ∈ E5, ∑ v ∈ N ∪ R4, if v ∈ e.1 then 1 else 0 := sum_comm
        _ = ∑ e ∈ E5, e.1.card := sum_congr rfl fun e he => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hE5_sub e he)]
        _ = ∑ e ∈ E5, 2 := sum_congr rfl fun e _ => h2L2 e.1 e.2
        _ = 2 * E5.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← sum_union hN_R4_disj]
    calc ∑ v ∈ N ∪ R4, a5 v = ∑ v ∈ N ∪ R4, ((E5.filter fun e => v ∈ e.1).card : ℤ) :=
          sum_congr rfl fun v _ => ha5_cnt v
      _ = ((∑ v ∈ N ∪ R4, (E5.filter fun e => v ∈ e.1).card : ℕ) : ℤ) := by push_cast; rfl
      _ = 2 * e5 := by rw [hall]; dsimp only [e5, E5]; push_cast; ring
  have he4_le_rc4 : e4 ≤ ∑ r ∈ R5, rc4 r := by
    let E4 := univ.filter fun e : ↑L2 => f e = some c4
    have hcrit_R5 : ∀ e ∈ E4, ∃ r ∈ R5, r ∈ e.1 ∧ crit r ∧ c4 ∈ pCols L2 f r := fun e he => by
      have hfe := (mem_filter.mp he).2
      obtain ⟨r, hre, hcr⟩ := h_edge_crit e (by simp [hfe])
      have hr_notT4 : r ∉ T4 := fun h => disjoint_left.mp (hf.2 A4 e hfe) h hre
      have hru : r ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ r
      have hr5 : r ∈ R5 := by
        rcases mem_union.mp hru with h1 | hR5
        · rcases mem_union.mp h1 with h2 | hR4
          · rcases mem_union.mp h2 with hv0 | hN
            · exact absurd (mem_singleton.mp hv0 ▸ hT4_mem.2) hr_notT4
            · exact absurd hcr (hN_not_crit r hN)
          · exact absurd (mem_erase.mp hR4).2 hr_notT4
        · exact hR5
      exact ⟨r, hr5, hre, hcr, mem_pCols_iff.mpr ⟨e, hre, hfe⟩⟩
    have hcard : E4.card ≤ (R5.filter fun r => crit r ∧ c4 ∈ pCols L2 f r).card := by
      refine card_le_card_of_injOn (fun e => if h : e ∈ E4 then Classical.choose (hcrit_R5 e h) else v₀) ?_ ?_
      · intro e he
        have he' : e ∈ E4 := mem_coe.mp he
        simp only [dif_pos he']
        obtain ⟨hr5, _, hcr, hcp⟩ := Classical.choose_spec (hcrit_R5 e he')
        exact mem_coe.mpr (mem_filter.mpr ⟨hr5, hcr, hcp⟩)
      · intro e1 h1 e2 h2 heq
        have h1' : e1 ∈ E4 := mem_coe.mp h1; have h2' : e2 ∈ E4 := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        obtain ⟨_, hr1, _, _⟩ := Classical.choose_spec (hcrit_R5 e1 h1')
        obtain ⟨_, hr2, _, _⟩ := Classical.choose_spec (hcrit_R5 e2 h2')
        by_contra hne
        exact disjoint_left.mp (hf.1 e1 e2 hne c4 (mem_filter.mp h1').2 (mem_filter.mp h2').2) hr1 (heq ▸ hr2)
    have hsum_rc4 : ∑ r ∈ R5, rc4 r = ((R5.filter fun r => crit r ∧ c4 ∈ pCols L2 f r).card : ℤ) := by
      dsimp only [rc4]; rw [← sum_boole]
    rw [hsum_rc4]; exact Int.ofNat_le.mpr hcard
  have he5_le_rc5 : e5 ≤ ∑ r ∈ R4, rc5 r := by
    let E5 := univ.filter fun e : ↑L2 => f e = some c5
    have hcrit_R4 : ∀ e ∈ E5, ∃ r ∈ R4, r ∈ e.1 ∧ crit r ∧ c5 ∈ pCols L2 f r := fun e he => by
      have hfe := (mem_filter.mp he).2
      obtain ⟨r, hre, hcr⟩ := h_edge_crit e (by simp [hfe])
      have hr_notT5 : r ∉ T5 := fun h => disjoint_left.mp (hf.2 A5 e hfe) h hre
      have hru : r ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ r
      have hr4 : r ∈ R4 := by
        rcases mem_union.mp hru with h1 | hR5
        · rcases mem_union.mp h1 with h2 | hR4
          · rcases mem_union.mp h2 with hv0 | hN
            · exact absurd (mem_singleton.mp hv0 ▸ hT5_mem.2) hr_notT5
            · exact absurd hcr (hN_not_crit r hN)
          · exact hR4
        · exact absurd (mem_erase.mp hR5).2 hr_notT5
      exact ⟨r, hr4, hre, hcr, mem_pCols_iff.mpr ⟨e, hre, hfe⟩⟩
    have hcard : E5.card ≤ (R4.filter fun r => crit r ∧ c5 ∈ pCols L2 f r).card := by
      refine card_le_card_of_injOn (fun e => if h : e ∈ E5 then Classical.choose (hcrit_R4 e h) else v₀) ?_ ?_
      · intro e he
        have he' : e ∈ E5 := mem_coe.mp he
        simp only [dif_pos he']
        obtain ⟨hr4, _, hcr, hcp⟩ := Classical.choose_spec (hcrit_R4 e he')
        exact mem_coe.mpr (mem_filter.mpr ⟨hr4, hcr, hcp⟩)
      · intro e1 h1 e2 h2 heq
        have h1' : e1 ∈ E5 := mem_coe.mp h1; have h2' : e2 ∈ E5 := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        obtain ⟨_, hr1, _, _⟩ := Classical.choose_spec (hcrit_R4 e1 h1')
        obtain ⟨_, hr2, _, _⟩ := Classical.choose_spec (hcrit_R4 e2 h2')
        by_contra hne
        exact disjoint_left.mp (hf.1 e1 e2 hne c5 (mem_filter.mp h1').2 (mem_filter.mp h2').2) hr1 (heq ▸ hr2)
    have hsum_rc5 : ∑ r ∈ R4, rc5 r = ((R4.filter fun r => crit r ∧ c5 ∈ pCols L2 f r).card : ℤ) := by
      dsimp only [rc5]; rw [← sum_boole]
    rw [hsum_rc5]; exact Int.ofNat_le.mpr hcard
  -- 6. PN <= rcF_R4 + rcF_R5 (actually: we map every (u ∈ N, c ∈ pCols u ∩ F0) injectively to its crit partner w ∈ R4 ∪ R5!)
  -- In fact, let rcF_N(r) = 1 iff r ∈ R4 ∪ R5 is the crit endpoint of an F0-absorbed edge to N!
  -- Notice rcF_N(r) ≤ rcF(r), and ∑_{R4 ∪ R5} rcF_N = PN!
  -- Even cleaner: define rcF_hit (r) : ℤ := if crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c) then 1 else 0!
  let rcFN (r : Pt) : ℤ :=
    if crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c) then 1 else 0
  have hrcFN_le : ∀ r : Pt, rcFN r ≤ rcF r := fun r => by
    dsimp only [rcFN, rcF]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; rcases h1 with ⟨hcr, e, hre, _, c, hcF, hfe⟩
      exact h2 ⟨hcr, c, hcF, mem_pCols_iff.mpr ⟨e, hre, hfe⟩⟩
    · omega
    · exact le_rfl
  have hPN_eq_rcFN : PN = (∑ r ∈ R4, rcFN r) + (∑ r ∈ R5, rcFN r) := by
    -- Bijection between {(u, c) | u ∈ N, c ∈ pCols u ∩ F0} and {r ∈ R4 ∪ R5 | rcFN r = 1}
    let S_N := N.sigma fun u => pCols L2 f u ∩ F0
    let S_R := (R4 ∪ R5).filter fun r => crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c)
    have hcard_eq : S_N.card = S_R.card := by
      refine card_bij (fun p hp =>
        let u := p.1; let c := p.2
        if h : u ∈ N ∧ c ∈ pCols L2 f u ∧ c ∈ F0 then
          let e := Classical.choose (mem_pCols_iff.mp h.2.1)
          Classical.choose (hN_F0_edge u h.1 e (Classical.choose_spec (mem_pCols_iff.mp h.2.1)).1 c h.2.2
            (Classical.choose_spec (mem_pCols_iff.mp h.2.1)).2)
        else v₀) ?_ ?_ ?_
      · intro ⟨u, c⟩ hp
        obtain ⟨huN, hcp⟩ := mem_sigma.mp hp
        obtain ⟨hcp1, hcF⟩ := mem_inter.mp hcp
        have h : u ∈ N ∧ c ∈ pCols L2 f u ∧ c ∈ F0 := ⟨huN, hcp1, hcF⟩
        simp only [dif_pos h]
        set e := Classical.choose (mem_pCols_iff.mp hcp1)
        obtain ⟨hue, hfe⟩ := Classical.choose_spec (mem_pCols_iff.mp hcp1)
        set w := Classical.choose (hN_F0_edge u huN e hue c hcF hfe)
        obtain ⟨_, he_eq, hcw, hwR, _⟩ := Classical.choose_spec (hN_F0_edge u huN e hue c hcF hfe)
        exact mem_filter.mpr ⟨hwR, hcw, e, he_eq ▸ mem_insert_of_mem (mem_singleton_self w), ⟨u, huN, hue⟩, ⟨c, hcF, hfe⟩⟩
      · intro ⟨u1, c1⟩ h1 ⟨u2, c2⟩ h2 heq
        obtain ⟨hu1, hp1⟩ := mem_sigma.mp h1; obtain ⟨hp1a, hc1⟩ := mem_inter.mp hp1
        obtain ⟨hu2, hp2⟩ := mem_sigma.mp h2; obtain ⟨hp2a, hc2⟩ := mem_inter.mp hp2
        have hh1 : u1 ∈ N ∧ c1 ∈ pCols L2 f u1 ∧ c1 ∈ F0 := ⟨hu1, hp1a, hc1⟩
        have hh2 : u2 ∈ N ∧ c2 ∈ pCols L2 f u2 ∧ c2 ∈ F0 := ⟨hu2, hp2a, hc2⟩
        simp only [dif_pos hh1, dif_pos hh2] at heq
        let e1 := Classical.choose (mem_pCols_iff.mp hp1a)
        have h1spec : u1 ∈ e1.1 ∧ f e1 = some c1 := Classical.choose_spec (mem_pCols_iff.mp hp1a)
        let w1 := Classical.choose (hN_F0_edge u1 hu1 e1 h1spec.1 c1 hc1 h1spec.2)
        have hw1spec := Classical.choose_spec (hN_F0_edge u1 hu1 e1 h1spec.1 c1 hc1 h1spec.2)
        let e2 := Classical.choose (mem_pCols_iff.mp hp2a)
        have h2spec : u2 ∈ e2.1 ∧ f e2 = some c2 := Classical.choose_spec (mem_pCols_iff.mp hp2a)
        let w2 := Classical.choose (hN_F0_edge u2 hu2 e2 h2spec.1 c2 hc2 h2spec.2)
        have hw2spec := Classical.choose_spec (hN_F0_edge u2 hu2 e2 h2spec.1 c2 hc2 h2spec.2)
        have hw12 : w1 = w2 := heq
        have he12 : e1 = e2 := by
          have hw1_e1 : w1 ∈ e1.1 := hw1spec.2.1 ▸ mem_insert_of_mem (mem_singleton_self w1)
          have hw1_e2 : w1 ∈ e2.1 := hw12 ▸ hw2spec.2.1 ▸ mem_insert_of_mem (mem_singleton_self w2)
          have hsub : ({e1, e2} : Finset ↑L2) ⊆ univ.filter fun e : ↑L2 => w1 ∈ e.1 ∧ (f e).isSome := by
            intro e he; rcases mem_insert.mp he with rfl | he
            · exact mem_filter.mpr ⟨mem_univ _, hw1_e1, by simp [h1spec.2]⟩
            · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨mem_univ _, hw1_e2, by simp [h2spec.2]⟩
          by_contra hne
          have h2 := card_le_card hsub; rw [card_pair hne] at h2
          have hcw : ac L2 f w1 = 1 := hw1spec.2.2.1.2; unfold ac at hcw; omega
        have hc12 : c1 = c2 := by have h := h1spec.2; rw [he12] at h; exact Option.some.inj (h.symm.trans h2spec.2)
        have h1u := h1spec.1; have h2eq := hw2spec.2.1; have hw1u := hw1spec.1
        have hu12 : u1 = u2 := by
          have hmem : u1 ∈ ({u2, w2} : Blk) := h2eq ▸ (he12 ▸ h1u)
          rcases mem_insert.mp hmem with h | h
          · exact h
          · exfalso; exact hw1u (heq.trans (mem_singleton.mp h).symm)
        exact Sigma.ext hu12 (heq_of_eq hc12)
      · intro r hr
        obtain ⟨hrR, hcr, e, hre, ⟨u, huN, hue⟩, ⟨c, hcF, hfe⟩⟩ := mem_filter.mp hr
        have hcp : c ∈ pCols L2 f u := mem_pCols_iff.mpr ⟨e, hue, hfe⟩
        refine ⟨⟨u, c⟩, mem_sigma.mpr ⟨huN, mem_inter.mpr ⟨hcp, hcF⟩⟩, ?_⟩
        have h : u ∈ N ∧ c ∈ pCols L2 f u ∧ c ∈ F0 := ⟨huN, hcp, hcF⟩
        simp only [dif_pos h]
        set e' := Classical.choose (mem_pCols_iff.mp hcp)
        obtain ⟨hue', hfe'⟩ := Classical.choose_spec (mem_pCols_iff.mp hcp)
        have hee' : e' = e := by
          by_contra hne; exact disjoint_left.mp (hf.1 e' e hne c hfe' hfe) hue' hue
        set w := Classical.choose (hN_F0_edge u huN e' hue' c hcF hfe')
        obtain ⟨hwu, he'eq, _, _, _⟩ := Classical.choose_spec (hN_F0_edge u huN e' hue' c hcF hfe')
        have hru : r ≠ u := fun heq => hN_not_crit u huN (heq ▸ hcr)
        have hr_in : r ∈ ({u, w} : Blk) := he'eq ▸ (hee'.symm ▸ hre)
        rcases mem_insert.mp hr_in with h1 | h2
        · exact absurd h1 hru
        · exact (mem_singleton.mp h2).symm
    have hSN : (S_N.card : ℤ) = PN := by
      dsimp only [S_N, PN, pF]; rw [card_sigma]; push_cast; rfl
    have hSR : (S_R.card : ℤ) = (∑ r ∈ R4, rcFN r) + (∑ r ∈ R5, rcFN r) := by
      rw [← sum_union hR4_R5_disj]
      dsimp only [S_R, rcFN]; rw [← sum_boole]
    omega
  -- Partner bounds from 1-edge-recolor:
  -- Each r ∈ R4 with rcFN r = 1 and t5 r = 0 has partner u ∈ N with in5 u = 1!
  have hrcFN4_not5 : ∑ r ∈ R4, (if rcFN r = 1 ∧ t5 r = 0 then (1 : ℤ) else 0) ≤
      ∑ u ∈ N, (if in5 u = 1 then pF u else 0) := by
    let A_R := R4.filter fun r => (crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c)) ∧ c5 ∉ tCols K c3 r
    let B_N := (N.filter fun u => in5 u = 1).sigma fun u => pCols L2 f u ∩ F0
    have hcard : A_R.card ≤ B_N.card := by
      refine card_le_card_of_injOn (fun r =>
        if h : r ∈ A_R then
          let h1 := (mem_filter.mp h).2.1
          let e := Classical.choose h1.2
          let he := Classical.choose_spec h1.2
          let u := Classical.choose he.2.1
          let c := Classical.choose he.2.2
          ⟨u, c⟩
        else ⟨v₀, c4⟩) ?_ ?_
      · intro r hr
        have hr' : r ∈ A_R := mem_coe.mp hr
        refine mem_coe.mpr ?_
        simp only [dif_pos hr']
        obtain ⟨hr4, ⟨hcr, hex⟩, hnot5⟩ := mem_filter.mp hr'
        let e := Classical.choose hex
        have he_sp : r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c) := Classical.choose_spec hex
        have hre := he_sp.1; have hexu := he_sp.2.1; have hexc := he_sp.2.2
        let u := Classical.choose hexu
        have hu_sp : u ∈ N ∧ u ∈ e.1 := Classical.choose_spec hexu
        have huN := hu_sp.1; have hue := hu_sp.2
        let c := Classical.choose hexc
        have hc_sp : c ∈ F0 ∧ f e = some c := Classical.choose_spec hexc
        have hcF := hc_sp.1; have hfe := hc_sp.2
        obtain ⟨w, hwu, he_eq, _, _, hcov_c⟩ := hN_F0_edge u huN e hue c hcF hfe
        have hwr : w = r := by
          have hru : r ≠ u := fun h => hN_not_crit u huN (h ▸ hcr)
          rcases mem_insert.mp (he_eq ▸ hre) with h | h
          · exact absurd h hru
          · exact (mem_singleton.mp h).symm
        have ha5_r : c5 ∉ pCols L2 f r := fun hc5p => by
          obtain ⟨e5, hre5, hfe5⟩ := mem_pCols_iff.mp hc5p
          have hee5 : e = e5 := by
            have hsub : ({e, e5} : Finset ↑L2) ⊆ univ.filter fun e' : ↑L2 => r ∈ e'.1 ∧ (f e').isSome := by
              intro e' he'; rcases mem_insert.mp he' with rfl | he'
              · exact mem_filter.mpr ⟨mem_univ _, hre, by simp [hfe]⟩
              · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨mem_univ _, hre5, by simp [hfe5]⟩
            by_contra hne
            have h2 := card_le_card hsub; rw [card_pair hne] at h2
            have := hcr.2; unfold ac at this; omega
          rw [hee5, hfe5] at hfe
          exact (mem_sdiff.mp hcF).2 (by rw [← Option.some.inj hfe]; exact mem_insert_of_mem (mem_singleton_self c5))
        have hc5_notr : c5 ∉ usedCols K L2 c3 f r := fun h => by
          rcases mem_union.mp h with h | h; exact hnot5 h; exact ha5_r h
        have hc5_u : c5 ∈ usedCols K L2 c3 f u := by
          rcases hcov_c c5 with h | h; exact h; exact absurd (hwr ▸ h) hc5_notr
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨huN, (hin5_iff u).mpr hc5_u⟩,
          mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hue, hfe⟩, hcF⟩⟩
      · intro r1 h1 r2 h2 heq
        have h1' : r1 ∈ A_R := mem_coe.mp h1; have h2' : r2 ∈ A_R := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        obtain ⟨_, ⟨hcr1, hex1⟩, _⟩ := mem_filter.mp h1'
        obtain ⟨_, ⟨hcr2, hex2⟩, _⟩ := mem_filter.mp h2'
        let e1 := Classical.choose hex1
        have he1_sp : r1 ∈ e1.1 ∧ (∃ u ∈ N, u ∈ e1.1) ∧ (∃ c ∈ F0, f e1 = some c) := Classical.choose_spec hex1
        have hr1e := he1_sp.1; have hexu1 := he1_sp.2.1; have hexc1 := he1_sp.2.2
        let u1 := Classical.choose hexu1; have hu1_sp : u1 ∈ N ∧ u1 ∈ e1.1 := Classical.choose_spec hexu1
        have hu1N := hu1_sp.1; have hu1e := hu1_sp.2
        let c1 := Classical.choose hexc1; have hc1_sp : c1 ∈ F0 ∧ f e1 = some c1 := Classical.choose_spec hexc1
        have hf1e := hc1_sp.2
        let e2 := Classical.choose hex2
        have he2_sp : r2 ∈ e2.1 ∧ (∃ u ∈ N, u ∈ e2.1) ∧ (∃ c ∈ F0, f e2 = some c) := Classical.choose_spec hex2
        have hr2e := he2_sp.1; have hexu2 := he2_sp.2.1; have hexc2 := he2_sp.2.2
        let u2 := Classical.choose hexu2; have hu2_sp : u2 ∈ N ∧ u2 ∈ e2.1 := Classical.choose_spec hexu2
        have hu2N := hu2_sp.1; have hu2e := hu2_sp.2
        let c2 := Classical.choose hexc2; have hc2_sp : c2 ∈ F0 ∧ f e2 = some c2 := Classical.choose_spec hexc2
        have hf2e := hc2_sp.2
        have hu12 : u1 = u2 := congrArg Sigma.fst heq
        have hc12 : c1 = c2 := congrArg Sigma.snd heq
        have he12 : e1 = e2 := by
          by_contra hne
          exact disjoint_left.mp (hf.1 e1 e2 hne c1 hf1e (hc12 ▸ hf2e)) hu1e (hu12 ▸ hu2e)
        obtain ⟨w, _, he_eq⟩ := pair_other (h2L2 e1.1 e1.2) hu1e
        have hr1u : r1 ≠ u1 := fun h => hN_not_crit u1 hu1N (h ▸ hcr1)
        have hr2u : r2 ≠ u1 := fun h => hN_not_crit u1 hu1N (h ▸ hcr2)
        have h1in : r1 ∈ ({u1, w} : Blk) := he_eq ▸ hr1e
        have h2in : r2 ∈ ({u1, w} : Blk) := he_eq ▸ (he12 ▸ hr2e)
        rcases mem_insert.mp h1in with h | h; exact absurd h hr1u
        rcases mem_insert.mp h2in with h' | h'; exact absurd h' hr2u
        exact (mem_singleton.mp h).trans (mem_singleton.mp h').symm
    have hL : ∑ r ∈ R4, (if rcFN r = 1 ∧ t5 r = 0 then (1 : ℤ) else 0) = (A_R.card : ℤ) := by
      dsimp only [A_R]; rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun r _ => ?_
      dsimp only [rcFN, t5]
      by_cases h1 : crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c) <;>
        by_cases h2 : c5 ∈ tCols K c3 r <;>
        simp only [h1, h2, ite_true, ite_false, Nat.cast_one, Nat.cast_zero, true_and, false_and,
          and_true, and_false, one_ne_zero, zero_ne_one, not_true_eq_false, not_false_eq_true]
    have hR : ∑ u ∈ N, (if in5 u = 1 then pF u else 0) = (B_N.card : ℤ) := by
      dsimp only [B_N, pF]; rw [card_sigma, Nat.cast_sum]
      conv_rhs => rw [sum_filter]
    rw [hL, hR]; exact Int.ofNat_le.mpr hcard
  have hrcFN5_not4 : ∑ r ∈ R5, (if rcFN r = 1 ∧ t4 r = 0 then (1 : ℤ) else 0) ≤
      ∑ u ∈ N, (if in4 u = 1 then pF u else 0) := by
    let A_R := R5.filter fun r => (crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c)) ∧ c4 ∉ tCols K c3 r
    let B_N := (N.filter fun u => in4 u = 1).sigma fun u => pCols L2 f u ∩ F0
    have hcard : A_R.card ≤ B_N.card := by
      refine card_le_card_of_injOn (fun r =>
        if h : r ∈ A_R then
          let h1 := (mem_filter.mp h).2.1
          let e := Classical.choose h1.2
          let he := Classical.choose_spec h1.2
          let u := Classical.choose he.2.1
          let c := Classical.choose he.2.2
          ⟨u, c⟩
        else ⟨v₀, c4⟩) ?_ ?_
      · intro r hr
        have hr' : r ∈ A_R := mem_coe.mp hr
        refine mem_coe.mpr ?_
        simp only [dif_pos hr']
        obtain ⟨hr5, ⟨hcr, hex⟩, hnot4⟩ := mem_filter.mp hr'
        let e := Classical.choose hex
        have he_sp : r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c) := Classical.choose_spec hex
        have hre := he_sp.1; have hexu := he_sp.2.1; have hexc := he_sp.2.2
        let u := Classical.choose hexu
        have hu_sp : u ∈ N ∧ u ∈ e.1 := Classical.choose_spec hexu
        have huN := hu_sp.1; have hue := hu_sp.2
        let c := Classical.choose hexc
        have hc_sp : c ∈ F0 ∧ f e = some c := Classical.choose_spec hexc
        have hcF := hc_sp.1; have hfe := hc_sp.2
        obtain ⟨w, hwu, he_eq, _, _, hcov_c⟩ := hN_F0_edge u huN e hue c hcF hfe
        have hwr : w = r := by
          have hru : r ≠ u := fun h => hN_not_crit u huN (h ▸ hcr)
          rcases mem_insert.mp (he_eq ▸ hre) with h | h
          · exact absurd h hru
          · exact (mem_singleton.mp h).symm
        have ha4_r : c4 ∉ pCols L2 f r := fun hc4p => by
          obtain ⟨e4', hre4, hfe4⟩ := mem_pCols_iff.mp hc4p
          have hee4 : e = e4' := by
            have hsub : ({e, e4'} : Finset ↑L2) ⊆ univ.filter fun e' : ↑L2 => r ∈ e'.1 ∧ (f e').isSome := by
              intro e' he'; rcases mem_insert.mp he' with rfl | he'
              · exact mem_filter.mpr ⟨mem_univ _, hre, by simp [hfe]⟩
              · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨mem_univ _, hre4, by simp [hfe4]⟩
            by_contra hne
            have h2 := card_le_card hsub; rw [card_pair hne] at h2
            have := hcr.2; unfold ac at this; omega
          rw [hee4, hfe4] at hfe
          exact (mem_sdiff.mp hcF).2 (by rw [← Option.some.inj hfe]; exact mem_insert_self c4 {c5})
        have hc4_notr : c4 ∉ usedCols K L2 c3 f r := fun h => by
          rcases mem_union.mp h with h | h; exact hnot4 h; exact ha4_r h
        have hc4_u : c4 ∈ usedCols K L2 c3 f u := by
          rcases hcov_c c4 with h | h; exact h; exact absurd (hwr ▸ h) hc4_notr
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨huN, (hin4_iff u).mpr hc4_u⟩,
          mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hue, hfe⟩, hcF⟩⟩
      · intro r1 h1 r2 h2 heq
        have h1' : r1 ∈ A_R := mem_coe.mp h1; have h2' : r2 ∈ A_R := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        obtain ⟨_, ⟨hcr1, hex1⟩, _⟩ := mem_filter.mp h1'
        obtain ⟨_, ⟨hcr2, hex2⟩, _⟩ := mem_filter.mp h2'
        let e1 := Classical.choose hex1
        have he1_sp : r1 ∈ e1.1 ∧ (∃ u ∈ N, u ∈ e1.1) ∧ (∃ c ∈ F0, f e1 = some c) := Classical.choose_spec hex1
        have hr1e := he1_sp.1; have hexu1 := he1_sp.2.1; have hexc1 := he1_sp.2.2
        let u1 := Classical.choose hexu1; have hu1_sp : u1 ∈ N ∧ u1 ∈ e1.1 := Classical.choose_spec hexu1
        have hu1N := hu1_sp.1; have hu1e := hu1_sp.2
        let c1 := Classical.choose hexc1; have hc1_sp : c1 ∈ F0 ∧ f e1 = some c1 := Classical.choose_spec hexc1
        have hf1e := hc1_sp.2
        let e2 := Classical.choose hex2
        have he2_sp : r2 ∈ e2.1 ∧ (∃ u ∈ N, u ∈ e2.1) ∧ (∃ c ∈ F0, f e2 = some c) := Classical.choose_spec hex2
        have hr2e := he2_sp.1; have hexu2 := he2_sp.2.1; have hexc2 := he2_sp.2.2
        let u2 := Classical.choose hexu2; have hu2_sp : u2 ∈ N ∧ u2 ∈ e2.1 := Classical.choose_spec hexu2
        have hu2N := hu2_sp.1; have hu2e := hu2_sp.2
        let c2 := Classical.choose hexc2; have hc2_sp : c2 ∈ F0 ∧ f e2 = some c2 := Classical.choose_spec hexc2
        have hf2e := hc2_sp.2
        have hu12 : u1 = u2 := congrArg Sigma.fst heq
        have hc12 : c1 = c2 := congrArg Sigma.snd heq
        have he12 : e1 = e2 := by
          by_contra hne
          exact disjoint_left.mp (hf.1 e1 e2 hne c1 hf1e (hc12 ▸ hf2e)) hu1e (hu12 ▸ hu2e)
        obtain ⟨w, _, he_eq⟩ := pair_other (h2L2 e1.1 e1.2) hu1e
        have hr1u : r1 ≠ u1 := fun h => hN_not_crit u1 hu1N (h ▸ hcr1)
        have hr2u : r2 ≠ u1 := fun h => hN_not_crit u1 hu1N (h ▸ hcr2)
        have h1in : r1 ∈ ({u1, w} : Blk) := he_eq ▸ hr1e
        have h2in : r2 ∈ ({u1, w} : Blk) := he_eq ▸ (he12 ▸ hr2e)
        rcases mem_insert.mp h1in with h | h; exact absurd h hr1u
        rcases mem_insert.mp h2in with h' | h'; exact absurd h' hr2u
        exact (mem_singleton.mp h).trans (mem_singleton.mp h').symm
    have hL : ∑ r ∈ R5, (if rcFN r = 1 ∧ t4 r = 0 then (1 : ℤ) else 0) = (A_R.card : ℤ) := by
      dsimp only [A_R]; rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun r _ => ?_
      dsimp only [rcFN, t4]
      by_cases h1 : crit r ∧ ∃ e : ↑L2, r ∈ e.1 ∧ (∃ u ∈ N, u ∈ e.1) ∧ (∃ c ∈ F0, f e = some c) <;>
        by_cases h2 : c4 ∈ tCols K c3 r <;>
        simp only [h1, h2, ite_true, ite_false, Nat.cast_one, Nat.cast_zero, true_and, false_and,
          and_true, and_false, one_ne_zero, zero_ne_one, not_true_eq_false, not_false_eq_true]
    have hR : ∑ u ∈ N, (if in4 u = 1 then pF u else 0) = (B_N.card : ℤ) := by
      dsimp only [B_N, pF]; rw [card_sigma, Nat.cast_sum]
      conv_rhs => rw [sum_filter]
    rw [hL, hR]; exact Int.ofNat_le.mpr hcard
  -- 7. Pair-counting on N: 2*td_N - 3*(K - 2) <= 21 and 2*tdF_N - 3*mF <= 21
  have hpair_N : 2 * (∑ u ∈ N, (tdF u + t4 u + t5 u)) - 3 * (mF + m4m1 + m5m1) ≤ 21 := by
    let K' := K \ {T4, T5}
    have hK'_card : K'.card = KF.card + K4.card + K5.card := by
      have h1 : K' = KF ∪ K4 ∪ K5 := by
        ext a; simp only [K', KF, K4, K5, mem_sdiff, mem_union, mem_filter, mem_erase, mem_insert, mem_singleton, F0]
        constructor
        · rintro ⟨haK, hne⟩; push Not at hne
          by_cases h4 : c3 ⟨a, haK⟩ = c4
          · exact Or.inl (Or.inr ⟨hne.1, haK, haK, h4⟩)
          · by_cases h5 : c3 ⟨a, haK⟩ = c5
            · exact Or.inr ⟨hne.2, haK, haK, h5⟩
            · exact Or.inl (Or.inl ⟨haK, haK, mem_univ _, by push Not; exact ⟨h4, h5⟩⟩)
        · rintro ((⟨haK, _, _, hF⟩ | ⟨hne4, haK, _, h4⟩) | ⟨hne5, haK, _, h5⟩)
          · refine ⟨haK, fun h => ?_⟩
            rcases h with rfl | rfl
            · exact hF (Or.inl rfl)
            · exact hF (Or.inr rfl)
          · refine ⟨haK, fun h => ?_⟩
            rcases h with rfl | rfl
            · exact hne4 rfl
            · exact hc45 h4.symm
          · refine ⟨haK, fun h => ?_⟩
            rcases h with rfl | rfl
            · exact hc45 h5
            · exact hne5 rfl
      have hd1 : Disjoint KF K4 := by
        rw [disjoint_left]; intro a ha1 ha2
        obtain ⟨_, _, hF⟩ := mem_filter.mp ha1; obtain ⟨_, haF⟩ := mem_erase.mp ha2
        exact (mem_sdiff.mp hF).2 (by rw [(mem_filter.mp haF).2.2]; exact mem_insert_self c4 {c5})
      have hd2 : Disjoint (KF ∪ K4) K5 := by
        rw [disjoint_left]; intro a ha1 ha2
        obtain ⟨_, haF5⟩ := mem_erase.mp ha2; have h5 := (mem_filter.mp haF5).2.2
        rcases mem_union.mp ha1 with h1 | h2
        · exact (mem_sdiff.mp (mem_filter.mp h1).2.2).2 (by rw [h5]; exact mem_insert_of_mem (mem_singleton_self c5))
        · exact hc45 ((mem_filter.mp (mem_erase.mp h2).2).2.2.symm.trans h5)
      rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    have h4 := @four_sum_td_le K' (fun a ha => hK3 a (mem_sdiff.mp ha).1)
      (fun a ha b hb => hKlin a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1) N
    rw [hN_card, hK'_card] at h4
    have htd_eq : ∀ u ∈ N, (K'.filter fun a => u ∈ a).card = td K u := fun u hu => by
      unfold td; congr 1; ext a; simp only [K', mem_filter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨haK, _⟩, hua⟩; exact ⟨haK, hua⟩
      · rintro ⟨haK, hua⟩; refine ⟨⟨haK, fun h => ?_⟩, hua⟩
        rcases h with rfl | rfl
        · exact disjoint_left.mp hN_R4_disj hu (mem_erase.mpr ⟨(mem_filter.mp hu).2.1, hua⟩)
        · exact disjoint_left.mp hN_R5_disj hu (mem_erase.mpr ⟨(mem_filter.mp hu).2.1, hua⟩)
    have hsum_eq : ∑ u ∈ N, (tdF u + t4 u + t5 u) = ((∑ u ∈ N, (K'.filter fun a => u ∈ a).card : ℕ) : ℤ) := by
      push_cast; refine sum_congr rfl fun u hu => by rw [htd_eq u hu, ← htd_split u]
    rw [hsum_eq]; dsimp only [mF, m4m1, m5m1]; omega
  have hpair_FN : 2 * (∑ u ∈ N, tdF u) - 3 * mF ≤ 21 := by
    have h4 := @four_sum_td_le KF (fun a ha => hK3 a (mem_filter.mp ha).1)
      (fun a ha b hb => hKlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) N
    rw [hN_card] at h4
    have hsum_eq : ∑ u ∈ N, tdF u = ((∑ u ∈ N, (KF.filter fun a => u ∈ a).card : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun u _ => htdF_eq_KF u
    rw [hsum_eq]; dsimp only [mF]; omega
  -- 8. Triple-recolor hitting bounds: mF <= s4 - o4 and mF <= s5 - o5
  -- Helper: when u ∈ N has tdF u = 4 and t4 u = 1, u's 4 F0-triples cover BOTH points of R4!
  have ho4_cover : ∀ u ∈ N, tdF u = 4 → t4 u = 1 →
      ∀ r ∈ R4, ∃ T ∈ KF, u ∈ T ∧ r ∈ T := by
    intro u hu htdF4 ht41 r hr
    have htd5 : td K u = 5 := by
      have h1 := htd_split u; have h5 := htd_le5 u
      have ht5_nn : 0 ≤ t5 u := by dsimp only [t5]; split_ifs <;> omega
      omega
    have hne_ru : r ≠ u := fun h => disjoint_left.mp hN_R4_disj hu (h ▸ hr)
    obtain ⟨b, hbL, hub, hrb⟩ := hcov u r hne_ru.symm
    -- Show b ∈ K (if b.card = 2, then u would have 2 pair-neighbors {v0, r} so pd_L u >= 2, contradicting pd_L + 2*5 = 11!)
    have hbK : b ∈ K := by
      have hrel := hrel_K u
      rw [htd5] at hrel
      have hb2_imp : b.card = 2 → False := fun hb2 => by
        have hv0u : ({v₀, u} : Blk) ∈ L.filter fun e => e.card = 2 ∧ u ∈ e :=
          mem_filter.mpr ⟨hML ((hL2_mem _).mp (mem_filter.mp hu).2.2).1,
            card_pair (mem_filter.mp hu).2.1.symm, mem_insert_of_mem (mem_singleton_self u)⟩
        have hbr : b ∈ L.filter fun e => e.card = 2 ∧ u ∈ e := mem_filter.mpr ⟨hbL, hb2, hub⟩
        have hne_e : ({v₀, u} : Blk) ≠ b := fun h => by
          have hr_in : r ∈ ({v₀, u} : Blk) := h ▸ hrb
          rcases mem_insert.mp hr_in with h1 | h1
          · exact hv0_notR4 (h1 ▸ hr)
          · exact hne_ru (mem_singleton.mp h1)
        have h2 := card_le_card (show ({({v₀, u} : Blk), b} : Spc) ⊆ L.filter fun e => e.card = 2 ∧ u ∈ e by
          intro x hx; rcases mem_insert.mp hx with rfl | hx; exact hv0u; exact (mem_singleton.mp hx) ▸ hbr)
        rw [card_pair hne_e] at h2; omega
      have hsz := hsize b hbL; have hup := hupper b hbL
      exact (hK_mem b).mpr ⟨hbL, by by_contra hlt; exact hb2_imp (by omega)⟩
    have hcb_F0 : c3 ⟨b, hbK⟩ ∈ F0 := by
      have hnot4 : c3 ⟨b, hbK⟩ ≠ c4 := fun h => by
        have hne : b ≠ T4 := fun heq => disjoint_left.mp hN_R4_disj hu (mem_erase.mpr ⟨(mem_filter.mp hu).2.1, heq ▸ hub⟩)
        exact hc3 ⟨b, hbK⟩ A4 (fun h' => hne (congrArg Subtype.val h')) ⟨r, mem_inter.mpr ⟨hrb, (mem_erase.mp hr).2⟩⟩ h
      have hnot5 : c3 ⟨b, hbK⟩ ≠ c5 := fun h => by
        have h1 := htd_split u; have ht5_eq : t5 u = 1 := by
          simp [t5, mem_tCols_iff.mpr ⟨⟨b, hbK⟩, hub, h⟩]
        omega
      exact mem_sdiff.mpr ⟨mem_univ _, by simp [hnot4, hnot5]⟩
    exact ⟨b, mem_filter.mpr ⟨hbK, hbK, hcb_F0⟩, hub, hrb⟩
  have ho5_cover : ∀ u ∈ N, tdF u = 4 → t5 u = 1 →
      ∀ r ∈ R5, ∃ T ∈ KF, u ∈ T ∧ r ∈ T := by
    intro u hu htdF4 ht51 r hr
    have htd5 : td K u = 5 := by
      have h1 := htd_split u; have h5 := htd_le5 u
      have ht4_nn : 0 ≤ t4 u := by dsimp only [t4]; split_ifs <;> omega
      omega
    have hne_ru : r ≠ u := fun h => disjoint_left.mp hN_R5_disj hu (h ▸ hr)
    obtain ⟨b, hbL, hub, hrb⟩ := hcov u r hne_ru.symm
    have hbK : b ∈ K := by
      have hrel := hrel_K u
      rw [htd5] at hrel
      have hb2_imp : b.card = 2 → False := fun hb2 => by
        have hv0u : ({v₀, u} : Blk) ∈ L.filter fun e => e.card = 2 ∧ u ∈ e :=
          mem_filter.mpr ⟨hML ((hL2_mem _).mp (mem_filter.mp hu).2.2).1,
            card_pair (mem_filter.mp hu).2.1.symm, mem_insert_of_mem (mem_singleton_self u)⟩
        have hbr : b ∈ L.filter fun e => e.card = 2 ∧ u ∈ e := mem_filter.mpr ⟨hbL, hb2, hub⟩
        have hne_e : ({v₀, u} : Blk) ≠ b := fun h => by
          have hr_in : r ∈ ({v₀, u} : Blk) := h ▸ hrb
          rcases mem_insert.mp hr_in with h1 | h1
          · exact hv0_notR5 (h1 ▸ hr)
          · exact hne_ru (mem_singleton.mp h1)
        have h2 := card_le_card (show ({({v₀, u} : Blk), b} : Spc) ⊆ L.filter fun e => e.card = 2 ∧ u ∈ e by
          intro x hx; rcases mem_insert.mp hx with rfl | hx; exact hv0u; exact (mem_singleton.mp hx) ▸ hbr)
        rw [card_pair hne_e] at h2; omega
      have hsz := hsize b hbL; have hup := hupper b hbL
      exact (hK_mem b).mpr ⟨hbL, by by_contra hlt; exact hb2_imp (by omega)⟩
    have hcb_F0 : c3 ⟨b, hbK⟩ ∈ F0 := by
      have hnot5 : c3 ⟨b, hbK⟩ ≠ c5 := fun h => by
        have hne : b ≠ T5 := fun heq => disjoint_left.mp hN_R5_disj hu (mem_erase.mpr ⟨(mem_filter.mp hu).2.1, heq ▸ hub⟩)
        exact hc3 ⟨b, hbK⟩ A5 (fun h' => hne (congrArg Subtype.val h')) ⟨r, mem_inter.mpr ⟨hrb, (mem_erase.mp hr).2⟩⟩ h
      have hnot4 : c3 ⟨b, hbK⟩ ≠ c4 := fun h => by
        have h1 := htd_split u; have ht4_eq : t4 u = 1 := by
          simp [t4, mem_tCols_iff.mpr ⟨⟨b, hbK⟩, hub, h⟩]
        omega
      exact mem_sdiff.mpr ⟨mem_univ _, by simp [hnot4, hnot5]⟩
    exact ⟨b, mem_filter.mpr ⟨hbK, hbK, hcb_F0⟩, hub, hrb⟩
  -- Double counting mF <= s4 - o4 (and extra overcount helper!)
  let V4 : Finset Pt := univ.filter fun x => c4 ∈ usedCols K L2 c3 f x
  let V5 : Finset Pt := univ.filter fun x => c5 ∈ usedCols K L2 c3 f x
  have hs4_double : ∑ T ∈ KF, ((T ∩ V4).card : ℤ) =
      (∑ u ∈ N, in4 u * tdF u) + (∑ r ∈ R4, tdF r) + (∑ r ∈ R5, in4 r * tdF r) := by
    have hnat : ∑ T ∈ KF, (T ∩ V4).card = ∑ v ∈ V4, (KF.filter fun T => v ∈ T).card := by
      calc ∑ T ∈ KF, (T ∩ V4).card
          = ∑ T ∈ KF, ∑ v ∈ V4, if v ∈ T then 1 else 0 := sum_congr rfl fun T _ => by
              rw [← card_filter]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ V4, ∑ T ∈ KF, if v ∈ T then 1 else 0 := sum_comm
        _ = ∑ v ∈ V4, (KF.filter fun T => v ∈ T).card := sum_congr rfl fun _ _ => (card_filter ..).symm
    have hV4_eq : ∑ v : Pt, in4 v * tdF v = ((∑ v ∈ V4, (KF.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
      have hV4_f : ∑ v ∈ V4, ((KF.filter fun T => v ∈ T).card : ℤ) =
          ∑ v : Pt, if v ∈ V4 then ((KF.filter fun T => v ∈ T).card : ℤ) else 0 := by
        rw [← sum_filter]; congr 1; ext v; simp
      push_cast; rw [hV4_f]; refine sum_congr rfl fun v _ => ?_
      by_cases h : v ∈ V4
      · have h1 : in4 v = 1 := (hin4_iff v).mpr (mem_filter.mp h).2
        rw [if_pos h, h1, one_mul, htdF_eq_KF v]
      · have h0 : in4 v = 0 := by
          have hn1 : in4 v ≠ 1 := fun h1 => h (mem_filter.mpr ⟨mem_univ _, (hin4_iff v).mp h1⟩)
          have hle1 := hin4_le1 v; dsimp only [in4, t4, a4] at hn1 hle1 ⊢; split_ifs at * <;> omega
        rw [if_neg h, h0, zero_mul]
    have hsplit : ∑ v : Pt, in4 v * tdF v =
        in4 v₀ * tdF v₀ + (∑ u ∈ N, in4 u * tdF u) + (∑ r ∈ R4, in4 r * tdF r) + (∑ r ∈ R5, in4 r * tdF r) := by
      have d1 : Disjoint ({v₀} : Finset Pt) N := disjoint_singleton_left.mpr hv0_notN
      have d2 : Disjoint ({v₀} ∪ N) R4 := disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR4, hN_R4_disj⟩
      have d3 : Disjoint ({v₀} ∪ N ∪ R4) R5 :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR5, hN_R5_disj⟩, hR4_R5_disj⟩
      calc ∑ v : Pt, in4 v * tdF v = ∑ v ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5, in4 v * tdF v := by rw [hpart_univ]
        _ = in4 v₀ * tdF v₀ + (∑ u ∈ N, in4 u * tdF u) + (∑ r ∈ R4, in4 r * tdF r) + (∑ r ∈ R5, in4 r * tdF r) := by
            rw [sum_union d3, sum_union d2, sum_union d1, sum_singleton]
    have hR4_in4 : ∑ r ∈ R4, in4 r * tdF r = ∑ r ∈ R4, tdF r := sum_congr rfl fun r hr => by
      obtain ⟨h1, h2⟩ := hR4_t4 r hr; dsimp only [in4]; rw [h1, h2]; ring
    have hcast : ∑ T ∈ KF, ((T ∩ V4).card : ℤ) = ((∑ T ∈ KF, (T ∩ V4).card : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hnat, ← hV4_eq, hsplit, htdF_v0, mul_zero, zero_add, hR4_in4]
  have hs5_double : ∑ T ∈ KF, ((T ∩ V5).card : ℤ) =
      (∑ u ∈ N, in5 u * tdF u) + (∑ r ∈ R4, in5 r * tdF r) + (∑ r ∈ R5, tdF r) := by
    have hnat : ∑ T ∈ KF, (T ∩ V5).card = ∑ v ∈ V5, (KF.filter fun T => v ∈ T).card := by
      calc ∑ T ∈ KF, (T ∩ V5).card
          = ∑ T ∈ KF, ∑ v ∈ V5, if v ∈ T then 1 else 0 := sum_congr rfl fun T _ => by
              rw [← card_filter]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ V5, ∑ T ∈ KF, if v ∈ T then 1 else 0 := sum_comm
        _ = ∑ v ∈ V5, (KF.filter fun T => v ∈ T).card := sum_congr rfl fun _ _ => (card_filter ..).symm
    have hV5_eq : ∑ v : Pt, in5 v * tdF v = ((∑ v ∈ V5, (KF.filter fun T => v ∈ T).card : ℕ) : ℤ) := by
      have hV5_f : ∑ v ∈ V5, ((KF.filter fun T => v ∈ T).card : ℤ) =
          ∑ v : Pt, if v ∈ V5 then ((KF.filter fun T => v ∈ T).card : ℤ) else 0 := by
        rw [← sum_filter]; congr 1; ext v; simp
      push_cast; rw [hV5_f]; refine sum_congr rfl fun v _ => ?_
      by_cases h : v ∈ V5
      · have h1 : in5 v = 1 := (hin5_iff v).mpr (mem_filter.mp h).2
        rw [if_pos h, h1, one_mul, htdF_eq_KF v]
      · have h0 : in5 v = 0 := by
          have hn1 : in5 v ≠ 1 := fun h1 => h (mem_filter.mpr ⟨mem_univ _, (hin5_iff v).mp h1⟩)
          have hle1 := hin5_le1 v; dsimp only [in5, t5, a5] at hn1 hle1 ⊢; split_ifs at * <;> omega
        rw [if_neg h, h0, zero_mul]
    have hsplit : ∑ v : Pt, in5 v * tdF v =
        in5 v₀ * tdF v₀ + (∑ u ∈ N, in5 u * tdF u) + (∑ r ∈ R4, in5 r * tdF r) + (∑ r ∈ R5, in5 r * tdF r) := by
      have d1 : Disjoint ({v₀} : Finset Pt) N := disjoint_singleton_left.mpr hv0_notN
      have d2 : Disjoint ({v₀} ∪ N) R4 := disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR4, hN_R4_disj⟩
      have d3 : Disjoint ({v₀} ∪ N ∪ R4) R5 :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hv0_notR5, hN_R5_disj⟩, hR4_R5_disj⟩
      calc ∑ v : Pt, in5 v * tdF v = ∑ v ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5, in5 v * tdF v := by rw [hpart_univ]
        _ = in5 v₀ * tdF v₀ + (∑ u ∈ N, in5 u * tdF u) + (∑ r ∈ R4, in5 r * tdF r) + (∑ r ∈ R5, in5 r * tdF r) := by
            rw [sum_union d3, sum_union d2, sum_union d1, sum_singleton]
    have hR5_in5 : ∑ r ∈ R5, in5 r * tdF r = ∑ r ∈ R5, tdF r := sum_congr rfl fun r hr => by
      obtain ⟨h1, h2⟩ := hR5_t5 r hr; dsimp only [in5]; rw [h1, h2]; ring
    have hcast : ∑ T ∈ KF, ((T ∩ V5).card : ℤ) = ((∑ T ∈ KF, (T ∩ V5).card : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hnat, ← hV5_eq, hsplit, htdF_v0, mul_zero, zero_add, hR5_in5]
  -- Overcount: each u ∈ N with o4 u = 2 contributes 2 pairs (u, r) (r ∈ R4) in distinct triples T ∈ KF
  -- AND for each T ∈ KF, (T ∩ V4).card ≥ 1 + #{(u, r) | u ∈ N, tdF u = 4, t4 u = 1, r ∈ R4, u ∈ T ∧ r ∈ T}!
  -- Wait: if T contains BOTH u1, u2 ∈ N with t4 = 1 AND r ∈ R4, then |T ∩ V4| = 3 ≥ 1 + 2!
  -- Because T has size 3, |T ∩ R4| ≤ 1 (by linearity with T4!), so T contains AT MOST ONE r ∈ R4!
  -- Thus #{u ∈ N | o4 u = 2 ∧ u ∈ T ∧ (T ∩ R4).Nonempty} ≤ (T ∩ V4).card - 1 (since r ∈ T ∩ R4 ⊆ T ∩ V4 is disjoint from N)!
  have hmF_le_s4 : mF ≤ (∑ u ∈ N, (in4 u * tdF u - o4 u)) + (∑ r ∈ R4, tdF r) + (∑ r ∈ R5, in4 r * tdF r) := by
    let O4 := N.filter fun u => tdF u = 4 ∧ t4 u = 1
    have hperT : ∀ T ∈ KF, 1 + ((O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℤ) ≤ ((T ∩ V4).card : ℤ) := by
      intro T hT
      by_cases hR : (T ∩ R4).Nonempty
      · obtain ⟨r, hr⟩ := hR
        have hrV4 : r ∈ T ∩ V4 := mem_inter.mpr ⟨(mem_inter.mp hr).1,
          mem_filter.mpr ⟨mem_univ _, (hin4_iff r).mp (by obtain ⟨h1, h2⟩ := hR4_t4 r (mem_inter.mp hr).2; dsimp only [in4]; omega)⟩⟩
        have hsub : insert r (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty) ⊆ T ∩ V4 := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact hrV4
          · obtain ⟨huO, huT, _⟩ := mem_filter.mp hx
            obtain ⟨huN, _, ht41⟩ := mem_filter.mp huO
            have ha4_nn : 0 ≤ a4 x := by dsimp only [a4]; split_ifs <;> omega
            have hin1 : in4 x = 1 := by have := hin4_le1 x; dsimp only [in4] at *; omega
            exact mem_inter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, (hin4_iff x).mp hin1⟩⟩
        have hr_not : r ∉ O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty := fun h =>
          disjoint_left.mp hN_R4_disj (mem_filter.mp (mem_filter.mp h).1).1 (mem_inter.mp hr).2
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hr_not] at hle; omega
      · have hemp : O4.filter (fun u => u ∈ T ∧ (T ∩ R4).Nonempty) = ∅ := by
          ext u; simp [hR]
        rw [hemp, card_empty]
        obtain ⟨x, hxT, hxV⟩ := hKF_hits_col c4 T hT
        have hpos : 1 ≤ (T ∩ V4).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_filter.mpr ⟨mem_univ _, hxV⟩⟩⟩
        omega
    have hsum_o4 : ∑ u ∈ N, o4 u ≤ ∑ T ∈ KF, ((O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℤ) := by
      have hL : ∑ u ∈ N, o4 u = 2 * (O4.card : ℤ) := by
        dsimp only [o4, O4]; rw [← sum_filter]; simp [mul_comm]
      have hR : ∑ T ∈ KF, (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card =
          ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := by
        calc ∑ T ∈ KF, (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card
            = ∑ T ∈ KF, ∑ u ∈ O4, if u ∈ T ∧ (T ∩ R4).Nonempty then 1 else 0 :=
                sum_congr rfl fun _ _ => card_filter ..
          _ = ∑ u ∈ O4, ∑ T ∈ KF, if u ∈ T ∧ (T ∩ R4).Nonempty then 1 else 0 := sum_comm
          _ = ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card :=
                sum_congr rfl fun _ _ => (card_filter ..).symm
      have hge2 : ∀ u ∈ O4, 2 ≤ (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := fun u hu => by
        obtain ⟨huN, htdF4, ht41⟩ := mem_filter.mp hu
        rw [← hR4_card]
        refine card_le_card_of_injOn (fun r => if h : r ∈ R4 then Classical.choose (ho4_cover u huN htdF4 ht41 r h) else ∅) ?_ ?_
        · intro r hr
          have hr' : r ∈ R4 := mem_coe.mp hr; simp only [dif_pos hr']
          obtain ⟨hTKF, huT, hrT⟩ := Classical.choose_spec (ho4_cover u huN htdF4 ht41 r hr')
          exact mem_coe.mpr (mem_filter.mpr ⟨hTKF, huT, ⟨r, mem_inter.mpr ⟨hrT, hr'⟩⟩⟩)
        · intro r1 h1 r2 h2 heq
          have h1' : r1 ∈ R4 := mem_coe.mp h1; have h2' : r2 ∈ R4 := mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          let T := Classical.choose (ho4_cover u huN htdF4 ht41 r1 h1')
          have hT1s : T ∈ KF ∧ u ∈ T ∧ r1 ∈ T := Classical.choose_spec (ho4_cover u huN htdF4 ht41 r1 h1')
          have hT1 := hT1s.1; have hu1 := hT1s.2.1; have hr1 := hT1s.2.2
          obtain ⟨_, _, hr2⟩ := Classical.choose_spec (ho4_cover u huN htdF4 ht41 r2 h2')
          have hr2' : r2 ∈ T := by dsimp only [T]; rw [heq]; exact hr2
          by_contra hne
          have hsub : ({r1, r2} : Blk) ⊆ T ∩ T4 := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_inter.mpr ⟨hr1, (mem_erase.mp h1').2⟩
            · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hr2', (mem_erase.mp h2').2⟩
          have hneT : T ≠ T4 := fun h => disjoint_left.mp hN_R4_disj huN (mem_erase.mpr ⟨(mem_filter.mp huN).2.1, h ▸ hu1⟩)
          have h2c := card_le_card hsub; rw [card_pair hne] at h2c
          have := hKlin T (mem_filter.mp hT1).1 T4 hT4_mem.1 hneT; omega
      have htot : 2 * O4.card ≤ ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := by
        calc 2 * O4.card = ∑ _ ∈ O4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := sum_le_sum hge2
      rw [hL]
      have : ∑ T ∈ KF, ((O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℤ) =
          ((∑ T ∈ KF, (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hR]; omega
    have htot := sum_le_sum hperT
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hs4_double] at htot
    rw [sum_sub_distrib]; dsimp only [mF]; linarith
  have hmF_le_s5 : mF ≤ (∑ u ∈ N, (in5 u * tdF u - o5 u)) + (∑ r ∈ R4, in5 r * tdF r) + (∑ r ∈ R5, tdF r) := by
    let O5 := N.filter fun u => tdF u = 4 ∧ t5 u = 1
    have hperT : ∀ T ∈ KF, 1 + ((O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℤ) ≤ ((T ∩ V5).card : ℤ) := by
      intro T hT
      by_cases hR : (T ∩ R5).Nonempty
      · obtain ⟨r, hr⟩ := hR
        have hrV5 : r ∈ T ∩ V5 := mem_inter.mpr ⟨(mem_inter.mp hr).1,
          mem_filter.mpr ⟨mem_univ _, (hin5_iff r).mp (by obtain ⟨h1, h2⟩ := hR5_t5 r (mem_inter.mp hr).2; dsimp only [in5]; omega)⟩⟩
        have hsub : insert r (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty) ⊆ T ∩ V5 := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact hrV5
          · obtain ⟨huO, huT, _⟩ := mem_filter.mp hx
            obtain ⟨huN, _, ht51⟩ := mem_filter.mp huO
            have ha5_nn : 0 ≤ a5 x := by dsimp only [a5]; split_ifs <;> omega
            have hin1 : in5 x = 1 := by have := hin5_le1 x; dsimp only [in5] at *; omega
            exact mem_inter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, (hin5_iff x).mp hin1⟩⟩
        have hr_not : r ∉ O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty := fun h =>
          disjoint_left.mp hN_R5_disj (mem_filter.mp (mem_filter.mp h).1).1 (mem_inter.mp hr).2
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hr_not] at hle; omega
      · have hemp : O5.filter (fun u => u ∈ T ∧ (T ∩ R5).Nonempty) = ∅ := by ext u; simp [hR]
        rw [hemp, card_empty]
        obtain ⟨x, hxT, hxV⟩ := hKF_hits_col c5 T hT
        have hpos : 1 ≤ (T ∩ V5).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_filter.mpr ⟨mem_univ _, hxV⟩⟩⟩
        omega
    have hsum_o5 : ∑ u ∈ N, o5 u ≤ ∑ T ∈ KF, ((O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℤ) := by
      have hL : ∑ u ∈ N, o5 u = 2 * (O5.card : ℤ) := by
        dsimp only [o5, O5]; rw [← sum_filter]; simp [mul_comm]
      have hR : ∑ T ∈ KF, (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card =
          ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := by
        calc ∑ T ∈ KF, (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card
            = ∑ T ∈ KF, ∑ u ∈ O5, if u ∈ T ∧ (T ∩ R5).Nonempty then 1 else 0 :=
                sum_congr rfl fun _ _ => card_filter ..
          _ = ∑ u ∈ O5, ∑ T ∈ KF, if u ∈ T ∧ (T ∩ R5).Nonempty then 1 else 0 := sum_comm
          _ = ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card :=
                sum_congr rfl fun _ _ => (card_filter ..).symm
      have hge2 : ∀ u ∈ O5, 2 ≤ (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := fun u hu => by
        obtain ⟨huN, htdF4, ht51⟩ := mem_filter.mp hu
        rw [← hR5_card]
        refine card_le_card_of_injOn (fun r => if h : r ∈ R5 then Classical.choose (ho5_cover u huN htdF4 ht51 r h) else ∅) ?_ ?_
        · intro r hr
          have hr' : r ∈ R5 := mem_coe.mp hr; simp only [dif_pos hr']
          obtain ⟨hTKF, huT, hrT⟩ := Classical.choose_spec (ho5_cover u huN htdF4 ht51 r hr')
          exact mem_coe.mpr (mem_filter.mpr ⟨hTKF, huT, ⟨r, mem_inter.mpr ⟨hrT, hr'⟩⟩⟩)
        · intro r1 h1 r2 h2 heq
          have h1' : r1 ∈ R5 := mem_coe.mp h1; have h2' : r2 ∈ R5 := mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          let T := Classical.choose (ho5_cover u huN htdF4 ht51 r1 h1')
          have hT1s : T ∈ KF ∧ u ∈ T ∧ r1 ∈ T := Classical.choose_spec (ho5_cover u huN htdF4 ht51 r1 h1')
          have hT1 := hT1s.1; have hu1 := hT1s.2.1; have hr1 := hT1s.2.2
          obtain ⟨_, _, hr2⟩ := Classical.choose_spec (ho5_cover u huN htdF4 ht51 r2 h2')
          have hr2' : r2 ∈ T := by dsimp only [T]; rw [heq]; exact hr2
          by_contra hne
          have hsub : ({r1, r2} : Blk) ⊆ T ∩ T5 := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_inter.mpr ⟨hr1, (mem_erase.mp h1').2⟩
            · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hr2', (mem_erase.mp h2').2⟩
          have hneT : T ≠ T5 := fun h => disjoint_left.mp hN_R5_disj huN (mem_erase.mpr ⟨(mem_filter.mp huN).2.1, h ▸ hu1⟩)
          have h2c := card_le_card hsub; rw [card_pair hne] at h2c
          have := hKlin T (mem_filter.mp hT1).1 T5 hT5_mem.1 hneT; omega
      have htot : 2 * O5.card ≤ ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := by
        calc 2 * O5.card = ∑ _ ∈ O5, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := sum_le_sum hge2
      rw [hL]
      have : ∑ T ∈ KF, ((O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℤ) =
          ((∑ T ∈ KF, (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hR]; omega
    have htot := sum_le_sum hperT
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hs5_double] at htot
    rw [sum_sub_distrib]; dsimp only [mF]; linarith
  -- Per-vertex structural inequalities on R4, R5, N (for Farkas combination!)
  have hR4_v : ∀ r ∈ R4,
      0 ≤ tdF r ∧ tdF r ≤ 4 ∧ (t5 r = 0 ∨ t5 r = 1) ∧ (a5 r = 0 ∨ a5 r = 1) ∧ t5 r + a5 r ≤ 1 ∧
      2 ≤ tdF r + 1 + t5 r ∧ tdF r + 1 + t5 r ≤ 5 ∧
      (rcFN r = 0 ∨ (rcFN r = 1 ∧ tdF r + 1 + t5 r = 2 ∧ a5 r = 0)) ∧
      (rc5 r = 0 ∨ (rc5 r = 1 ∧ a5 r = 1 ∧ tdF r + 1 + t5 r = 2 ∧ rcFN r = 0)) := by
    intro r hr
    obtain ⟨ht4r, ha4r⟩ := hR4_t4 r hr
    have htd_eq : (td K r : ℤ) = tdF r + 1 + t5 r := by have := htd_split r; linarith
    have htd2 := htd_ge2 r; have htd5 := htd_le5 r
    have htdF_le4 : tdF r ≤ 4 := by
      dsimp only [tdF]; exact Int.ofNat_le.mpr ((card_le_card inter_subset_right).trans hF0_card.le)
    have ht5b : t5 r = 0 ∨ t5 r = 1 := by dsimp only [t5]; split_ifs <;> omega
    have ha5b : a5 r = 0 ∨ a5 r = 1 := by dsimp only [a5]; split_ifs <;> omega
    have hin5b := hin5_le1 r
    have hrcFNb : rcFN r = 0 ∨ (rcFN r = 1 ∧ tdF r + 1 + t5 r = 2 ∧ a5 r = 0) := by
      dsimp only [rcFN]; split_ifs with h
      · right; refine ⟨rfl, ?_, ?_⟩
        · have := hcrit_td r h.1; omega
        · have h1 := h.1.2; have hac := hac_split r
          have hpF1 : 1 ≤ pF r := by
            obtain ⟨_, e, hre, _, c, hcF, hfe⟩ := h
            exact Int.ofNat_le.mpr (card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hre, hfe⟩, hcF⟩⟩)
          have ha5_nn : 0 ≤ a5 r := by omega
          omega
      · exact Or.inl rfl
    have hrc5b : rc5 r = 0 ∨ (rc5 r = 1 ∧ a5 r = 1 ∧ tdF r + 1 + t5 r = 2 ∧ rcFN r = 0) := by
      dsimp only [rc5]; split_ifs with h
      · right; refine ⟨rfl, by simp [a5, h.2], ?_, ?_⟩
        · have := hcrit_td r h.1; omega
        · by_contra hne
          have h1 : rcFN r = 1 := by rcases hrcFNb with h0 | ⟨h1, _, _⟩; exact absurd h0 hne; exact h1
          rcases hrcFNb with h0 | ⟨_, _, ha0⟩
          · exact hne h0
          · have : a5 r = 1 := by simp [a5, h.2]
            omega
      · exact Or.inl rfl
    exact ⟨Int.ofNat_nonneg _, htdF_le4, ht5b, ha5b, hin5b, by omega, by omega, hrcFNb, hrc5b⟩
  have hR5_v : ∀ r ∈ R5,
      0 ≤ tdF r ∧ tdF r ≤ 4 ∧ (t4 r = 0 ∨ t4 r = 1) ∧ (a4 r = 0 ∨ a4 r = 1) ∧ t4 r + a4 r ≤ 1 ∧
      2 ≤ tdF r + 1 + t4 r ∧ tdF r + 1 + t4 r ≤ 5 ∧
      (rcFN r = 0 ∨ (rcFN r = 1 ∧ tdF r + 1 + t4 r = 2 ∧ a4 r = 0)) ∧
      (rc4 r = 0 ∨ (rc4 r = 1 ∧ a4 r = 1 ∧ tdF r + 1 + t4 r = 2 ∧ rcFN r = 0)) := by
    intro r hr
    obtain ⟨ht5r, ha5r⟩ := hR5_t5 r hr
    have htd_eq : (td K r : ℤ) = tdF r + 1 + t4 r := by have := htd_split r; linarith
    have htd2 := htd_ge2 r; have htd5 := htd_le5 r
    have htdF_le4 : tdF r ≤ 4 := by
      dsimp only [tdF]; exact Int.ofNat_le.mpr ((card_le_card inter_subset_right).trans hF0_card.le)
    have ht4b : t4 r = 0 ∨ t4 r = 1 := by dsimp only [t4]; split_ifs <;> omega
    have ha4b : a4 r = 0 ∨ a4 r = 1 := by dsimp only [a4]; split_ifs <;> omega
    have hin4b := hin4_le1 r
    have hrcFNb : rcFN r = 0 ∨ (rcFN r = 1 ∧ tdF r + 1 + t4 r = 2 ∧ a4 r = 0) := by
      dsimp only [rcFN]; split_ifs with h
      · right; refine ⟨rfl, ?_, ?_⟩
        · have := hcrit_td r h.1; omega
        · have h1 := h.1.2; have hac := hac_split r
          have hpF1 : 1 ≤ pF r := by
            obtain ⟨_, e, hre, _, c, hcF, hfe⟩ := h
            exact Int.ofNat_le.mpr (card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hre, hfe⟩, hcF⟩⟩)
          have ha4_nn : 0 ≤ a4 r := by omega
          omega
      · exact Or.inl rfl
    have hrc4b : rc4 r = 0 ∨ (rc4 r = 1 ∧ a4 r = 1 ∧ tdF r + 1 + t4 r = 2 ∧ rcFN r = 0) := by
      dsimp only [rc4]; split_ifs with h
      · right; refine ⟨rfl, by simp [a4, h.2], ?_, ?_⟩
        · have := hcrit_td r h.1; omega
        · by_contra hne
          rcases hrcFNb with h0 | ⟨_, _, ha0⟩
          · exact hne h0
          · have : a4 r = 1 := by simp [a4, h.2]
            omega
      · exact Or.inl rfl
    exact ⟨Int.ofNat_nonneg _, htdF_le4, ht4b, ha4b, hin4b, by omega, by omega, hrcFNb, hrc4b⟩
  have hN_v : ∀ u ∈ N,
      0 ≤ tdF u ∧ tdF u ≤ 4 ∧ pF u = 4 - tdF u ∧
      (t4 u = 0 ∨ t4 u = 1) ∧ (a4 u = 0 ∨ a4 u = 1) ∧ t4 u + a4 u ≤ 1 ∧
      (t5 u = 0 ∨ t5 u = 1) ∧ (a5 u = 0 ∨ a5 u = 1) ∧ t5 u + a5 u ≤ 1 ∧
      2 ≤ tdF u + t4 u + t5 u ∧ tdF u + t4 u + t5 u ≤ 5 ∧
      2 * (tdF u + t4 u + t5 u) + (pF u + a4 u + a5 u) + 1 ≤ 11 := fun u hu => by
    have h1 := hN_tdF_pF u hu; have h2 := htd_split u; have h3 := hac_split u
    have h4 := hN_budget u hu; have h5 := htd_ge2 u; have h6 := htd_le5 u
    have htdF_le4 : tdF u ≤ 4 := by
      dsimp only [tdF]; exact Int.ofNat_le.mpr ((card_le_card inter_subset_right).trans hF0_card.le)
    refine ⟨Int.ofNat_nonneg _, htdF_le4, by omega,
      by dsimp only [t4]; split_ifs <;> omega,
      by dsimp only [a4]; split_ifs <;> omega, hin4_le1 u,
      by dsimp only [t5]; split_ifs <;> omega,
      by dsimp only [a5]; split_ifs <;> omega, hin5_le1 u,
      by omega, by omega, by omega⟩
  -- Case split on (m4m1, m5m1) — by symmetry we handle both directions via a local helper or directly!
  -- First, common nonnegativity
  have hmF_nn : 0 ≤ mF := Int.ofNat_nonneg _
  have hm4_nn : 0 ≤ m4m1 := Int.ofNat_nonneg _
  have hm5_nn : 0 ≤ m5m1 := Int.ofNat_nonneg _
  have he4_nn : 0 ≤ e4 := Int.ofNat_nonneg _
  have he5_nn : 0 ≤ e5 := Int.ofNat_nonneg _
  -- Case 1: m4m1 = 0 ∧ m5m1 = 0
  have hsum_N_split : ∑ u ∈ N, (tdF u + t4 u + t5 u) = (∑ u ∈ N, tdF u) + (∑ u ∈ N, t4 u) + (∑ u ∈ N, t5 u) := by
    simp only [sum_add_distrib]
  rw [sum_sub_distrib] at hmF_le_s4 hmF_le_s5
  by_cases h00 : m4m1 = 0 ∧ m5m1 = 0
  · have sN := sum_nonneg fun u hu => fN_00 (hN_v u hu)
    have sR4 := sum_nonneg fun r hr => fR_00 (hR4_v r hr)
    have sR5 := sum_nonneg fun r hr => fR_00 (hR5_v r hr)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
    have hPN_def : ∑ u ∈ N, pF u = PN := rfl
    linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a4, hsum_a5, hsum_N_split,
      he4_le_rc4, he5_le_rc5, hpair_N, hpair_FN, hmF_le_s4, hmF_le_s5, h00.1, h00.2]
  -- Case 2: m4m1 = 0 ∧ m5m1 = 1 (and symmetric)
  by_cases h01 : m4m1 = 0 ∧ m5m1 = 1
  · by_cases he4_1 : e4 ≤ 1
    · have sN := sum_nonneg fun u hu => fN_01a (hN_v u hu)
      have sR4 := sum_nonneg fun r hr => fR4_01a (hR4_v r hr)
      have sR5 := sum_nonneg fun r hr => fR5_01a (hR5_v r hr)
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
      have hPN_def : ∑ u ∈ N, pF u = PN := rfl
      linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a4, hsum_a5, hK_le15, hsum_N_split,
        he4_le_rc4, he5_le_rc5, hpair_N, hmF_le_s4, hmF_le_s5, hrcFN5_not4, h01.1, h01.2, he4_1]
    · have he4_2 : 2 ≤ e4 := by omega
      have sN := sum_nonneg fun u hu => fN_01b (hN_v u hu)
      have sR4 := sum_nonneg fun r hr => fR4_01b (hR4_v r hr)
      have sR5 := sum_nonneg fun r hr => fR5_01b (hR5_v r hr)
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
      have hPN_def : ∑ u ∈ N, pF u = PN := rfl
      linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a5, hsum_N_split,
        he4_le_rc4, he5_le_rc5, hpair_N, hmF_le_s5, ht5_R4_le, h01.1, h01.2, he4_2]
  by_cases h10 : m5m1 = 0 ∧ m4m1 = 1
  · by_cases he5_1 : e5 ≤ 1
    · have sN := sum_nonneg fun u hu => fN_01a (NCond_symm (hN_v u hu))
      have sR5 := sum_nonneg fun r hr => fR4_01a (hR5_v r hr)
      have sR4 := sum_nonneg fun r hr => fR5_01a (hR4_v r hr)
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
      have hPN_def : ∑ u ∈ N, pF u = PN := rfl
      linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a4, hsum_a5, hK_le15, hsum_N_split,
        he4_le_rc4, he5_le_rc5, hpair_N, hmF_le_s4, hmF_le_s5, hrcFN4_not5, h10.1, h10.2, he5_1]
    · have he5_2 : 2 ≤ e5 := by omega
      have sN := sum_nonneg fun u hu => fN_01b (NCond_symm (hN_v u hu))
      have sR5 := sum_nonneg fun r hr => fR4_01b (hR5_v r hr)
      have sR4 := sum_nonneg fun r hr => fR5_01b (hR4_v r hr)
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
      have hPN_def : ∑ u ∈ N, pF u = PN := rfl
      linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a4, hsum_N_split,
        he4_le_rc4, he5_le_rc5, hpair_N, hmF_le_s4, ht4_R5_le, h10.1, h10.2, he5_2]
  -- Case 3: m4m1 = 0 ∧ m5m1 >= 2 (and symmetric)
  by_cases h02 : m4m1 = 0 ∧ 2 ≤ m5m1
  · have sN := sum_nonneg fun u hu => fN_02 (hN_v u hu)
    have sR4 := sum_nonneg fun r hr => fR4_02 (hR4_v r hr)
    have sR5 := sum_nonneg fun r hr => fR5_02 (hR5_v r hr)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
    have hPN_def : ∑ u ∈ N, pF u = PN := rfl
    linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a4, hK_le15, hsum_N_split,
      he4_le_rc4, hpair_N, hmF_le_s4, ht4_R5_le, hrcFN5_not4, h02.1, h02.2]
  by_cases h20 : m5m1 = 0 ∧ 2 ≤ m4m1
  · have sN := sum_nonneg fun u hu => fN_02 (NCond_symm (hN_v u hu))
    have sR5 := sum_nonneg fun r hr => fR4_02 (hR5_v r hr)
    have sR4 := sum_nonneg fun r hr => fR5_02 (hR4_v r hr)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
    have hPN_def : ∑ u ∈ N, pF u = PN := rfl
    linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a5, hK_le15, hsum_N_split,
      he5_le_rc5, hpair_N, hmF_le_s5, ht5_R4_le, hrcFN4_not5, h20.1, h20.2]
  -- Case 4: m4m1 >= 1 ∧ m5m1 >= 1
  have hm4_ge1 : 1 ≤ m4m1 := by omega
  have hm5_ge1 : 1 ≤ m5m1 := by omega
  have htdF_N_eq : ∑ u ∈ N, tdF u = 28 - PN := by
    have hsum4 : ∑ u ∈ N, (tdF u + pF u) = 28 := by
      rw [sum_congr rfl hN_tdF_pF, sum_const, nsmul_eq_mul, hN_card]; norm_num
    rw [sum_add_distrib] at hsum4; dsimp only [PN]; linarith
  have hPN_ge2 : 2 ≤ PN := by
    linarith [hpair_N, hK_le15, htdF_N_eq, hsum_t4, hsum_t5, ht4_R5_le, ht5_R4_le, hm4_ge1, hm5_ge1, hsum_N_split]
  by_cases hPN_ge3 : 3 ≤ PN
  · have sN := sum_nonneg fun u hu => fN_PN3 (hN_v u hu)
    have sR4 := sum_nonneg fun r hr => fR_PN3 (hR4_v r hr)
    have sR5 := sum_nonneg fun r hr => fR_PN3 (hR5_v r hr)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      hN_card, hR4_card, hR5_card, Nat.cast_ofNat] at sN sR4 sR5
    have hPN_def : ∑ u ∈ N, pF u = PN := rfl
    linarith [hsum_tdF, hsum_t4, hsum_t5, hPN_eq_rcFN, hsum_a4, hsum_a5, hsum_N_split,
      he4_le_rc4, he5_le_rc5, hpair_N, hmF_le_s4, hmF_le_s5, hm4_ge1, hm5_ge1, hPN_ge3]
  -- Subcase PN = 2
  have hPN2 : PN = 2 := by omega
  have hm4_eq1 : m4m1 = 1 := by
    linarith [hpair_N, hK_le15, htdF_N_eq, hsum_t4, hsum_t5, ht4_R5_le, ht5_R4_le, hm4_ge1, hm5_ge1, hPN2, hsum_N_split]
  have hm5_eq1 : m5m1 = 1 := by
    linarith [hpair_N, hK_le15, htdF_N_eq, hsum_t4, hsum_t5, ht4_R5_le, ht5_R4_le, hm4_ge1, hm5_ge1, hPN2, hsum_N_split]
  have hmF_eq11 : mF = 11 := by
    linarith [hpair_N, hK_le15, htdF_N_eq, hsum_t4, hsum_t5, ht4_R5_le, ht5_R4_le, hm4_eq1, hm5_eq1, hPN2, hsum_N_split]
  have ht5R4_eq1 : ∑ r ∈ R4, t5 r = 1 := by
    linarith [hpair_N, htdF_N_eq, hsum_t4, hsum_t5, ht4_R5_le, ht5_R4_le, hm4_eq1, hm5_eq1, hmF_eq11, hPN2, hsum_N_split]
  have ht4R5_eq1 : ∑ r ∈ R5, t4 r = 1 := by
    linarith [hpair_N, htdF_N_eq, hsum_t4, hsum_t5, ht4_R5_le, ht5_R4_le, hm4_eq1, hm5_eq1, hmF_eq11, hPN2, hsum_N_split]
  have hsumR_tdF : (∑ r ∈ R4, tdF r) + (∑ r ∈ R5, tdF r) = 7 := by linarith [hsum_tdF, htdF_N_eq, hmF_eq11, hPN2]
  have hR4_ub : ∀ r ∈ R4, tdF r + t5 r + 3 * rcFN r + 3 * rc5 r ≤ 4 := fun r hr => fR_ub (hR4_v r hr)
  have hR5_ub : ∀ r ∈ R5, tdF r + t4 r + 3 * rcFN r + 3 * rc4 r ≤ 4 := fun r hr => fR_ub (hR5_v r hr)
  have he4_eq0 : e4 = 0 := by
    have s4 := sum_le_sum hR4_ub; have s5 := sum_le_sum hR5_ub
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hR4_card, hR5_card, Nat.cast_ofNat] at s4 s5
    linarith [hsumR_tdF, ht5R4_eq1, ht4R5_eq1, hPN_eq_rcFN, he4_le_rc4, he5_le_rc5, hPN2, he4_nn, he5_nn]
  have he5_eq0 : e5 = 0 := by
    have s4 := sum_le_sum hR4_ub; have s5 := sum_le_sum hR5_ub
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hR4_card, hR5_card, Nat.cast_ofNat] at s4 s5
    linarith [hsumR_tdF, ht5R4_eq1, ht4R5_eq1, hPN_eq_rcFN, he4_le_rc4, he5_le_rc5, hPN2, he4_nn, he5_nn]
  have ha4_zero : ∀ v ∈ N ∪ R5, a4 v = 0 := fun v hv => by
    have hnn : ∀ x ∈ N ∪ R5, 0 ≤ a4 x := fun x _ => by dsimp only [a4]; split_ifs <;> omega
    have hsum0 : ∑ x ∈ N ∪ R5, a4 x = 0 := by rw [sum_union hN_R5_disj, hsum_a4, he4_eq0]; ring
    exact (sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v hv
  have ha5_zero : ∀ v ∈ N ∪ R4, a5 v = 0 := fun v hv => by
    have hnn : ∀ x ∈ N ∪ R4, 0 ≤ a5 x := fun x _ => by dsimp only [a5]; split_ifs <;> omega
    have hsum0 : ∑ x ∈ N ∪ R4, a5 x = 0 := by rw [sum_union hN_R4_disj, hsum_a5, he5_eq0]; ring
    exact (sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v hv
  -- Unpack R4 = {r1, r2} (t5 r1 = 1, t5 r2 = 0) and R5 = {r3, r4} (t4 r3 = 1, t4 r4 = 0)
  obtain ⟨r1, r2, hr12, hR4_eq⟩ := card_eq_two.mp hR4_card
  have hr1_R4 : r1 ∈ R4 := hR4_eq ▸ mem_insert_self r1 {r2}
  have hr2_R4 : r2 ∈ R4 := hR4_eq ▸ mem_insert_of_mem (mem_singleton_self r2)
  have hsum_R4_t5 : t5 r1 + t5 r2 = 1 := by
    rw [hR4_eq, sum_pair hr12] at ht5R4_eq1; exact ht5R4_eq1
  obtain ⟨r3, r4, hr34, hR5_eq⟩ := card_eq_two.mp hR5_card
  have hr3_R5 : r3 ∈ R5 := hR5_eq ▸ mem_insert_self r3 {r4}
  have hr4_R5 : r4 ∈ R5 := hR5_eq ▸ mem_insert_of_mem (mem_singleton_self r4)
  have hsum_R5_t4 : t4 r3 + t4 r4 = 1 := by
    rw [hR5_eq, sum_pair hr34] at ht4R5_eq1; exact ht4R5_eq1
  -- Swap names if needed so t5 r1 = 1, t5 r2 = 0 and t4 r3 = 1, t4 r4 = 0
  have hex_r12 : ∃ a b : Pt, a ≠ b ∧ R4 = {a, b} ∧ t5 a = 1 ∧ t5 b = 0 := by
    rcases (hR4_v r1 hr1_R4).2.2.1 with h | h
    · exact ⟨r2, r1, hr12.symm, by rw [hR4_eq, pair_comm], by omega, h⟩
    · exact ⟨r1, r2, hr12, hR4_eq, h, by omega⟩
  have hex_r34 : ∃ a b : Pt, a ≠ b ∧ R5 = {a, b} ∧ t4 a = 1 ∧ t4 b = 0 := by
    rcases (hR5_v r3 hr3_R5).2.2.1 with h | h
    · exact ⟨r4, r3, hr34.symm, by rw [hR5_eq, pair_comm], by omega, h⟩
    · exact ⟨r3, r4, hr34, hR5_eq, h, by omega⟩
  obtain ⟨q1, q2, hq12, hR4_q, hq1_t5, hq2_t5⟩ := hex_r12
  obtain ⟨q3, q4, hq34, hR5_q, hq3_t4, hq4_t4⟩ := hex_r34
  have hq1_R4 : q1 ∈ R4 := hR4_q ▸ mem_insert_self q1 {q2}
  have hq2_R4 : q2 ∈ R4 := hR4_q ▸ mem_insert_of_mem (mem_singleton_self q2)
  have hq3_R5 : q3 ∈ R5 := hR5_q ▸ mem_insert_self q3 {q4}
  have hq4_R5 : q4 ∈ R5 := hR5_q ▸ mem_insert_of_mem (mem_singleton_self q4)
  have hq2_tdF : 1 ≤ tdF q2 := by have := (hR4_v q2 hq2_R4).2.2.2.2.2.1; omega
  have hq4_tdF : 1 ≤ tdF q4 := by have := (hR5_v q4 hq4_R5).2.2.2.2.2.1; omega
  -- Extract unique T4' ∈ K4 and T5' ∈ K5!
  have hK4_card1 : K4.card = 1 := by dsimp only [m4m1] at hm4_eq1; omega
  have hK5_card1 : K5.card = 1 := by dsimp only [m5m1] at hm5_eq1; omega
  obtain ⟨T4', hK4_eq⟩ := card_eq_one.mp hK4_card1
  obtain ⟨T5', hK5_eq⟩ := card_eq_one.mp hK5_card1
  -- Show q3 ∈ T4', q1 ∈ T5', and T4' ∩ N has size 2, T5' ∩ N has size 2
  have hT4'_mem : T4' ∈ K4 := hK4_eq ▸ mem_singleton_self T4'
  have hT5'_mem : T5' ∈ K5 := hK5_eq ▸ mem_singleton_self T5'
  have hq3_T4' : q3 ∈ T4' := by
    have h := ht4_eq_K4 q3 (mem_union_right N hq3_R5)
    rw [hq3_t4, hK4_eq] at h
    by_contra hnot; rw [filter_singleton, if_neg hnot, card_empty] at h; norm_num at h
  have hq1_T5' : q1 ∈ T5' := by
    have h := ht5_eq_K5 q1 (mem_union_right N hq1_R4)
    rw [hq1_t5, hK5_eq] at h
    by_contra hnot; rw [filter_singleton, if_neg hnot, card_empty] at h; norm_num at h
  -- For u ∈ N, in4 u = t4 u and in5 u = t5 u!
  have hN_s4_ub : ∀ u ∈ N, in4 u * tdF u - o4 u ≤ 2 * t4 u + (if t4 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) := fun u hu => by
    obtain ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩ := hN_v u hu
    have ha40 := ha4_zero u (mem_union_left R5 hu)
    dsimp only [in4, o4]; rcases ht4 with h | h <;> rw [h, ha40] <;> (try split_ifs) <;> omega
  have hN_s5_ub : ∀ u ∈ N, in5 u * tdF u - o5 u ≤ 2 * t5 u + (if t5 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) := fun u hu => by
    obtain ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩ := hN_v u hu
    have ha50 := ha5_zero u (mem_union_left R4 hu)
    dsimp only [in5, o5]; rcases ht5 with h | h <;> rw [h, ha50] <;> (try split_ifs) <;> omega
  -- Also no u ∈ N has t4 u = 1 ∧ t5 u = 1 ∧ pF u = 1 (since then tdF = 3, td = 5, 2*5 + 1 + 1 = 12 > 11!)
  have hN_no_both : ∀ u ∈ N, (if t4 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) +
      (if t5 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) ≤ pF u := fun u hu => by
    obtain ⟨h0, h4, hp, ht4, ha4, hin4, ht5, ha5, hin5, hge2, hle5, hbud⟩ := hN_v u hu
    have ha40 := ha4_zero u (mem_union_left R5 hu); have ha50 := ha5_zero u (mem_union_left R4 hu)
    rcases ht4 with h | h <;> rcases ht5 with h' | h' <;> split_ifs <;> omega
  -- Now s4 - o4 <= 4 + #N_{t4=1, pF=1} + (7 - tdF q4) <= 10 + #N_{t4=1, pF=1},
  -- and s5 - o5 <= 4 + #N_{t5=1, pF=1} + (7 - tdF q2) <= 10 + #N_{t5=1, pF=1}!
  have hs4_n : ∑ u ∈ N, (in4 u * tdF u - o4 u) ≤ 4 + ∑ u ∈ N, (if t4 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) := by
    have h1 := sum_le_sum hN_s4_ub
    rw [sum_add_distrib, ← mul_sum] at h1
    have ht4N : ∑ u ∈ N, t4 u = 2 := by linarith [hsum_t4, ht4R5_eq1, hm4_eq1]
    linarith
  have hs5_n : ∑ u ∈ N, (in5 u * tdF u - o5 u) ≤ 4 + ∑ u ∈ N, (if t5 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) := by
    have h1 := sum_le_sum hN_s5_ub
    rw [sum_add_distrib, ← mul_sum] at h1
    have ht5N : ∑ u ∈ N, t5 u = 2 := by linarith [hsum_t5, ht5R4_eq1, hm5_eq1]
    linarith
  have hsum_R4_tdF : ∑ r ∈ R4, tdF r = tdF q1 + tdF q2 := by rw [hR4_q, sum_pair hq12]
  have hsum_R5_tdF : ∑ r ∈ R5, tdF r = tdF q3 + tdF q4 := by rw [hR5_q, sum_pair hq34]
  have hsum_R5_in4 : ∑ r ∈ R5, in4 r * tdF r = tdF q3 := by
    rw [hR5_q, sum_pair hq34]
    have ha3 := ha4_zero q3 (mem_union_right N hq3_R5)
    have ha4 := ha4_zero q4 (mem_union_right N hq4_R5)
    dsimp only [in4]; rw [hq3_t4, hq4_t4, ha3, ha4]; ring
  have hsum_R4_in5 : ∑ r ∈ R4, in5 r * tdF r = tdF q1 := by
    rw [hR4_q, sum_pair hq12]
    have ha1 := ha5_zero q1 (mem_union_right N hq1_R4)
    have ha2 := ha5_zero q2 (mem_union_right N hq2_R4)
    dsimp only [in5]; rw [hq1_t5, hq2_t5, ha1, ha2]; ring
  have hboth_le_PN : (∑ u ∈ N, if t4 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) +
      (∑ u ∈ N, if t5 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) ≤ 2 := by
    have h1 := sum_le_sum hN_no_both
    rw [sum_add_distrib] at h1; dsimp only [PN] at hPN2; linarith
  rw [sum_sub_distrib] at hs4_n hs5_n
  -- Hence tdF q4 = 1, tdF q2 = 1, tdF q1 + tdF q3 = 5, so tdF q1 = 3 ∨ tdF q3 = 3!
  have hq4_eq1 : tdF q4 = 1 := by linarith [hmF_le_s4, hmF_le_s5, hs4_n, hs5_n, hsum_R4_tdF, hsum_R5_tdF, hsum_R5_in4, hsum_R4_in5, hboth_le_PN, hsumR_tdF, hmF_eq11, hq2_tdF, hq4_tdF]
  have hq2_eq1 : tdF q2 = 1 := by linarith [hmF_le_s4, hmF_le_s5, hs4_n, hs5_n, hsum_R4_tdF, hsum_R5_tdF, hsum_R5_in4, hsum_R4_in5, hboth_le_PN, hsumR_tdF, hmF_eq11, hq2_tdF, hq4_tdF]
  have hq1_le3 : tdF q1 ≤ 3 := by have := (hR4_v q1 hq1_R4).2.2.2.2.2.2.1; omega
  have hq3_le3 : tdF q3 ≤ 3 := by have := (hR5_v q3 hq3_R5).2.2.2.2.2.2.1; omega
  have hq1_add_q3 : tdF q1 + tdF q3 = 5 := by linarith [hsumR_tdF, hsum_R4_tdF, hsum_R5_tdF, hq2_eq1, hq4_eq1]
  -- Also every u ∈ N with t4 u = 1 has pF u = 0 or pF u = 1 (exactly one of each!), and same for t5!
  have hc4_pF1 : ∑ u ∈ N, (if t4 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) = 1 := by
    linarith [hmF_le_s4, hmF_le_s5, hs4_n, hs5_n, hsum_R4_tdF, hsum_R5_tdF, hsum_R5_in4, hsum_R4_in5, hboth_le_PN, hsumR_tdF, hmF_eq11, hq2_eq1, hq4_eq1]
  have hc5_pF1 : ∑ u ∈ N, (if t5 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0) = 1 := by
    linarith [hmF_le_s4, hmF_le_s5, hs4_n, hs5_n, hsum_R4_tdF, hsum_R5_tdF, hsum_R5_in4, hsum_R4_in5, hboth_le_PN, hsumR_tdF, hmF_eq11, hq2_eq1, hq4_eq1]
  -- Also no u ∈ N has BOTH t4 u = 1 AND t5 u = 1!
  have hT4'_T5'_disj_N : ∀ u ∈ N, ¬ (t4 u = 1 ∧ t5 u = 1) := fun u hu ⟨ht4u, ht5u⟩ => by
    -- If t4 u = 1 and t5 u = 1, then tdF u <= 2 (from budget), so pF u >= 2 => PN = 2 forces all other u' to have pF = 0!
    -- That makes hc4_pF1 = 0, contradicting hc4_pF1 = 1!
    obtain ⟨h0, h4, hp, _, _, _, _, _, _, _, _, hbud⟩ := hN_v u hu
    have ha40 := ha4_zero u (mem_union_left R5 hu); have ha50 := ha5_zero u (mem_union_left R4 hu)
    have hp2 : 2 ≤ pF u := by omega
    have hother0 : ∀ x ∈ N, x ≠ u → pF x = 0 := fun x hx hxu => by
      have hnn : ∀ y ∈ N, 0 ≤ pF y := fun y _ => Int.ofNat_nonneg _
      have hsub : ∑ y ∈ N.erase u, pF y = PN - pF u := by
        have := add_sum_erase N pF hu; dsimp only [PN]; linarith
      have hsum_le0 : ∑ y ∈ N.erase u, pF y ≤ 0 := by omega
      have hsum_ge0 : 0 ≤ ∑ y ∈ N.erase u, pF y := sum_nonneg fun y hy => hnn y (mem_of_mem_erase hy)
      exact (sum_eq_zero_iff_of_nonneg (fun y hy => hnn y (mem_of_mem_erase hy))).mp (by omega) x (mem_erase.mpr ⟨hxu, hx⟩)
    have hzero : ∑ x ∈ N, (if t4 x = 1 ∧ pF x = 1 then (1 : ℤ) else 0) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      by_cases hxu : x = u
      · subst hxu; rw [if_neg]; omega
      · rw [if_neg]; have := hother0 x hx hxu; omega
    omega
  -- Symmetric helper: if q1 has tdF q1 = 3 (so td q1 = 5), then q1 shares an F0-triple T* with some x ∈ T4' \ {v2}
  -- (where v2 is the unique u ∈ N with t4 u = 1 and tdF u = 4), giving +1 extra overcount in s4 => 11 <= 10!
  -- Same symmetrically if q3 has tdF q3 = 3!
  have hcontra_q1 : tdF q1 = 3 → False := fun hq1_3 => by
    -- td K q1 = 5 (since tdF = 3, t4 = 1, t5 = 1)
    have htd_q1 : td K q1 = 5 := by
      have := htd_split q1; obtain ⟨h1, _⟩ := hR4_t4 q1 hq1_R4; omega
    -- T4' has 3 points: q3 (in R5), v1 (in N, pF=1, tdF=3), v2 (in N, pF=0, tdF=4)
    -- Every x ∈ T4' is distinct from q1, q2, v0, and NOT in T5'!
    have hT4'_K : T4' ∈ K := (mem_filter.mp (mem_erase.mp hT4'_mem).2).1
    have hT5'_K : T5' ∈ K := (mem_filter.mp (mem_erase.mp hT5'_mem).2).1
    have hT4'_c4 : c3 ⟨T4', hT4'_K⟩ = c4 := (mem_filter.mp (mem_erase.mp hT4'_mem).2).2.2
    have hT5'_c5 : c3 ⟨T5', hT5'_K⟩ = c5 := (mem_filter.mp (mem_erase.mp hT5'_mem).2).2.2
    have hT4'_disj_T5' : Disjoint T4' T5' := by
      rw [disjoint_left]; intro x hx4 hx5
      have hx_notT4 : x ∉ T4 := fun h =>
        hc3 ⟨T4', hT4'_K⟩ A4 (fun h' => (mem_erase.mp hT4'_mem).1 (congrArg Subtype.val h')) ⟨x, mem_inter.mpr ⟨hx4, h⟩⟩ hT4'_c4
      have hx_notT5 : x ∉ T5 := fun h =>
        hc3 ⟨T5', hT5'_K⟩ A5 (fun h' => (mem_erase.mp hT5'_mem).1 (congrArg Subtype.val h')) ⟨x, mem_inter.mpr ⟨hx5, h⟩⟩ hT5'_c5
      have hxN : x ∈ N := by
        have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
        rcases mem_union.mp hxu with h1 | h5
        · rcases mem_union.mp h1 with h2 | h4
          · rcases mem_union.mp h2 with hv0 | hN
            · exact absurd (mem_singleton.mp hv0 ▸ hT4_mem.2) hx_notT4
            · exact hN
          · exact absurd (mem_erase.mp h4).2 hx_notT4
        · exact absurd (mem_erase.mp h5).2 hx_notT5
      exact hT4'_T5'_disj_N x hxN
        ⟨by simp [t4, mem_tCols_iff.mpr ⟨⟨T4', hT4'_K⟩, hx4, hT4'_c4⟩],
         by simp [t5, mem_tCols_iff.mpr ⟨⟨T5', hT5'_K⟩, hx5, hT5'_c5⟩]⟩
    -- At most 1 vertex in Fin 12 \ {q1} is NOT covered by a triple through q1 (since pd_L q1 = 11 - 2*5 = 1)!
    -- Let C := {x ∈ T4' | ∃ T ∈ KF, q1 ∈ T ∧ x ∈ T}. Show C.card >= 2!
    let C := T4'.filter fun x => ∃ T ∈ KF, q1 ∈ T ∧ x ∈ T
    have hC_ge2 : 2 ≤ C.card := by
      have hrel := hrel_K q1
      rw [htd_q1] at hrel
      -- At most 1 x ∈ T4' has {q1, x} covered by a 2-block in L!
      have hmiss_le1 : (T4' \ C).card ≤ 1 := by
        by_contra hge2; push Not at hge2
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp hge2
        have hget2 : ∀ x ∈ T4' \ C, ∃ e ∈ L, e.card = 2 ∧ q1 ∈ e ∧ x ∈ e := fun x hx => by
          have hxT4' := (mem_sdiff.mp hx).1
          have hxnotC := (mem_sdiff.mp hx).2
          have hxq1 : x ≠ q1 := fun h => disjoint_left.mp hT4'_disj_T5' hxT4' (h ▸ hq1_T5')
          obtain ⟨b, hbL, hq1b, hxb⟩ := hcov q1 x hxq1.symm
          have hb_notK : b ∉ K := fun hbK => by
            -- If b ∈ K: b cannot be T4 (x ∈ T4' disjoint from T4!), cannot be T5' (x ∈ T4' disjoint from T5'!),
            -- cannot have color c4 (shares q1 with T4!) or c5 (shares q1 with T5'!) => so b ∈ KF!
            have hneT4 : b ≠ T4 := fun h =>
              hc3 ⟨T4', hT4'_K⟩ A4 (fun h' => (mem_erase.mp hT4'_mem).1 (congrArg Subtype.val h'))
                ⟨x, mem_inter.mpr ⟨hxT4', by dsimp only [A4]; rw [← h]; exact hxb⟩⟩ hT4'_c4
            have hneT5' : b ≠ T5' := fun h => disjoint_left.mp hT4'_disj_T5' hxT4' (h ▸ hxb)
            have hnot4 : c3 ⟨b, hbK⟩ ≠ c4 := fun h =>
              hc3 ⟨b, hbK⟩ A4 (fun h' => hneT4 (congrArg Subtype.val h'))
                ⟨q1, mem_inter.mpr ⟨hq1b, (mem_erase.mp hq1_R4).2⟩⟩ h
            have hnot5 : c3 ⟨b, hbK⟩ ≠ c5 := fun h =>
              hc3 ⟨b, hbK⟩ ⟨T5', hT5'_K⟩ (fun h' => hneT5' (congrArg Subtype.val h'))
                ⟨q1, mem_inter.mpr ⟨hq1b, hq1_T5'⟩⟩ (h.trans hT5'_c5.symm)
            have hbKF : b ∈ KF := mem_filter.mpr ⟨hbK, hbK, mem_sdiff.mpr ⟨mem_univ _, by simp [hnot4, hnot5]⟩⟩
            exact hxnotC (mem_filter.mpr ⟨hxT4', b, hbKF, hq1b, hxb⟩)
          have hsz := hsize b hbL; have hup := hupper b hbL
          exact ⟨b, hbL, by by_contra h2; exact hb_notK ((hK_mem b).mpr ⟨hbL, by omega⟩), hq1b, hxb⟩
        obtain ⟨e1, he1L, he12, hq1e1, hx1e1⟩ := hget2 x1 hx1
        obtain ⟨e2, he2L, he22, hq1e2, hx2e2⟩ := hget2 x2 hx2
        have he12_ne : e1 ≠ e2 := fun h => by
          have hsub : ({q1, x1, x2} : Blk) ⊆ e1 := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact hq1e1
            · rcases mem_insert.mp hy with rfl | hy
              · exact hx1e1
              · rw [mem_singleton.mp hy]; exact h ▸ hx2e2
          have hq1x1 : q1 ≠ x1 := fun heq => disjoint_left.mp hT4'_disj_T5' (mem_sdiff.mp hx1).1 (heq ▸ hq1_T5')
          have hq1x2 : q1 ≠ x2 := fun heq => disjoint_left.mp hT4'_disj_T5' (mem_sdiff.mp hx2).1 (heq ▸ hq1_T5')
          have h3 : 3 ≤ e1.card := by
            have := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hq1x1, hq1x2]), card_pair hx12] at this; exact this
          omega
        have h2 := card_le_card (show ({e1, e2} : Spc) ⊆ L.filter fun e => e.card = 2 ∧ q1 ∈ e by
          intro e he; rcases mem_insert.mp he with rfl | he
          · exact mem_filter.mpr ⟨he1L, he12, hq1e1⟩
          · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨he2L, he22, hq1e2⟩)
        rw [card_pair he12_ne] at h2; omega
      have hsub : C ⊆ T4' := filter_subset _ _
      have hcard := card_sdiff_add_card_eq_card hsub
      rw [hK3 T4' hT4'_K] at hcard; omega
    -- At most 1 vertex of C can be in O4 = {u ∈ N | tdF u = 4 ∧ t4 u = 1}!
    let O4 := N.filter fun u => tdF u = 4 ∧ t4 u = 1
    have hO4_le1 : O4.card ≤ 1 := by
      -- Two vertices in N have t4 = 1; exactly 1 has pF = 1 (so tdF = 3), so at most 1 has tdF = 4!
      have h1 : (N.filter fun u => t4 u = 1).card = 2 := by
        have ht4N : ∑ u ∈ N, t4 u = 2 := by linarith [hsum_t4, ht4R5_eq1, hm4_eq1]
        have heq : ((N.filter fun u => t4 u = 1).card : ℤ) = ∑ u ∈ N, t4 u := by
          rw [← sum_boole]; refine sum_congr rfl fun u hu => ?_
          rcases (hN_v u hu).2.2.2.1 with h | h <;> simp [h]
        omega
      have h2 : (N.filter fun u => t4 u = 1 ∧ pF u = 1).card = 1 := by
        have heq : ((N.filter fun u => t4 u = 1 ∧ pF u = 1).card : ℤ) =
            ∑ u ∈ N, if t4 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0 := by
          rw [← sum_boole]
        omega
      have hsub : O4 ∪ (N.filter fun u => t4 u = 1 ∧ pF u = 1) ⊆ N.filter fun u => t4 u = 1 := by
        intro u hu; rcases mem_union.mp hu with h | h
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
      have hd : Disjoint O4 (N.filter fun u => t4 u = 1 ∧ pF u = 1) := by
        rw [disjoint_left]; intro u h1 h2
        have hp := (hN_v u (mem_filter.mp h1).1).2.2.1
        have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.2; omega
      have hle := card_le_card hsub; rw [card_union_of_disjoint hd, h1, h2] at hle; omega
    -- Wait: we ONLY need O4.card <= 1! Let us pick x* ∈ C \ O4!
    have hC_sdiff_ne : (C \ O4).Nonempty := by
      have hle : (C ∩ O4).card ≤ O4.card := card_le_card inter_subset_right
      have h1 := card_sdiff_add_card_inter C O4
      exact card_pos.mp (by omega)
    obtain ⟨x_star, hx_star⟩ := hC_sdiff_ne
    obtain ⟨hxC, hx_notO4⟩ := mem_sdiff.mp hx_star
    obtain ⟨hxT4', T_star, hT_star_KF, hq1_Ts, hx_Ts⟩ := mem_filter.mp hxC
    -- T_star contains q1 ∈ R4 (⊆ V4) AND x_star ∈ T4' (⊆ V4, x_star ∉ O4)!
    -- Moreover, NO u ∈ O4 can belong to T_star! Because O4 ⊆ T4' (every u ∈ O4 has t4 u = 1, and K4 = {T4'}!),
    -- so if u ∈ T_star ∩ O4, then {u, x_star} ⊆ T_star ∩ T4' (with u ≠ x_star since x_star ∉ O4!), contradicting linearity!
    have hTs_no_O4 : ∀ u ∈ O4, u ∉ T_star := fun u hu huTs => by
      have huN := (mem_filter.mp hu).1
      have huT4' : u ∈ T4' := by
        have h := ht4_eq_K4 u (mem_union_left R5 huN)
        rw [(mem_filter.mp hu).2.2, hK4_eq] at h
        by_contra hnot; rw [filter_singleton, if_neg hnot, card_empty] at h; norm_num at h
      have hne_ux : u ≠ x_star := fun h => hx_notO4 (h ▸ hu)
      have hsub : ({u, x_star} : Blk) ⊆ T_star ∩ T4' := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨huTs, huT4'⟩
        · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hx_Ts, hxT4'⟩
      have hne_T : T_star ≠ T4' := fun h => by
        have h1 := (mem_filter.mp hT_star_KF).2.2
        subst h; rw [hT4'_c4] at h1; exact (mem_sdiff.mp h1).2 (mem_insert_self c4 {c5})
      have h2 := card_le_card hsub; rw [card_pair hne_ux] at h2
      have := hKlin T_star (mem_filter.mp hT_star_KF).1 T4' hT4'_K hne_T; omega
    -- Hence T_star has (O4.filter ...).card = 0, YET (T_star ∩ V4).card >= 2 (contains q1 and x_star)!
    -- Re-run the s4 double count with +1 at T_star => mF + 1 <= s4 - o4 <= 11 => 12 <= 11!
    have hTs_V4_ge2 : 2 ≤ (T_star ∩ V4).card := by
      have hq1_V4 : q1 ∈ V4 := mem_filter.mpr ⟨mem_univ _, (hin4_iff q1).mp (by obtain ⟨h1, h2⟩ := hR4_t4 q1 hq1_R4; dsimp only [in4]; omega)⟩
      have hx_V4 : x_star ∈ V4 := mem_filter.mpr ⟨mem_univ _, mem_usedCols_iff.mpr (Or.inl ⟨⟨T4', hT4'_K⟩, hxT4', hT4'_c4⟩)⟩
      have hne : q1 ≠ x_star := fun h => disjoint_left.mp hT4'_disj_T5' hxT4' (h ▸ hq1_T5')
      have hsub : ({q1, x_star} : Blk) ⊆ T_star ∩ V4 := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨hq1_Ts, hq1_V4⟩
        · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hx_Ts, hx_V4⟩
      have := card_le_card hsub; rwa [card_pair hne] at this
    have hperT : ∀ T ∈ KF, 1 + ((O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℤ) +
        (if T = T_star then (1 : ℤ) else 0) ≤ ((T ∩ V4).card : ℤ) := by
      intro T hT
      by_cases hTs : T = T_star
      · rw [hTs, if_pos rfl]
        have hemp : O4.filter (fun u => u ∈ T_star ∧ (T_star ∩ R4).Nonempty) = ∅ := by
          ext u; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hu huT _; exact hTs_no_O4 u hu huT
        rw [hemp, card_empty]; omega
      · rw [if_neg hTs, add_zero]
        by_cases hR : (T ∩ R4).Nonempty
        · obtain ⟨r, hr⟩ := hR
          have hrV4 : r ∈ T ∩ V4 := mem_inter.mpr ⟨(mem_inter.mp hr).1,
            mem_filter.mpr ⟨mem_univ _, (hin4_iff r).mp (by obtain ⟨h1, h2⟩ := hR4_t4 r (mem_inter.mp hr).2; dsimp only [in4]; omega)⟩⟩
          have hsub : insert r (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty) ⊆ T ∩ V4 := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact hrV4
            · obtain ⟨huO, huT, _⟩ := mem_filter.mp hx
              have ha4_nn : 0 ≤ a4 x := by dsimp only [a4]; split_ifs <;> omega
              have hin1 : in4 x = 1 := by have := hin4_le1 x; have := (mem_filter.mp huO).2.2; dsimp only [in4] at *; omega
              exact mem_inter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, (hin4_iff x).mp hin1⟩⟩
          have hr_not : r ∉ O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty := fun h =>
            disjoint_left.mp hN_R4_disj (mem_filter.mp (mem_filter.mp h).1).1 (mem_inter.mp hr).2
          have hle := card_le_card hsub; rw [card_insert_of_notMem hr_not] at hle; omega
        · have hemp : O4.filter (fun u => u ∈ T ∧ (T ∩ R4).Nonempty) = ∅ := by ext u; simp [hR]
          rw [hemp, card_empty]
          obtain ⟨x, hxT, hxV⟩ := hKF_hits_col c4 T hT
          have hpos : 1 ≤ (T ∩ V4).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_filter.mpr ⟨mem_univ _, hxV⟩⟩⟩
          omega
    have hsum_o4 : ∑ u ∈ N, o4 u ≤ ∑ T ∈ KF, ((O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℤ) := by
      have hL : ∑ u ∈ N, o4 u = 2 * (O4.card : ℤ) := by dsimp only [o4, O4]; rw [← sum_filter]; simp [mul_comm]
      have hR : ∑ T ∈ KF, (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card =
          ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := by
        calc ∑ T ∈ KF, (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card
            = ∑ T ∈ KF, ∑ u ∈ O4, if u ∈ T ∧ (T ∩ R4).Nonempty then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
          _ = ∑ u ∈ O4, ∑ T ∈ KF, if u ∈ T ∧ (T ∩ R4).Nonempty then 1 else 0 := sum_comm
          _ = ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := sum_congr rfl fun _ _ => (card_filter ..).symm
      have hge2 : ∀ u ∈ O4, 2 ≤ (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := fun u hu => by
        obtain ⟨huN, htdF4, ht41⟩ := mem_filter.mp hu
        rw [← hR4_card]
        refine card_le_card_of_injOn (fun r => if h : r ∈ R4 then Classical.choose (ho4_cover u huN htdF4 ht41 r h) else ∅) ?_ ?_
        · intro r hr
          have hr' : r ∈ R4 := mem_coe.mp hr; simp only [dif_pos hr']
          obtain ⟨hTKF, huT, hrT⟩ := Classical.choose_spec (ho4_cover u huN htdF4 ht41 r hr')
          exact mem_coe.mpr (mem_filter.mpr ⟨hTKF, huT, ⟨r, mem_inter.mpr ⟨hrT, hr'⟩⟩⟩)
        · intro r1 h1 r2 h2 heq
          have h1' : r1 ∈ R4 := mem_coe.mp h1; have h2' : r2 ∈ R4 := mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          let T := Classical.choose (ho4_cover u huN htdF4 ht41 r1 h1')
          have hT1s : T ∈ KF ∧ u ∈ T ∧ r1 ∈ T := Classical.choose_spec (ho4_cover u huN htdF4 ht41 r1 h1')
          have hT1 := hT1s.1; have hu1 := hT1s.2.1; have hr1 := hT1s.2.2
          obtain ⟨_, _, hr2⟩ := Classical.choose_spec (ho4_cover u huN htdF4 ht41 r2 h2')
          have hr2' : r2 ∈ T := by dsimp only [T]; rw [heq]; exact hr2
          by_contra hne
          have hsub : ({r1, r2} : Blk) ⊆ T ∩ T4 := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_inter.mpr ⟨hr1, (mem_erase.mp h1').2⟩
            · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hr2', (mem_erase.mp h2').2⟩
          have hneT : T ≠ T4 := fun h => disjoint_left.mp hN_R4_disj huN (mem_erase.mpr ⟨(mem_filter.mp huN).2.1, h ▸ hu1⟩)
          have h2c := card_le_card hsub; rw [card_pair hne] at h2c
          have := hKlin T (mem_filter.mp hT1).1 T4 hT4_mem.1 hneT; omega
      have htot : 2 * O4.card ≤ ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := by
        calc 2 * O4.card = ∑ _ ∈ O4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ O4, (KF.filter fun T => u ∈ T ∧ (T ∩ R4).Nonempty).card := sum_le_sum hge2
      rw [hL]
      have : ∑ T ∈ KF, ((O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℤ) =
          ((∑ T ∈ KF, (O4.filter fun u => u ∈ T ∧ (T ∩ R4).Nonempty).card : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hR]; omega
    have htot := sum_le_sum hperT
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq' KF T_star,
      if_pos hT_star_KF, hs4_double] at htot
    dsimp only [mF] at hmF_eq11
    linarith [htot, hsum_o4, hs4_n, hsum_R4_tdF, hsum_R5_in4, hsumR_tdF, hsum_R5_tdF, hq4_eq1, hc4_pF1]
  have hcontra_q3 : tdF q3 = 3 → False := fun hq3_3 => by
    have htd_q3 : td K q3 = 5 := by
      have := htd_split q3; obtain ⟨h1, _⟩ := hR5_t5 q3 hq3_R5; omega
    have hT4'_K : T4' ∈ K := (mem_filter.mp (mem_erase.mp hT4'_mem).2).1
    have hT5'_K : T5' ∈ K := (mem_filter.mp (mem_erase.mp hT5'_mem).2).1
    have hT4'_c4 : c3 ⟨T4', hT4'_K⟩ = c4 := (mem_filter.mp (mem_erase.mp hT4'_mem).2).2.2
    have hT5'_c5 : c3 ⟨T5', hT5'_K⟩ = c5 := (mem_filter.mp (mem_erase.mp hT5'_mem).2).2.2
    have hT4'_disj_T5' : Disjoint T4' T5' := by
      rw [disjoint_left]; intro x hx4 hx5
      have hx_notT4 : x ∉ T4 := fun h =>
        hc3 ⟨T4', hT4'_K⟩ A4 (fun h' => (mem_erase.mp hT4'_mem).1 (congrArg Subtype.val h')) ⟨x, mem_inter.mpr ⟨hx4, h⟩⟩ hT4'_c4
      have hx_notT5 : x ∉ T5 := fun h =>
        hc3 ⟨T5', hT5'_K⟩ A5 (fun h' => (mem_erase.mp hT5'_mem).1 (congrArg Subtype.val h')) ⟨x, mem_inter.mpr ⟨hx5, h⟩⟩ hT5'_c5
      have hxN : x ∈ N := by
        have hxu : x ∈ ({v₀} : Finset Pt) ∪ N ∪ R4 ∪ R5 := hpart_univ.symm ▸ mem_univ x
        rcases mem_union.mp hxu with h1 | h5
        · rcases mem_union.mp h1 with h2 | h4
          · rcases mem_union.mp h2 with hv0 | hN
            · exact absurd (mem_singleton.mp hv0 ▸ hT4_mem.2) hx_notT4
            · exact hN
          · exact absurd (mem_erase.mp h4).2 hx_notT4
        · exact absurd (mem_erase.mp h5).2 hx_notT5
      exact hT4'_T5'_disj_N x hxN
        ⟨by simp [t4, mem_tCols_iff.mpr ⟨⟨T4', hT4'_K⟩, hx4, hT4'_c4⟩],
         by simp [t5, mem_tCols_iff.mpr ⟨⟨T5', hT5'_K⟩, hx5, hT5'_c5⟩]⟩
    let C := T5'.filter fun x => ∃ T ∈ KF, q3 ∈ T ∧ x ∈ T
    have hC_ge2 : 2 ≤ C.card := by
      have hrel := hrel_K q3
      rw [htd_q3] at hrel
      have hmiss_le1 : (T5' \ C).card ≤ 1 := by
        by_contra hge2; push Not at hge2
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp hge2
        have hget2 : ∀ x ∈ T5' \ C, ∃ e ∈ L, e.card = 2 ∧ q3 ∈ e ∧ x ∈ e := fun x hx => by
          have hxT5' := (mem_sdiff.mp hx).1
          have hxnotC := (mem_sdiff.mp hx).2
          have hxq3 : x ≠ q3 := fun h => disjoint_left.mp hT4'_disj_T5' (h ▸ hq3_T4') hxT5'
          obtain ⟨b, hbL, hq3b, hxb⟩ := hcov q3 x hxq3.symm
          have hb_notK : b ∉ K := fun hbK => by
            have hneT5 : b ≠ T5 := fun h =>
              hc3 ⟨T5', hT5'_K⟩ A5 (fun h' => (mem_erase.mp hT5'_mem).1 (congrArg Subtype.val h'))
                ⟨x, mem_inter.mpr ⟨hxT5', by dsimp only [A5]; rw [← h]; exact hxb⟩⟩ hT5'_c5
            have hneT4' : b ≠ T4' := fun h => disjoint_left.mp hT4'_disj_T5' (h ▸ hxb) hxT5'
            have hnot5 : c3 ⟨b, hbK⟩ ≠ c5 := fun h =>
              hc3 ⟨b, hbK⟩ A5 (fun h' => hneT5 (congrArg Subtype.val h'))
                ⟨q3, mem_inter.mpr ⟨hq3b, (mem_erase.mp hq3_R5).2⟩⟩ h
            have hnot4 : c3 ⟨b, hbK⟩ ≠ c4 := fun h =>
              hc3 ⟨b, hbK⟩ ⟨T4', hT4'_K⟩ (fun h' => hneT4' (congrArg Subtype.val h'))
                ⟨q3, mem_inter.mpr ⟨hq3b, hq3_T4'⟩⟩ (h.trans hT4'_c4.symm)
            have hbKF : b ∈ KF := mem_filter.mpr ⟨hbK, hbK, mem_sdiff.mpr ⟨mem_univ _, by simp [hnot4, hnot5]⟩⟩
            exact hxnotC (mem_filter.mpr ⟨hxT5', b, hbKF, hq3b, hxb⟩)
          have hsz := hsize b hbL; have hup := hupper b hbL
          exact ⟨b, hbL, by by_contra h2; exact hb_notK ((hK_mem b).mpr ⟨hbL, by omega⟩), hq3b, hxb⟩
        obtain ⟨e1, he1L, he12, hq3e1, hx1e1⟩ := hget2 x1 hx1
        obtain ⟨e2, he2L, he22, hq3e2, hx2e2⟩ := hget2 x2 hx2
        have he12_ne : e1 ≠ e2 := fun h => by
          have hsub : ({q3, x1, x2} : Blk) ⊆ e1 := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact hq3e1
            · rcases mem_insert.mp hy with rfl | hy
              · exact hx1e1
              · rw [mem_singleton.mp hy]; exact h ▸ hx2e2
          have hq3x1 : q3 ≠ x1 := fun heq => disjoint_left.mp hT4'_disj_T5' (heq ▸ hq3_T4') (mem_sdiff.mp hx1).1
          have hq3x2 : q3 ≠ x2 := fun heq => disjoint_left.mp hT4'_disj_T5' (heq ▸ hq3_T4') (mem_sdiff.mp hx2).1
          have h3 : 3 ≤ e1.card := by
            have := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hq3x1, hq3x2]), card_pair hx12] at this; exact this
          omega
        have h2 := card_le_card (show ({e1, e2} : Spc) ⊆ L.filter fun e => e.card = 2 ∧ q3 ∈ e by
          intro e he; rcases mem_insert.mp he with rfl | he
          · exact mem_filter.mpr ⟨he1L, he12, hq3e1⟩
          · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨he2L, he22, hq3e2⟩)
        rw [card_pair he12_ne] at h2; omega
      have hsub : C ⊆ T5' := filter_subset _ _
      have hcard := card_sdiff_add_card_eq_card hsub
      rw [hK3 T5' hT5'_K] at hcard; omega
    let O5 := N.filter fun u => tdF u = 4 ∧ t5 u = 1
    have hO5_le1 : O5.card ≤ 1 := by
      have h1 : (N.filter fun u => t5 u = 1).card = 2 := by
        have ht5N : ∑ u ∈ N, t5 u = 2 := by linarith [hsum_t5, ht5R4_eq1, hm5_eq1]
        have heq : ((N.filter fun u => t5 u = 1).card : ℤ) = ∑ u ∈ N, t5 u := by
          rw [← sum_boole]; refine sum_congr rfl fun u hu => ?_
          rcases (hN_v u hu).2.2.2.2.2.2.1 with h | h <;> simp [h]
        omega
      have h2 : (N.filter fun u => t5 u = 1 ∧ pF u = 1).card = 1 := by
        have heq : ((N.filter fun u => t5 u = 1 ∧ pF u = 1).card : ℤ) =
            ∑ u ∈ N, if t5 u = 1 ∧ pF u = 1 then (1 : ℤ) else 0 := by rw [← sum_boole]
        omega
      have hsub : O5 ∪ (N.filter fun u => t5 u = 1 ∧ pF u = 1) ⊆ N.filter fun u => t5 u = 1 := by
        intro u hu; rcases mem_union.mp hu with h | h
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
      have hd : Disjoint O5 (N.filter fun u => t5 u = 1 ∧ pF u = 1) := by
        rw [disjoint_left]; intro u h1 h2
        have hp := (hN_v u (mem_filter.mp h1).1).2.2.1
        have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.2; omega
      have hle := card_le_card hsub; rw [card_union_of_disjoint hd, h1, h2] at hle; omega
    have hC_sdiff_ne : (C \ O5).Nonempty := by
      have hle : (C ∩ O5).card ≤ O5.card := card_le_card inter_subset_right
      have h1 := card_sdiff_add_card_inter C O5
      exact card_pos.mp (by omega)
    obtain ⟨x_star, hx_star⟩ := hC_sdiff_ne
    obtain ⟨hxC, hx_notO5⟩ := mem_sdiff.mp hx_star
    obtain ⟨hxT5', T_star, hT_star_KF, hq3_Ts, hx_Ts⟩ := mem_filter.mp hxC
    have hTs_no_O5 : ∀ u ∈ O5, u ∉ T_star := fun u hu huTs => by
      have huN := (mem_filter.mp hu).1
      have huT5' : u ∈ T5' := by
        have h := ht5_eq_K5 u (mem_union_left R4 huN)
        rw [(mem_filter.mp hu).2.2, hK5_eq] at h
        by_contra hnot; rw [filter_singleton, if_neg hnot, card_empty] at h; norm_num at h
      have hne_ux : u ≠ x_star := fun h => hx_notO5 (h ▸ hu)
      have hsub : ({u, x_star} : Blk) ⊆ T_star ∩ T5' := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨huTs, huT5'⟩
        · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hx_Ts, hxT5'⟩
      have hne_T : T_star ≠ T5' := fun h => by
        have h1 := (mem_filter.mp hT_star_KF).2.2
        subst h; rw [hT5'_c5] at h1; exact (mem_sdiff.mp h1).2 (mem_insert_of_mem (mem_singleton_self c5))
      have h2 := card_le_card hsub; rw [card_pair hne_ux] at h2
      have := hKlin T_star (mem_filter.mp hT_star_KF).1 T5' hT5'_K hne_T; omega
    have hTs_V5_ge2 : 2 ≤ (T_star ∩ V5).card := by
      have hq3_V5 : q3 ∈ V5 := mem_filter.mpr ⟨mem_univ _, (hin5_iff q3).mp (by obtain ⟨h1, h2⟩ := hR5_t5 q3 hq3_R5; dsimp only [in5]; omega)⟩
      have hx_V5 : x_star ∈ V5 := mem_filter.mpr ⟨mem_univ _, mem_usedCols_iff.mpr (Or.inl ⟨⟨T5', hT5'_K⟩, hxT5', hT5'_c5⟩)⟩
      have hne : q3 ≠ x_star := fun h => disjoint_left.mp hT4'_disj_T5' (h ▸ hq3_T4') hxT5'
      have hsub : ({q3, x_star} : Blk) ⊆ T_star ∩ V5 := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨hq3_Ts, hq3_V5⟩
        · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hx_Ts, hx_V5⟩
      have := card_le_card hsub; rwa [card_pair hne] at this
    have hperT : ∀ T ∈ KF, 1 + ((O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℤ) +
        (if T = T_star then (1 : ℤ) else 0) ≤ ((T ∩ V5).card : ℤ) := by
      intro T hT
      by_cases hTs : T = T_star
      · rw [hTs, if_pos rfl]
        have hemp : O5.filter (fun u => u ∈ T_star ∧ (T_star ∩ R5).Nonempty) = ∅ := by
          ext u; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hu huT _; exact hTs_no_O5 u hu huT
        rw [hemp, card_empty]; omega
      · rw [if_neg hTs, add_zero]
        by_cases hR : (T ∩ R5).Nonempty
        · obtain ⟨r, hr⟩ := hR
          have hrV5 : r ∈ T ∩ V5 := mem_inter.mpr ⟨(mem_inter.mp hr).1,
            mem_filter.mpr ⟨mem_univ _, (hin5_iff r).mp (by obtain ⟨h1, h2⟩ := hR5_t5 r (mem_inter.mp hr).2; dsimp only [in5]; omega)⟩⟩
          have hsub : insert r (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty) ⊆ T ∩ V5 := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact hrV5
            · obtain ⟨huO, huT, _⟩ := mem_filter.mp hx
              have ha5_nn : 0 ≤ a5 x := by dsimp only [a5]; split_ifs <;> omega
              have hin1 : in5 x = 1 := by have := hin5_le1 x; have := (mem_filter.mp huO).2.2; dsimp only [in5] at *; omega
              exact mem_inter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, (hin5_iff x).mp hin1⟩⟩
          have hr_not : r ∉ O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty := fun h =>
            disjoint_left.mp hN_R5_disj (mem_filter.mp (mem_filter.mp h).1).1 (mem_inter.mp hr).2
          have hle := card_le_card hsub; rw [card_insert_of_notMem hr_not] at hle; omega
        · have hemp : O5.filter (fun u => u ∈ T ∧ (T ∩ R5).Nonempty) = ∅ := by ext u; simp [hR]
          rw [hemp, card_empty]
          obtain ⟨x, hxT, hxV⟩ := hKF_hits_col c5 T hT
          have hpos : 1 ≤ (T ∩ V5).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_filter.mpr ⟨mem_univ _, hxV⟩⟩⟩
          omega
    have hsum_o5 : ∑ u ∈ N, o5 u ≤ ∑ T ∈ KF, ((O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℤ) := by
      have hL : ∑ u ∈ N, o5 u = 2 * (O5.card : ℤ) := by dsimp only [o5, O5]; rw [← sum_filter]; simp [mul_comm]
      have hR : ∑ T ∈ KF, (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card =
          ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := by
        calc ∑ T ∈ KF, (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card
            = ∑ T ∈ KF, ∑ u ∈ O5, if u ∈ T ∧ (T ∩ R5).Nonempty then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
          _ = ∑ u ∈ O5, ∑ T ∈ KF, if u ∈ T ∧ (T ∩ R5).Nonempty then 1 else 0 := sum_comm
          _ = ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := sum_congr rfl fun _ _ => (card_filter ..).symm
      have hge2 : ∀ u ∈ O5, 2 ≤ (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := fun u hu => by
        obtain ⟨huN, htdF4, ht51⟩ := mem_filter.mp hu
        rw [← hR5_card]
        refine card_le_card_of_injOn (fun r => if h : r ∈ R5 then Classical.choose (ho5_cover u huN htdF4 ht51 r h) else ∅) ?_ ?_
        · intro r hr
          have hr' : r ∈ R5 := mem_coe.mp hr; simp only [dif_pos hr']
          obtain ⟨hTKF, huT, hrT⟩ := Classical.choose_spec (ho5_cover u huN htdF4 ht51 r hr')
          exact mem_coe.mpr (mem_filter.mpr ⟨hTKF, huT, ⟨r, mem_inter.mpr ⟨hrT, hr'⟩⟩⟩)
        · intro r1 h1 r2 h2 heq
          have h1' : r1 ∈ R5 := mem_coe.mp h1; have h2' : r2 ∈ R5 := mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          let T := Classical.choose (ho5_cover u huN htdF4 ht51 r1 h1')
          have hT1s : T ∈ KF ∧ u ∈ T ∧ r1 ∈ T := Classical.choose_spec (ho5_cover u huN htdF4 ht51 r1 h1')
          have hT1 := hT1s.1; have hu1 := hT1s.2.1; have hr1 := hT1s.2.2
          obtain ⟨_, _, hr2⟩ := Classical.choose_spec (ho5_cover u huN htdF4 ht51 r2 h2')
          have hr2' : r2 ∈ T := by dsimp only [T]; rw [heq]; exact hr2
          by_contra hne
          have hsub : ({r1, r2} : Blk) ⊆ T ∩ T5 := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_inter.mpr ⟨hr1, (mem_erase.mp h1').2⟩
            · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hr2', (mem_erase.mp h2').2⟩
          have hneT : T ≠ T5 := fun h => disjoint_left.mp hN_R5_disj huN (mem_erase.mpr ⟨(mem_filter.mp huN).2.1, h ▸ hu1⟩)
          have h2c := card_le_card hsub; rw [card_pair hne] at h2c
          have := hKlin T (mem_filter.mp hT1).1 T5 hT5_mem.1 hneT; omega
      have htot : 2 * O5.card ≤ ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := by
        calc 2 * O5.card = ∑ _ ∈ O5, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ O5, (KF.filter fun T => u ∈ T ∧ (T ∩ R5).Nonempty).card := sum_le_sum hge2
      rw [hL]
      have : ∑ T ∈ KF, ((O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℤ) =
          ((∑ T ∈ KF, (O5.filter fun u => u ∈ T ∧ (T ∩ R5).Nonempty).card : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hR]; omega
    have htot := sum_le_sum hperT
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq' KF T_star,
      if_pos hT_star_KF, hs5_double] at htot
    dsimp only [mF] at hmF_eq11
    linarith [htot, hsum_o5, hs5_n, hsum_R5_tdF, hsum_R4_in5, hsumR_tdF, hsum_R4_tdF, hq2_eq1, hc5_pF1]
  rcases (show tdF q1 = 3 ∨ tdF q3 = 3 by omega) with h | h
  · exact hcontra_q1 h
  · exact hcontra_q3 h


private abbrev RC4Cond (tdA acA tdB acB pd dUu dWu aU aW : ℤ) (prot : Prop) : Prop :=
  0 ≤ tdA ∧ 0 ≤ acA ∧ tdA + acA ≤ 3 ∧
  0 ≤ tdB ∧ 0 ≤ acB ∧ tdB + acB ≤ 3 ∧
  2 ≤ tdA + tdB ∧ tdA + tdB ≤ 5 ∧
  0 ≤ pd ∧ pd + 2 * (tdA + tdB) ≤ 11 ∧ pd ≤ acA + acB + 6 ∧
  0 ≤ dUu ∧ dUu ≤ 2 ∧ 0 ≤ dWu ∧ dWu ≤ 2 ∧
  dUu + dWu + acA + acB ≤ pd ∧
  0 ≤ aU ∧ aU ≤ acA ∧ aU + dUu ≤ 2 ∧
  0 ≤ aW ∧ aW ≤ acB ∧ aW + dWu ≤ 2 ∧
  (prot ↔ 5 ≤ pd - (acA + acB)) ∧
  (1 ≤ dUu → tdB + acB = 3) ∧
  (1 ≤ dWu → tdA + acA = 3) ∧
  (1 ≤ aU → prot ∧ tdB + acB = 3) ∧
  (1 ≤ aW → prot ∧ tdA + acA = 3)

private lemma fC4_a {tdA acA tdB acB pd dUu dWu aU aW : ℤ} {prot : Prop} [Decidable prot]
    (h : RC4Cond tdA acA tdB acB pd dUu dWu aU aW prot) :
    8 - 4 * dUu - 4 * dWu - 5 * aU - 5 * aW +
    (if 1 ≤ dWu ∨ ¬ prot then (1 : ℤ) else -1) * (acA - aU) +
    (if 1 ≤ dUu ∨ ¬ prot then (1 : ℤ) else -1) * (acB - aW) ≥ 0 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, hprot, hdU, hdW, haU, haW⟩
  by_cases hp : prot
  · have h5p : 5 ≤ pd - (acA + acB) := hprot.mp hp
    by_cases hU : 1 ≤ dUu <;> by_cases hW : 1 ≤ dWu <;>
      by_cases hAU : 1 ≤ aU <;> by_cases hAW : 1 ≤ aW <;>
      simp only [hp, not_true_eq_false, or_false, hU, hW, ite_true, ite_false] <;>
      (try have := hdU hU) <;> (try have := hdW hW) <;>
      (try have := haU hAU) <;> (try have := haW hAW) <;> omega
  · have h4p : pd - (acA + acB) ≤ 4 := by
      have : ¬ (5 ≤ pd - (acA + acB)) := fun h' => hp (hprot.mpr h')
      omega
    have haU0 : aU = 0 := by by_contra hne; exact hp (haU (by omega)).1
    have haW0 : aW = 0 := by by_contra hne; exact hp (haW (by omega)).1
    simp only [hp, not_false_eq_true, or_true, ite_true, haU0, haW0]
    by_cases hU : 1 ≤ dUu <;> by_cases hW : 1 ≤ dWu <;>
      (try have := hdU hU) <;> (try have := hdW hW) <;> omega

private lemma fC4_b {tdA acA tdB acB pd dUu dWu aU aW : ℤ} {prot : Prop} [Decidable prot]
    (h : RC4Cond tdA acA tdB acB pd dUu dWu aU aW prot) :
    10 - 3 * dUu - 4 * dWu - 2 * aU - aW -
    2 * (if dUu ≤ 1 then (1 : ℤ) else 0) - 4 * (if dWu ≤ 1 then (1 : ℤ) else 0) +
    (if 1 ≤ dWu ∨ ¬ prot then (1 : ℤ) else -1) * (acA - aU) +
    (if 1 ≤ dUu ∨ ¬ prot then (1 : ℤ) else -1) * (acB - aW) ≥ 0 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, hprot, hdU, hdW, haU, haW⟩
  by_cases hp : prot
  · have h5p : 5 ≤ pd - (acA + acB) := hprot.mp hp
    by_cases hU : 1 ≤ dUu <;> by_cases hW : 1 ≤ dWu <;>
      by_cases hAU : 1 ≤ aU <;> by_cases hAW : 1 ≤ aW <;>
      simp only [hp, not_true_eq_false, or_false, hU, hW, ite_true, ite_false] <;>
      (try have := hdU hU) <;> (try have := hdW hW) <;>
      (try have := haU hAU) <;> (try have := haW hAW) <;> (try split_ifs) <;> omega
  · have h4p : pd - (acA + acB) ≤ 4 := by
      have : ¬ (5 ≤ pd - (acA + acB)) := fun h' => hp (hprot.mpr h')
      omega
    have haU0 : aU = 0 := by by_contra hne; exact hp (haU (by omega)).1
    have haW0 : aW = 0 := by by_contra hne; exact hp (haW (by omega)).1
    simp only [hp, not_false_eq_true, or_true, ite_true, haU0, haW0]
    by_cases hU : 1 ≤ dUu <;> by_cases hW : 1 ≤ dWu <;>
      (try have := hdU hU) <;> (try have := hdW hW) <;> (try split_ifs) <;> omega

/-- No 4 linear triples on a 6-element subset can be colored using only 3 colors. -/
private lemma no_four_linear_3col_on_six {K : Spc} {c3 : ↑K → Fin 6}
    (hc3 : ValidC3 K c3) (hK3 : ∀ a ∈ K, a.card = 3)
    (hKlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (S : Finset Pt) (hS6 : S.card = 6)
    (A : Finset (Fin 6)) (hA3 : A.card = 3)
    (H : Spc) (hHK : H ⊆ K) (hHsub : ∀ T ∈ H, T ⊆ S)
    (hHcol : ∀ T : ↑H, c3 ⟨T.1, hHK T.2⟩ ∈ A) :
    H.card ≤ 3 := by
  by_contra hge4; push Not at hge4
  have hnotinj : ¬ Set.InjOn (fun T : Blk => if h : T ∈ H then c3 ⟨T, hHK h⟩ else 0) (H : Set Blk) := by
    intro hinj
    have hle := card_le_card_of_injOn (fun T : Blk => if h : T ∈ H then c3 ⟨T, hHK h⟩ else 0)
      (fun T hT => by
        have hT' : T ∈ H := mem_coe.mp hT
        simp only [dif_pos hT']; exact mem_coe.mpr (hHcol ⟨T, hT'⟩))
      hinj
    omega
  unfold Set.InjOn at hnotinj; push Not at hnotinj
  obtain ⟨T1, hT1c, T2, hT2c, heq, hne12⟩ := hnotinj
  have hT1 : T1 ∈ H := mem_coe.mp hT1c; have hT2 : T2 ∈ H := mem_coe.mp hT2c
  simp only [dif_pos hT1, dif_pos hT2] at heq
  have hdisj : Disjoint T1 T2 := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hc3 ⟨T1, hHK hT1⟩ ⟨T2, hHK hT2⟩ (fun h => hne12 (congrArg Subtype.val h))
      (nonempty_iff_ne_empty.mpr hne_int) heq
  have hun : T1 ∪ T2 = S := eq_of_subset_of_card_le (union_subset (hHsub T1 hT1) (hHsub T2 hT2))
    (by rw [card_union_of_disjoint hdisj, hK3 T1 (hHK hT1), hK3 T2 (hHK hT2), hS6])
  have hrem_ne : (H \ {T1, T2}).Nonempty := by
    have hcard := card_sdiff_add_card_inter H {T1, T2}
    have hle2 : (H ∩ {T1, T2}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
    exact card_pos.mp (by omega)
  obtain ⟨T3, hT3s⟩ := hrem_ne
  obtain ⟨hT3, hT3_not⟩ := mem_sdiff.mp hT3s
  have hne31 : T3 ≠ T1 := fun h => hT3_not (h ▸ mem_insert_self T1 {T2})
  have hne32 : T3 ≠ T2 := fun h => hT3_not (by rw [h]; exact mem_insert_of_mem (mem_singleton_self T2))
  have h3sub : T3 = (T3 ∩ T1) ∪ (T3 ∩ T2) := by
    rw [← inter_union_distrib_left, hun, inter_eq_left.mpr (hHsub T3 hT3)]
  have h3le : T3.card ≤ (T3 ∩ T1).card + (T3 ∩ T2).card := by
    conv_lhs => rw [h3sub]
    exact card_union_le _ _
  have h1 := hKlin T3 (hHK hT3) T1 (hHK hT1) hne31
  have h2 := hKlin T3 (hHK hT3) T2 (hHK hT2) hne32
  have h3 := hK3 T3 (hHK hT3)
  omega

set_option maxHeartbeats 2000000 in
/-- Stage 2: from a cap-6 absorption state, find a cap-6 absorption state with no tight cycle. -/
private lemma exists_no_tight_cycle (L M K L2 : Spc)
    (hK_eq : K = L.filter fun a => 3 ≤ a.card)
    (hL2_eq : L2 = M.filter fun e => e.card = 2)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Pt, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hupper : ∀ a ∈ L, a.card ≤ 3)
    (h7 : ∀ v : Pt, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hML : M ⊆ L)
    (s₀ : State K L2) (hs₀ : ∀ v : Pt, pd L2 v - ac L2 s₀.1.2 v ≤ 6) :
    ∃ s : State K L2, (∀ v : Pt, pd L2 v - ac L2 s.1.2 v ≤ 6) ∧
      ∀ (len : ℕ) (hlen : 3 ≤ len) (v : Fin len → Pt),
        Function.Injective v →
        (∀ i : Fin len, pd L2 (v i) - ac L2 s.1.2 (v i) = 6) →
        (∀ i : Fin len, ∃ he : ({v i, v ⟨(i.1 + 1) % len, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 3) hlen)⟩} : Blk) ∈ L2,
          s.1.2 ⟨_, he⟩ = none) → False := by
  have hK_mem : ∀ a, a ∈ K ↔ a ∈ L ∧ 3 ≤ a.card := fun a => by rw [hK_eq, mem_filter]
  have hL2_mem : ∀ e, e ∈ L2 ↔ e ∈ M ∧ e.card = 2 := fun e => by rw [hL2_eq, mem_filter]
  have hK3 : ∀ a ∈ K, a.card = 3 := fun a ha => by
    obtain ⟨h1, h2⟩ := (hK_mem a).mp ha; have h3 := hupper a h1; omega
  have hKlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a ((hK_mem a).mp ha).1 b ((hK_mem b).mp hb).1
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => ((hL2_mem e).mp he).2
  have hrel_K : ∀ v : Pt, (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * td K v = 11 := fun v => by
    have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hupper v
    have h2 : td K v = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
      unfold td; rw [hK_eq]
    rw [h2]; convert hrel using 2
  have hbudget : ∀ v : Pt, pd L2 v + 2 * td K v ≤ 11 := fun v => by
    have hrel := hrel_K v
    have hle : pd L2 v ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
      refine card_le_card fun e he => ?_
      obtain ⟨heL2, hve⟩ := mem_filter.mp he
      obtain ⟨heM, he2⟩ := (hL2_mem e).mp heL2
      exact mem_filter.mpr ⟨hML heM, he2, hve⟩
    omega
  have htd_ge2 : ∀ v : Pt, 2 ≤ td K v := fun v => by
    have hrel := hrel_K v; have hv := h7 v; omega
  have htd_le5 : ∀ v : Pt, td K v ≤ 5 := fun v => by have := hbudget v; omega
  let CapState := { s : State K L2 // ∀ v : Pt, pd L2 v - ac L2 s.1.2 v ≤ 6 }
  let ti (f : ↑L2 → Option (Fin 6)) (v : Pt) : ℤ := if pd L2 v - ac L2 f v = 6 then 1 else 0
  let score2 (s : CapState) : ℤ :=
    -(1000 : ℤ) * (∑ v : Pt, ti s.1.1.2 v) - (absCount L2 s.1.1.2 : ℤ)
  have hne : (univ : Finset CapState).Nonempty := ⟨⟨s₀, hs₀⟩, mem_univ _⟩
  obtain ⟨sc, _, hsc_max⟩ := exists_max_image (univ : Finset CapState) score2 hne
  refine ⟨sc.1, sc.2, ?_⟩
  intro len hlen v hvinj hvtight hvedge
  set c3 := sc.1.1.1
  set f := sc.1.1.2
  have hc3 : ValidC3 K c3 := sc.1.2.1
  have hf : ValidF K L2 c3 f := sc.1.2.2
  have hcap : ∀ x : Pt, pd L2 x - ac L2 f x ≤ 6 := sc.2
  have hopt : ∀ (c3' : ↑K → Fin 6) (f' : ↑L2 → Option (Fin 6)),
      ValidC3 K c3' → ValidF K L2 c3' f' → (∀ x : Pt, pd L2 x - ac L2 f' x ≤ 6) →
      -(1000 : ℤ) * (∑ x : Pt, ti f' x) - (absCount L2 f' : ℤ) ≤
      -(1000 : ℤ) * (∑ x : Pt, ti f x) - (absCount L2 f : ℤ) := fun c3' f' h1 h2 h3 =>
    hsc_max ⟨⟨(c3', f'), h1, h2⟩, h3⟩ (mem_univ _)
  let prot (x : Pt) : Prop := 5 ≤ pd L2 x - ac L2 f x
  -- Move 1: Direct add on any unabsorbed edge incident to a tight vertex
  have h_no_add_tight : ∀ (x : Pt), pd L2 x - ac L2 f x = 6 → ∀ e : ↑L2, x ∈ e.1 → f e = none →
      ∀ c : Fin 6, ∃ y ∈ e.1, c ∈ usedCols K L2 c3 f y := by
    intro x hx e hxe hfe c
    by_contra hfree; push Not at hfree
    let f' := Function.update f e (some c)
    have hcap' : ∀ z : Pt, pd L2 z - ac L2 f' z ≤ 6 := fun z => by
      dsimp only [f']; rw [ac_setSome f e c hfe z]; have := hcap z; split_ifs <;> omega
    have hle := hopt c3 f' hc3 (validF_setSome hf e c hfree) hcap'
    have hti_le : ∀ z : Pt, ti f' z ≤ ti f z := fun z => by
      dsimp only [ti, f']; rw [ac_setSome f e c hfe z]
      by_cases hz : z ∈ e.1
      · rw [if_pos hz]; have := hcap z; split_ifs <;> omega
      · rw [if_neg hz]
    have hx_drop : ti f' x < ti f x := by
      dsimp only [ti, f']; rw [ac_setSome f e c hfe x, if_pos hxe, if_neg (by omega), if_pos hx]; omega
    have hsum_lt := sum_lt_sum (fun z _ => hti_le z) ⟨x, mem_univ _, hx_drop⟩
    have habs_eq := absCount_setSome f e c hfe
    linarith
  -- Move 2: Every absorbed edge has a protected endpoint
  have h_edge_prot : ∀ e : ↑L2, (f e).isSome → ∃ x ∈ e.1, prot x := fun e hsome => by
    by_contra hno; push Not at hno
    let f' := Function.update f e none
    have hcap' : ∀ z : Pt, pd L2 z - ac L2 f' z ≤ 6 := fun z => by
      dsimp only [f']; rw [ac_setNone f e hsome z]
      by_cases hz : z ∈ e.1
      · rw [if_pos hz]; have hnp : ¬ prot z := hno z hz; dsimp only [prot] at hnp; omega
      · rw [if_neg hz]; exact hcap z
    have hle := hopt c3 f' hc3 (validF_setNone hf e) hcap'
    have hti_le : ∀ z : Pt, ti f' z ≤ ti f z := fun z => by
      dsimp only [ti, f']; rw [ac_setNone f e hsome z]
      by_cases hz : z ∈ e.1
      · rw [if_pos hz]; have hnp : ¬ prot z := hno z hz; dsimp only [prot] at hnp
        rw [if_neg (by omega : ¬ (pd L2 z - (ac L2 f z - 1) = 6))]; split_ifs <;> omega
      · rw [if_neg hz]
    have hsum_le := sum_le_sum fun z (_ : z ∈ (univ : Finset Pt)) => hti_le z
    have habs_lt : absCount L2 f' < absCount L2 f := by
      rw [absCount_setNone f e hsome]
      have hpos : 0 < absCount L2 f := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hsome⟩⟩
      omega
    linarith
  -- Move 3: 1-for-1 swap & 1-edge-recolor:
  -- If {x, y} is unabsorbed with x tight, and {y, z} is absorbed with color c ∉ usedCols x:
  -- then prot z AND usedCols y ∪ usedCols z = univ!
  have h_swap_recolor : ∀ (x y z : Pt) (e_xy e_yz : ↑L2) (c : Fin 6),
      pd L2 x - ac L2 f x = 6 → e_xy.1 = {x, y} → f e_xy = none →
      x ≠ y → y ≠ z → x ≠ z → e_yz.1 = {y, z} → f e_yz = some c →
      c ∉ usedCols K L2 c3 f x →
      prot z ∧ ∀ d : Fin 6, d ∈ usedCols K L2 c3 f y ∨ d ∈ usedCols K L2 c3 f z := by
    intro x y z e_xy e_yz c hxt hxy_eq hxy_none hxy hyz hxz hyz_eq hyz_some hc_notx
    have hne_e : e_xy ≠ e_yz := fun h => by rw [h, hyz_some] at hxy_none; simp at hxy_none
    have hsome_yz : (f e_yz).isSome := by simp [hyz_some]
    have hy_yz : y ∈ e_yz.1 := hyz_eq ▸ mem_insert_self y {z}
    have hz_yz : z ∈ e_yz.1 := hyz_eq ▸ mem_insert_of_mem (mem_singleton_self z)
    have hx_xy : x ∈ e_xy.1 := hxy_eq ▸ mem_insert_self x {y}
    have hy_xy : y ∈ e_xy.1 := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hprot_z : prot z := by
      by_contra hnpz
      let f1 := Function.update f e_yz none
      have hf1 : ValidF K L2 c3 f1 := validF_setNone hf e_yz
      have hc_free : ∀ w ∈ e_xy.1, c ∉ usedCols K L2 c3 f1 w := fun w hw => by
        rw [hxy_eq] at hw; rcases mem_insert.mp hw with hwx | hw
        · rw [hwx]; exact fun h => hc_notx (usedCols_setNone_subset e_yz x h)
        · rw [mem_singleton.mp hw]; exact not_mem_usedCols_setNone_self hf e_yz c hyz_some y hy_yz
      have hf1_xy : f1 e_xy = none := by dsimp only [f1]; rw [Function.update_of_ne hne_e]; exact hxy_none
      let f2 := Function.update f1 e_xy (some c)
      have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 e_xy c hc_free
      have hac2 : ∀ w : Pt, ac L2 f2 w =
          if w = x then ac L2 f x + 1 else if w = z then ac L2 f z - 1 else ac L2 f w := fun w => by
        dsimp only [f2, f1]; rw [ac_setSome f1 e_xy c hf1_xy w, ac_setNone f e_yz hsome_yz w]
        by_cases hwx : w = x
        · rw [hwx, if_pos rfl, if_pos hx_xy, if_neg (by rw [hyz_eq]; simp [hxy, hxz])]
        · rw [if_neg hwx]
          by_cases hwz : w = z
          · rw [hwz, if_pos rfl, if_neg (by rw [hxy_eq]; simp [hxz.symm, hyz.symm]), if_pos hz_yz]
          · rw [if_neg hwz]
            by_cases hwy : w = y
            · rw [hwy, if_pos hy_xy, if_pos hy_yz]
              have hpos : 0 < ac L2 f y := card_pos.mpr ⟨e_yz, mem_filter.mpr ⟨mem_univ _, hy_yz, hsome_yz⟩⟩
              omega
            · rw [if_neg (by rw [hxy_eq]; simp [hwx, hwy]), if_neg (by rw [hyz_eq]; simp [hwy, hwz])]
      have hcap2 : ∀ w : Pt, pd L2 w - ac L2 f2 w ≤ 6 := fun w => by
        rw [hac2 w]; dsimp only [prot] at hnpz; have := hcap w
        by_cases hwx : w = x
        · rw [if_pos hwx, hwx]; omega
        · rw [if_neg hwx]; by_cases hwz : w = z
          · rw [if_pos hwz, hwz]; omega
          · rw [if_neg hwz]; exact this
      have hle := hopt c3 f2 hc3 hf2 hcap2
      have hti_le : ∀ w : Pt, ti f2 w ≤ ti f w := fun w => by
        dsimp only [ti]; rw [hac2 w]; dsimp only [prot] at hnpz; have := hcap w
        by_cases hwx : w = x
        · rw [if_pos hwx, hwx]; split_ifs <;> omega
        · rw [if_neg hwx]; by_cases hwz : w = z
          · rw [if_pos hwz, hwz, if_neg (by omega)]; split_ifs <;> omega
          · rw [if_neg hwz]
      have hx_drop : ti f2 x < ti f x := by
        dsimp only [ti]; rw [hac2 x, if_pos rfl, if_neg (by omega), if_pos hxt]; omega
      have hsum_lt := sum_lt_sum (fun w _ => hti_le w) ⟨x, mem_univ _, hx_drop⟩
      have habs_eq : absCount L2 f2 = absCount L2 f := by
        dsimp only [f2, f1]; rw [absCount_setSome f1 e_xy c hf1_xy, absCount_setNone f e_yz hsome_yz]
        have hpos : 0 < absCount L2 f := card_pos.mpr ⟨e_yz, mem_filter.mpr ⟨mem_univ _, hsome_yz⟩⟩
        omega
      linarith
    refine ⟨hprot_z, fun d => ?_⟩
    by_contra hboth; push Not at hboth
    have hdc : d ≠ c := fun h => hboth.1 (h ▸ mem_usedCols_iff.mpr (Or.inr ⟨e_yz, hy_yz, hyz_some⟩))
    let f1 := Function.update f e_yz (some d)
    have hf1 : ValidF K L2 c3 f1 := validF_setSome hf e_yz d (fun w hw => by
      rw [hyz_eq] at hw; rcases mem_insert.mp hw with hwy | hw
      · rw [hwy]; exact hboth.1
      · rw [mem_singleton.mp hw]; exact hboth.2)
    have hc_free : ∀ w ∈ e_xy.1, c ∉ usedCols K L2 c3 f1 w := fun w hw => by
      rw [hxy_eq] at hw; rcases mem_insert.mp hw with hwx | hw
      · rw [hwx, not_mem_usedCols_iff]
        refine ⟨(not_mem_usedCols_iff.mp hc_notx).1, fun e' hxe' hfe' => ?_⟩
        by_cases he' : e' = e_yz
        · subst he'; simp [f1] at hfe'; exact hdc hfe'
        · dsimp only [f1] at hfe'; rw [Function.update_of_ne he'] at hfe'
          exact (not_mem_usedCols_iff.mp hc_notx).2 e' hxe' hfe'
      · rw [mem_singleton.mp hw, not_mem_usedCols_iff]
        refine ⟨fun A hyA hA => disjoint_left.mp (hf.2 A e_yz (hA ▸ hyz_some)) hyA hy_yz, fun e' hye' hfe' => ?_⟩
        by_cases he' : e' = e_yz
        · subst he'; simp [f1] at hfe'; exact hdc hfe'
        · dsimp only [f1] at hfe'; rw [Function.update_of_ne he'] at hfe'
          exact disjoint_left.mp (hf.1 e' e_yz he' c hfe' hyz_some) hye' hy_yz
    have hf1_xy : f1 e_xy = none := by dsimp only [f1]; rw [Function.update_of_ne hne_e]; exact hxy_none
    let f2 := Function.update f1 e_xy (some c)
    have hf2 : ValidF K L2 c3 f2 := validF_setSome hf1 e_xy c hc_free
    have hcap2 : ∀ w : Pt, pd L2 w - ac L2 f2 w ≤ 6 := fun w => by
      dsimp only [f2, f1]; rw [ac_setSome f1 e_xy c hf1_xy w, ac_recolorEdge f e_yz d hsome_yz w]
      have := hcap w; split_ifs <;> omega
    have hle := hopt c3 f2 hc3 hf2 hcap2
    have hti_le : ∀ w : Pt, ti f2 w ≤ ti f w := fun w => by
      dsimp only [ti, f2, f1]; rw [ac_setSome f1 e_xy c hf1_xy w, ac_recolorEdge f e_yz d hsome_yz w]
      by_cases hw : w ∈ e_xy.1
      · rw [if_pos hw]; have := hcap w; split_ifs <;> omega
      · rw [if_neg hw]
    have hx_drop : ti f2 x < ti f x := by
      dsimp only [ti, f2, f1]; rw [ac_setSome f1 e_xy c hf1_xy x, ac_recolorEdge f e_yz d hsome_yz x,
        if_pos hx_xy, if_neg (by omega), if_pos hxt]; omega
    have hsum_lt := sum_lt_sum (fun w _ => hti_le w) ⟨x, mem_univ _, hx_drop⟩
    have habs_eq : absCount L2 f2 = absCount L2 f + 1 := by
      dsimp only [f2, f1]; rw [absCount_setSome f1 e_xy c hf1_xy, absCount_recolorEdge f e_yz d hsome_yz]
    linarith
  -- Now analyze the tight cycle v : Fin len → Pt!
  have hcyc_cov : ∀ i : Fin len,
      usedCols K L2 c3 f (v i) ∪ usedCols K L2 c3 f (v ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩) = univ := fun i => by
    obtain ⟨he, hfe⟩ := hvedge i
    ext c; simp only [mem_union, mem_univ, iff_true]
    obtain ⟨x, hx, hcx⟩ := h_no_add_tight (v i) (hvtight i) ⟨_, he⟩ (mem_insert_self _ _) hfe c
    rcases mem_insert.mp hx with hxv | hx
    · left; exact hxv ▸ hcx
    · right; exact (mem_singleton.mp hx) ▸ hcx
  have hcyc_deg : ∀ i : Fin len, td K (v i) = 2 ∧ ac L2 f (v i) = 1 ∧ pd L2 (v i) = 7 ∧
      (usedCols K L2 c3 f (v i)).card = 3 := fun i => by
    have hti := hvtight i
    have hbi := hbudget (v i)
    have hge2i := htd_ge2 (v i)
    have htd2i : td K (v i) = 2 := by omega
    have hac1i : ac L2 f (v i) ≤ 1 := by omega
    let j : Fin len := ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩
    have htj := hvtight j; have hbj := hbudget (v j); have hge2j := htd_ge2 (v j)
    have htd2j : td K (v j) = 2 := by omega
    have hac1j : ac L2 f (v j) ≤ 1 := by omega
    have hun := hcyc_cov i
    have h6 : 6 ≤ (usedCols K L2 c3 f (v i)).card + (usedCols K L2 c3 f (v j)).card := by
      calc 6 = (univ : Finset (Fin 6)).card := by rw [card_univ, Fintype.card_fin]
        _ = (usedCols K L2 c3 f (v i) ∪ usedCols K L2 c3 f (v j)).card := by rw [hun]
        _ ≤ _ := card_union_le _ _
    rw [card_usedCols hc3 hf (v i), card_usedCols hc3 hf (v j)] at h6
    have hac_eq : ac L2 f (v i) = 1 := by omega
    refine ⟨htd2i, hac_eq, by omega, ?_⟩
    rw [card_usedCols hc3 hf (v i), htd2i, hac_eq]
  -- Zero peeled edges at every cycle vertex!
  have hcyc_no_peel : ∀ i : Fin len, ∀ e ∈ L, e.card = 2 → v i ∈ e → e ∈ L2 := fun i e heL he2 hve => by
    have hrel := hrel_K (v i)
    have hdeg := hcyc_deg i
    have hsub : L2.filter (fun b => v i ∈ b) ⊆ L.filter (fun b => b.card = 2 ∧ v i ∈ b) := fun b hb => by
      obtain ⟨hbL2, hvb⟩ := mem_filter.mp hb
      obtain ⟨hbM, hb2⟩ := (hL2_mem b).mp hbL2
      exact mem_filter.mpr ⟨hML hbM, hb2, hvb⟩
    have heq : L2.filter (fun b => v i ∈ b) = L.filter (fun b => b.card = 2 ∧ v i ∈ b) :=
      eq_of_subset_of_card_le hsub (by
        have hpd : (L2.filter fun b => v i ∈ b).card = 7 := hdeg.2.2.1
        omega)
    have hmem : e ∈ L2.filter (fun b => v i ∈ b) := heq ▸ mem_filter.mpr ⟨heL, he2, hve⟩
    exact (mem_filter.mp hmem).1
  -- Alternating colors A and B around the cycle => len = 2 * m!
  let A : Finset (Fin 6) := usedCols K L2 c3 f (v ⟨0, by omega⟩)
  let B : Finset (Fin 6) := (univ : Finset (Fin 6)) \ A
  have hA3 : A.card = 3 := (hcyc_deg ⟨0, by omega⟩).2.2.2
  have hB3 : B.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA3]
  have hAB_disj : Disjoint A B := disjoint_sdiff
  have hAB_union : A ∪ B = univ := union_sdiff_of_subset (subset_univ _)
  have hstep_compl : ∀ i : Fin len,
      usedCols K L2 c3 f (v ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩) =
        (univ : Finset (Fin 6)) \ usedCols K L2 c3 f (v i) := fun i => by
    let j : Fin len := ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩
    have hun := hcyc_cov i
    have hi3 := (hcyc_deg i).2.2.2
    have hj3 := (hcyc_deg j).2.2.2
    have hdisj : Disjoint (usedCols K L2 c3 f (v i)) (usedCols K L2 c3 f (v j)) := by
      rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
      have h := card_union_add_card_inter (usedCols K L2 c3 f (v i)) (usedCols K L2 c3 f (v j))
      rw [hun, card_univ, Fintype.card_fin, hi3, hj3] at h; omega
    ext c; simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hcj hci; exact disjoint_left.mp hdisj hci hcj
    · intro hnci
      have : c ∈ usedCols K L2 c3 f (v i) ∪ usedCols K L2 c3 f (v j) := hun.symm ▸ mem_univ c
      exact (mem_union.mp this).resolve_left hnci
  have hcyc_alt : ∀ k : ℕ, (hk : k < len) →
      usedCols K L2 c3 f (v ⟨k, hk⟩) = if k % 2 = 0 then A else B := by
    intro k
    induction k with
    | zero => intro hk; simp [A]
    | succ k ih =>
      intro hk
      have hk' : k < len := by omega
      have hprev := ih hk'
      have hmod : (k + 1) % len = k + 1 := Nat.mod_eq_of_lt hk
      have hstep := hstep_compl ⟨k, hk'⟩
      have hidx : (⟨(k + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = ⟨k + 1, hk⟩ := Fin.ext hmod
      rw [hidx, hprev] at hstep
      rw [hstep]
      by_cases hp : k % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
      · rw [if_neg hp, if_pos (by omega)]
        dsimp only [B]; rw [Finset.sdiff_sdiff_eq_self (subset_univ _)]
  have hlen_even : len % 2 = 0 := by
    have hlast := hstep_compl ⟨len - 1, by omega⟩
    have hmod : ((len - 1) + 1) % len = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hidx : (⟨((len - 1) + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = ⟨0, by omega⟩ := Fin.ext hmod
    rw [hidx, hcyc_alt (len - 1) (by omega)] at hlast
    by_contra hodd
    have hprev_even : (len - 1) % 2 = 0 := by omega
    rw [if_pos hprev_even] at hlast
    have : A = B := hlast
    have hemp : A ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp hAB_disj
    rw [← this, inter_self] at hemp
    rw [hemp, card_empty] at hA3; omega
  let m := len / 2
  have hm_eq : len = 2 * m := by omega
  have hm_ge2 : 2 ≤ m := by omega
  have hm_le6 : m ≤ 6 := by
    have hle12 : len ≤ 12 := by
      have := Fintype.card_le_of_injective v hvinj
      rw [Fintype.card_fin, Fintype.card_fin] at this; exact this
    omega
  -- Partition Fin 12 into U (card m), W (card m), R (card 12 - 2m)
  let U : Finset Pt := (univ.filter fun i : Fin len => i.1 % 2 = 0).image v
  let W : Finset Pt := (univ.filter fun i : Fin len => i.1 % 2 = 1).image v
  let R : Finset Pt := (univ : Finset Pt) \ (U ∪ W)
  have hU_used : ∀ u ∈ U, usedCols K L2 c3 f u = A := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have h := hcyc_alt i.1 i.2
    rw [if_pos (mem_filter.mp hi).2] at h; exact h
  have hW_used : ∀ w ∈ W, usedCols K L2 c3 f w = B := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have h := hcyc_alt i.1 i.2
    have hne0 : i.1 % 2 ≠ 0 := by have := (mem_filter.mp hi).2; omega
    rw [if_neg hne0] at h; exact h
  have hU_props : ∀ u ∈ U, td K u = 2 ∧ ac L2 f u = 1 ∧ pd L2 u = 7 ∧
      (∀ e ∈ L, e.card = 2 → u ∈ e → e ∈ L2) := fun u hu => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    have d := hcyc_deg i
    exact ⟨d.1, d.2.1, d.2.2.1, hcyc_no_peel i⟩
  have hW_props : ∀ w ∈ W, td K w = 2 ∧ ac L2 f w = 1 ∧ pd L2 w = 7 ∧
      (∀ e ∈ L, e.card = 2 → w ∈ e → e ∈ L2) := fun w hw => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    have d := hcyc_deg i
    exact ⟨d.1, d.2.1, d.2.2.1, hcyc_no_peel i⟩
  have hUW_disj : Disjoint U W := by
    rw [disjoint_left]; intro x hxU hxW
    have hA_eq : A = B := (hU_used x hxU).symm.trans (hW_used x hxW)
    have hemp := disjoint_iff_inter_eq_empty.mp hAB_disj
    rw [← hA_eq, inter_self] at hemp; rw [hemp, card_empty] at hA3; omega
  have hU_card : U.card = m := by
    rw [card_image_of_injective _ hvinj, ← Fintype.card_fin m, ← card_univ]
    refine card_bij (fun (i : Fin len) _ => (⟨i.1 / 2, by omega⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i1 h1 i2 h2 heq
      have h1e := (mem_filter.mp h1).2; have h2e := (mem_filter.mp h2).2
      have hval : i1.1 / 2 = i2.1 / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro k _; have hk := k.2
      exact ⟨⟨2 * k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hW_card : W.card = m := by
    rw [card_image_of_injective _ hvinj, ← Fintype.card_fin m, ← card_univ]
    refine card_bij (fun (i : Fin len) _ => (⟨i.1 / 2, by omega⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i1 h1 i2 h2 heq
      have h1e := (mem_filter.mp h1).2; have h2e := (mem_filter.mp h2).2
      have hval : i1.1 / 2 = i2.1 / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro k _; have hk := k.2
      exact ⟨⟨2 * k.1 + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hR_card : R.card = 12 - 2 * m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hUW_disj, hU_card, hW_card]; omega
  -- Every (u, w) ∈ U × W is an UNABSORBED edge in L2!
  have hUW_edge : ∀ u ∈ U, ∀ w ∈ W, ∃ he : ({u, w} : Blk) ∈ L2, f ⟨_, he⟩ = none := by
    intro u hu w hw
    have huw : u ≠ w := fun h => disjoint_left.mp hUW_disj hu (h ▸ hw)
    obtain ⟨b, hbL, hub, hwb⟩ := hcov u w huw
    have hb2 : b.card = 2 := by
      have hsz := hsize b hbL; have hup := hupper b hbL
      by_contra hne2
      have hbK : b ∈ K := (hK_mem b).mpr ⟨hbL, by omega⟩
      have hcA : c3 ⟨b, hbK⟩ ∈ A := hU_used u hu ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨b, hbK⟩, hub, rfl⟩)
      have hcB : c3 ⟨b, hbK⟩ ∈ B := hW_used w hw ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨b, hbK⟩, hwb, rfl⟩)
      exact disjoint_left.mp hAB_disj hcA hcB
    have hb_eq : b = {u, w} := eq_of_subset_of_card_le
      (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hub; exact (mem_singleton.mp hx) ▸ hwb)
      (by rw [hb2, card_pair huw]) |>.symm
    have heL2 : ({u, w} : Blk) ∈ L2 := hb_eq ▸ (hU_props u hu).2.2.2 b hbL hb2 hub
    refine ⟨heL2, ?_⟩
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hcA : c ∈ A := hU_used u hu ▸ mem_usedCols_iff.mpr (Or.inr ⟨⟨_, heL2⟩, mem_insert_self u {w}, hc⟩)
    have hcB : c ∈ B := hW_used w hw ▸ mem_usedCols_iff.mpr (Or.inr ⟨⟨_, heL2⟩, mem_insert_of_mem (mem_singleton_self w), hc⟩)
    exact disjoint_left.mp hAB_disj hcA hcB
  -- No unabsorbed edge inside U or inside W!
  have hU_no_unab : ∀ u1 ∈ U, ∀ u2 ∈ U, ∀ he : ({u1, u2} : Blk) ∈ L2, f ⟨_, he⟩ ≠ none := by
    intro u1 h1 u2 h2 he hnone
    have hti1 : pd L2 u1 - ac L2 f u1 = 6 := by have p := hU_props u1 h1; omega
    obtain ⟨c, hcB⟩ : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx, hcx⟩ := h_no_add_tight u1 hti1 ⟨_, he⟩ (mem_insert_self u1 {u2}) hnone c
    rcases mem_insert.mp hx with hxu | hx
    · rw [hxu, hU_used u1 h1] at hcx; exact disjoint_left.mp hAB_disj hcx hcB
    · rw [mem_singleton.mp hx, hU_used u2 h2] at hcx; exact disjoint_left.mp hAB_disj hcx hcB
  have hW_no_unab : ∀ w1 ∈ W, ∀ w2 ∈ W, ∀ he : ({w1, w2} : Blk) ∈ L2, f ⟨_, he⟩ ≠ none := by
    intro w1 h1 w2 h2 he hnone
    have hti1 : pd L2 w1 - ac L2 f w1 = 6 := by have p := hW_props w1 h1; omega
    obtain ⟨c, hcA⟩ : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx, hcx⟩ := h_no_add_tight w1 hti1 ⟨_, he⟩ (mem_insert_self w1 {w2}) hnone c
    rcases mem_insert.mp hx with hxw | hx
    · rw [hxw, hW_used w1 h1] at hcx; exact disjoint_left.mp hAB_disj hcA hcx
    · rw [mem_singleton.mp hx, hW_used w2 h2] at hcx; exact disjoint_left.mp hAB_disj hcA hcx
  -- Define per-vertex counts on R: dUu, dWu, aU, aW, tdA, acA, tdB, acB
  let dUu (r : Pt) : ℕ := (U.filter fun u => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card
  let dWu (r : Pt) : ℕ := (W.filter fun w => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card
  let aU (r : Pt) : ℕ := (U.filter fun u => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card
  let aW (r : Pt) : ℕ := (W.filter fun w => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card
  let tdA (r : Pt) : ℕ := (tCols K c3 r ∩ A).card
  let acA (r : Pt) : ℕ := (pCols L2 f r ∩ A).card
  let tdB (r : Pt) : ℕ := (tCols K c3 r ∩ B).card
  let acB (r : Pt) : ℕ := (pCols L2 f r ∩ B).card
  -- Basic color splits on R
  have htdAB : ∀ r : Pt, tdA r + tdB r = td K r := fun r => by
    rw [← card_tCols hc3 r]
    have h1 : tCols K c3 r = (tCols K c3 r ∩ A) ∪ (tCols K c3 r ∩ B) := by
      rw [← inter_union_distrib_left, hAB_union, inter_univ]
    have hd : Disjoint (tCols K c3 r ∩ A) (tCols K c3 r ∩ B) :=
      hAB_disj.mono inter_subset_right inter_subset_right
    conv_rhs => rw [h1, card_union_of_disjoint hd]
  have hacAB : ∀ r : Pt, acA r + acB r = ac L2 f r := fun r => by
    rw [← card_pCols hf r]
    have h1 : pCols L2 f r = (pCols L2 f r ∩ A) ∪ (pCols L2 f r ∩ B) := by
      rw [← inter_union_distrib_left, hAB_union, inter_univ]
    have hd : Disjoint (pCols L2 f r ∩ A) (pCols L2 f r ∩ B) :=
      hAB_disj.mono inter_subset_right inter_subset_right
    conv_rhs => rw [h1, card_union_of_disjoint hd]
  have hA_le3 : ∀ r : Pt, tdA r + acA r ≤ 3 := fun r => by
    have hd : Disjoint (tCols K c3 r ∩ A) (pCols L2 f r ∩ A) :=
      (disjoint_tCols_pCols hf r).mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hd, ← hA3]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hB_le3 : ∀ r : Pt, tdB r + acB r ≤ 3 := fun r => by
    have hd : Disjoint (tCols K c3 r ∩ B) (pCols L2 f r ∩ B) :=
      (disjoint_tCols_pCols hf r).mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hd, ← hB3]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hR_dUu_B : ∀ r ∈ R, 1 ≤ dUu r → tdB r + acB r = 3 := fun r hr hpos => by
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    obtain ⟨huU, he, hnone⟩ := mem_filter.mp hu
    have hti : pd L2 u - ac L2 f u = 6 := by have := hU_props u huU; omega
    have hBsub : B ⊆ usedCols K L2 c3 f r := fun c hcB => by
      obtain ⟨x, hx, hcx⟩ := h_no_add_tight u hti ⟨_, he⟩ (mem_insert_self u {r}) hnone c
      rcases mem_insert.mp hx with hxu | hx
      · exfalso; rw [hxu, hU_used u huU] at hcx; exact disjoint_left.mp hAB_disj hcx hcB
      · exact (mem_singleton.mp hx) ▸ hcx
    have hsub : B ⊆ (tCols K c3 r ∩ B) ∪ (pCols L2 f r ∩ B) := fun c hcB => by
      rcases mem_union.mp (hBsub hcB) with ht | hp
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, hcB⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hp, hcB⟩)
    have hd : Disjoint (tCols K c3 r ∩ B) (pCols L2 f r ∩ B) :=
      (disjoint_tCols_pCols hf r).mono inter_subset_left inter_subset_left
    have hge := card_le_card hsub; rw [card_union_of_disjoint hd, hB3] at hge
    have hle := hB_le3 r; dsimp only [tdB, acB] at hle ⊢; omega
  have hR_dWu_A : ∀ r ∈ R, 1 ≤ dWu r → tdA r + acA r = 3 := fun r hr hpos => by
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    obtain ⟨hwW, he, hnone⟩ := mem_filter.mp hw
    have hti : pd L2 w - ac L2 f w = 6 := by have := hW_props w hwW; omega
    have hAsub : A ⊆ usedCols K L2 c3 f r := fun c hcA => by
      obtain ⟨x, hx, hcx⟩ := h_no_add_tight w hti ⟨_, he⟩ (mem_insert_self w {r}) hnone c
      rcases mem_insert.mp hx with hxw | hx
      · exfalso; rw [hxw, hW_used w hwW] at hcx; exact disjoint_left.mp hAB_disj hcA hcx
      · exact (mem_singleton.mp hx) ▸ hcx
    have hsub : A ⊆ (tCols K c3 r ∩ A) ∪ (pCols L2 f r ∩ A) := fun c hcA => by
      rcases mem_union.mp (hAsub hcA) with ht | hp
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, hcA⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hp, hcA⟩)
    have hd : Disjoint (tCols K c3 r ∩ A) (pCols L2 f r ∩ A) :=
      (disjoint_tCols_pCols hf r).mono inter_subset_left inter_subset_left
    have hge := card_le_card hsub; rw [card_union_of_disjoint hd, hA3] at hge
    have hle := hA_le3 r; dsimp only [tdA, acA] at hle ⊢; omega
  have hR_aU_props : ∀ r ∈ R, 1 ≤ aU r → prot r ∧ tdB r + acB r = 3 := fun r hr hpos => by
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    obtain ⟨huU, he, hsome⟩ := mem_filter.mp hu
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨w, hwW⟩ : W.Nonempty := card_pos.mp (by omega)
    obtain ⟨he_uw, hnone_uw⟩ := hUW_edge u huU w hwW
    have hti_w : pd L2 w - ac L2 f w = 6 := by have := hW_props w hwW; omega
    have hcA : c ∈ A := hU_used u huU ▸ mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_self u {r}, hc⟩)
    have hc_notw : c ∉ usedCols K L2 c3 f w := by rw [hW_used w hwW]; exact disjoint_left.mp hAB_disj hcA
    have hwu : w ≠ u := fun h => disjoint_left.mp hUW_disj (h ▸ huU) hwW
    have hur : u ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_left W huU)
    have hwr : w ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_right U hwW)
    obtain ⟨hpr, hcov_ur⟩ := h_swap_recolor w u r ⟨_, he_uw⟩ ⟨_, he⟩ c hti_w (pair_comm u w) hnone_uw hwu hur hwr rfl hc hc_notw
    refine ⟨hpr, ?_⟩
    have hBsub : B ⊆ usedCols K L2 c3 f r := fun d hdB =>
      (hcov_ur d).resolve_left (by rw [hU_used u huU]; exact disjoint_right.mp hAB_disj hdB)
    have hsub : B ⊆ (tCols K c3 r ∩ B) ∪ (pCols L2 f r ∩ B) := fun d hdB => by
      rcases mem_union.mp (hBsub hdB) with ht | hp
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, hdB⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hp, hdB⟩)
    have hd : Disjoint (tCols K c3 r ∩ B) (pCols L2 f r ∩ B) :=
      (disjoint_tCols_pCols hf r).mono inter_subset_left inter_subset_left
    have hge := card_le_card hsub; rw [card_union_of_disjoint hd, hB3] at hge
    have hle := hB_le3 r; dsimp only [tdB, acB] at hle ⊢; omega
  have hR_aW_props : ∀ r ∈ R, 1 ≤ aW r → prot r ∧ tdA r + acA r = 3 := fun r hr hpos => by
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    obtain ⟨hwW, he, hsome⟩ := mem_filter.mp hw
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨u, huU⟩ : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨he_uw, hnone_uw⟩ := hUW_edge u huU w hwW
    have hti_u : pd L2 u - ac L2 f u = 6 := by have := hU_props u huU; omega
    have hcB : c ∈ B := hW_used w hwW ▸ mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_self w {r}, hc⟩)
    have hc_notu : c ∉ usedCols K L2 c3 f u := by rw [hU_used u huU]; exact disjoint_right.mp hAB_disj hcB
    have huw : u ≠ w := fun h => disjoint_left.mp hUW_disj huU (h ▸ hwW)
    have hwr : w ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_right U hwW)
    have hur : u ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_left W huU)
    obtain ⟨hpr, hcov_wr⟩ := h_swap_recolor u w r ⟨_, he_uw⟩ ⟨_, he⟩ c hti_u rfl hnone_uw huw hwr hur rfl hc hc_notu
    refine ⟨hpr, ?_⟩
    have hAsub : A ⊆ usedCols K L2 c3 f r := fun d hdA =>
      (hcov_wr d).resolve_left (by rw [hW_used w hwW]; exact disjoint_left.mp hAB_disj hdA)
    have hsub : A ⊆ (tCols K c3 r ∩ A) ∪ (pCols L2 f r ∩ A) := fun d hdA => by
      rcases mem_union.mp (hAsub hdA) with ht | hp
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, hdA⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hp, hdA⟩)
    have hd : Disjoint (tCols K c3 r ∩ A) (pCols L2 f r ∩ A) :=
      (disjoint_tCols_pCols hf r).mono inter_subset_left inter_subset_left
    have hge := card_le_card hsub; rw [card_union_of_disjoint hd, hA3] at hge
    have hle := hA_le3 r; dsimp only [tdA, acA] at hle ⊢; omega
  -- Per-vertex degree bounds on R
  have hR_pd_ge : ∀ r ∈ R, dUu r + dWu r + ac L2 f r ≤ pd L2 r := fun r hr => by
    let S1 := (U.filter fun u => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).image fun u => ({u, r} : Blk)
    let S2 := (W.filter fun w => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).image fun w => ({w, r} : Blk)
    let S3 := (univ.filter fun e : ↑L2 => r ∈ e.1 ∧ (f e).isSome).image Subtype.val
    have hS1 : S1.card = dUu r := card_image_of_injOn fun u1 h1 u2 h2 heq => by
      have hu1r : u1 ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_left W (mem_filter.mp (mem_coe.mp h1)).1)
      rcases mem_insert.mp (heq ▸ mem_insert_self u1 {r}) with h | h
      · exact h
      · exact absurd (mem_singleton.mp h) hu1r
    have hS2 : S2.card = dWu r := card_image_of_injOn fun w1 h1 w2 h2 heq => by
      have hw1r : w1 ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_right U (mem_filter.mp (mem_coe.mp h1)).1)
      rcases mem_insert.mp (heq ▸ mem_insert_self w1 {r}) with h | h
      · exact h
      · exact absurd (mem_singleton.mp h) hw1r
    have hS3 : S3.card = ac L2 f r := card_image_of_injOn fun _ _ _ _ h => Subtype.ext h
    have hd12 : Disjoint S1 S2 := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h1; obtain ⟨w, hw, heq⟩ := mem_image.mp h2
      have hwr : w ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_right U (mem_filter.mp hw).1)
      rcases mem_insert.mp (heq ▸ mem_insert_self w {r}) with h | h
      · exact disjoint_left.mp hUW_disj (mem_filter.mp hu).1 (h ▸ (mem_filter.mp hw).1)
      · exact hwr (mem_singleton.mp h)
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [disjoint_left]; intro e h12 h3
      obtain ⟨e', he', rfl⟩ := mem_image.mp h3
      have hsome := (mem_filter.mp he').2.2
      rcases mem_union.mp h12 with h1 | h2
      · obtain ⟨u, hu, heq⟩ := mem_image.mp h1
        obtain ⟨_, heL2, hnone⟩ := mem_filter.mp hu
        have : f e' = none := by rw [← hnone]; exact congrArg f (Subtype.ext heq.symm)
        simp [this] at hsome
      · obtain ⟨w, hw, heq⟩ := mem_image.mp h2
        obtain ⟨_, heL2, hnone⟩ := mem_filter.mp hw
        have : f e' = none := by rw [← hnone]; exact congrArg f (Subtype.ext heq.symm)
        simp [this] at hsome
    have hsub : S1 ∪ S2 ∪ S3 ⊆ L2.filter fun e => r ∈ e := by
      intro e he; rcases mem_union.mp he with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
          exact mem_filter.mpr ⟨(mem_filter.mp hu).2.choose, mem_insert_of_mem (mem_singleton_self r)⟩
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp h2
          exact mem_filter.mpr ⟨(mem_filter.mp hw).2.choose, mem_insert_of_mem (mem_singleton_self r)⟩
      · obtain ⟨e', he', rfl⟩ := mem_image.mp h3
        exact mem_filter.mpr ⟨e'.2, (mem_filter.mp he').2.1⟩
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd12_3, card_union_of_disjoint hd12, hS1, hS2, hS3] at hle
    exact hle
  have hR_aU_le : ∀ r ∈ R, aU r ≤ acA r ∧ aU r + dUu r ≤ m := fun r hr => by
    refine ⟨?_, ?_⟩
    · let fU := U.filter fun u => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome
      refine card_le_card_of_injOn (fun u =>
        if h : u ∈ fU then (f ⟨_, (mem_filter.mp h).2.choose⟩).get (mem_filter.mp h).2.choose_spec else 0) ?_ ?_
      · intro u hu
        have hu' : u ∈ fU := mem_coe.mp hu; simp only [dif_pos hu']
        obtain ⟨huU, he, hsome⟩ := mem_filter.mp hu'
        set e : ↑L2 := ⟨{u, r}, (mem_filter.mp hu').2.choose⟩
        have hfe : f e = some ((f e).get (mem_filter.mp hu').2.choose_spec) := (Option.some_get _).symm
        have hcA : (f e).get (mem_filter.mp hu').2.choose_spec ∈ A :=
          hU_used u huU ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, mem_insert_self u {r}, hfe⟩)
        have hcp : (f e).get (mem_filter.mp hu').2.choose_spec ∈ pCols L2 f r :=
          mem_pCols_iff.mpr ⟨e, mem_insert_of_mem (mem_singleton_self r), hfe⟩
        exact mem_coe.mpr (mem_inter.mpr ⟨hcp, hcA⟩)
      · intro u1 h1 u2 h2 heq
        have h1' : u1 ∈ fU := mem_coe.mp h1; have h2' : u2 ∈ fU := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        set e1 : ↑L2 := ⟨{u1, r}, (mem_filter.mp h1').2.choose⟩
        set e2 : ↑L2 := ⟨{u2, r}, (mem_filter.mp h2').2.choose⟩
        have hfe1 := (Option.some_get (mem_filter.mp h1').2.choose_spec).symm
        have hfe2 : f e2 = some ((f e1).get (mem_filter.mp h1').2.choose_spec) := by
          rw [heq]; exact (Option.some_get (mem_filter.mp h2').2.choose_spec).symm
        have he12 : e1 = e2 := by
          by_contra hne
          exact disjoint_left.mp (hf.1 e1 e2 hne _ hfe1 hfe2)
            (mem_insert_of_mem (mem_singleton_self r)) (mem_insert_of_mem (mem_singleton_self r))
        have hu1r : u1 ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_left W (mem_filter.mp h1').1)
        have hval : ({u1, r} : Blk) = {u2, r} := congrArg Subtype.val he12
        rcases mem_insert.mp (hval ▸ mem_insert_self u1 {r}) with h | h
        · exact h
        · exact absurd (mem_singleton.mp h) hu1r
    · have hd : Disjoint (U.filter fun u => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome)
          (U.filter fun u => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by
        rw [disjoint_left]; intro u h1 h2
        obtain ⟨_, _, hsome⟩ := mem_filter.mp h1; obtain ⟨_, _, hnone⟩ := mem_filter.mp h2
        simp [hnone] at hsome
      rw [← hU_card, ← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hR_aW_le : ∀ r ∈ R, aW r ≤ acB r ∧ aW r + dWu r ≤ m := fun r hr => by
    refine ⟨?_, ?_⟩
    · let fW := W.filter fun w => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome
      refine card_le_card_of_injOn (fun w =>
        if h : w ∈ fW then (f ⟨_, (mem_filter.mp h).2.choose⟩).get (mem_filter.mp h).2.choose_spec else 0) ?_ ?_
      · intro w hw
        have hw' : w ∈ fW := mem_coe.mp hw; simp only [dif_pos hw']
        obtain ⟨hwW, _, _⟩ := mem_filter.mp hw'
        set e : ↑L2 := ⟨{w, r}, (mem_filter.mp hw').2.choose⟩
        have hfe : f e = some ((f e).get (mem_filter.mp hw').2.choose_spec) := (Option.some_get _).symm
        have hcB : (f e).get (mem_filter.mp hw').2.choose_spec ∈ B :=
          hW_used w hwW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, mem_insert_self w {r}, hfe⟩)
        have hcp : (f e).get (mem_filter.mp hw').2.choose_spec ∈ pCols L2 f r :=
          mem_pCols_iff.mpr ⟨e, mem_insert_of_mem (mem_singleton_self r), hfe⟩
        exact mem_coe.mpr (mem_inter.mpr ⟨hcp, hcB⟩)
      · intro w1 h1 w2 h2 heq
        have h1' : w1 ∈ fW := mem_coe.mp h1; have h2' : w2 ∈ fW := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        set e1 : ↑L2 := ⟨{w1, r}, (mem_filter.mp h1').2.choose⟩
        set e2 : ↑L2 := ⟨{w2, r}, (mem_filter.mp h2').2.choose⟩
        have hfe1 := (Option.some_get (mem_filter.mp h1').2.choose_spec).symm
        have hfe2 : f e2 = some ((f e1).get (mem_filter.mp h1').2.choose_spec) := by
          rw [heq]; exact (Option.some_get (mem_filter.mp h2').2.choose_spec).symm
        have he12 : e1 = e2 := by
          by_contra hne
          exact disjoint_left.mp (hf.1 e1 e2 hne _ hfe1 hfe2)
            (mem_insert_of_mem (mem_singleton_self r)) (mem_insert_of_mem (mem_singleton_self r))
        have hw1r : w1 ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ mem_union_right U (mem_filter.mp h1').1)
        have hval : ({w1, r} : Blk) = {w2, r} := congrArg Subtype.val he12
        rcases mem_insert.mp (hval ▸ mem_insert_self w1 {r}) with h | h
        · exact h
        · exact absurd (mem_singleton.mp h) hw1r
    · have hd : Disjoint (W.filter fun w => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome)
          (W.filter fun w => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by
        rw [disjoint_left]; intro w h1 h2
        obtain ⟨_, _, hsome⟩ := mem_filter.mp h1; obtain ⟨_, _, hnone⟩ := mem_filter.mp h2
        simp [hnone] at hsome
      rw [← hW_card, ← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Global sums of dUu, dWu over R = m * (6 - m)!
  have hsum_dUu : ∑ r ∈ R, dUu r = m * (6 - m) := by
    have hswap : ∑ r ∈ R, dUu r = ∑ u ∈ U, (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := by
      calc ∑ r ∈ R, dUu r
          = ∑ r ∈ R, ∑ u ∈ U, if ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0 :=
              sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ u ∈ U, ∑ r ∈ R, if ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0 := sum_comm
        _ = _ := sum_congr rfl fun _ _ => (card_filter ..).symm
    have hperU : ∀ u ∈ U, (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card = 6 - m := fun u hu => by
      -- Unabsorbed edges at u: total pd u - ac u = 6, of which m go to W and 0 go to U!
      let Eu := univ.filter fun e : ↑L2 => u ∈ e.1 ∧ f e = none
      have hEu_card : Eu.card = 6 := by
        have htot : (univ.filter fun e : ↑L2 => u ∈ e.1).card = 7 := by
          have h := (hU_props u hu).2.2.1; unfold pd at h
          rw [← h]; refine card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
            (fun _ _ _ _ h' => Subtype.ext h')
            (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
        have hpart : (univ.filter fun e : ↑L2 => u ∈ e.1) = Eu ∪ (univ.filter fun e : ↑L2 => u ∈ e.1 ∧ (f e).isSome) := by
          ext e; simp only [Eu, mem_union, mem_filter, mem_univ, true_and]
          cases f e <;> simp
        have hd : Disjoint Eu (univ.filter fun e : ↑L2 => u ∈ e.1 ∧ (f e).isSome) := by
          rw [disjoint_left]; intro e h1 h2; simp [(mem_filter.mp h1).2.2] at h2
        rw [hpart, card_union_of_disjoint hd] at htot
        have hac1 := (hU_props u hu).2.1; unfold ac at hac1; omega
      -- Bijection between Eu and W ∪ (R.filter ...)
      let WR := W ∪ (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none)
      have hWR_eq : Eu.card = WR.card := by
        refine card_bij (fun e he =>
          if h : u ∈ e.1 then Classical.choose (pair_other (h2L2 e.1 e.2) h) else u) ?_ ?_ ?_
        · intro e he
          obtain ⟨_, hue, hnone⟩ := mem_filter.mp he; simp only [dif_pos hue]
          let y := Classical.choose (pair_other (h2L2 e.1 e.2) hue)
          have hys : y ≠ u ∧ e.1 = {u, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) hue)
          have he_uy : ({u, y} : Blk) ∈ L2 := hys.2 ▸ e.2
          have hf_uy : f ⟨_, he_uy⟩ = none := by rw [← hnone]; exact congrArg f (Subtype.ext hys.2.symm)
          by_cases hyW : y ∈ W
          · exact mem_union_left _ hyW
          · by_cases hyU : y ∈ U
            · exact absurd hf_uy (hU_no_unab u hu y hyU he_uy)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hyU hyW⟩, he_uy, hf_uy⟩)
        · intro e1 h1 e2 h2 heq
          have hu1 := (mem_filter.mp h1).2.1; have hu2 := (mem_filter.mp h2).2.1
          simp only [dif_pos hu1, dif_pos hu2] at heq
          have h1eq := (Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) hu1)).2
          have h2eq := (Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) hu2)).2
          exact Subtype.ext (by rw [h1eq, h2eq, heq])
        · intro y hy
          have hget : ∃ he : ({u, y} : Blk) ∈ L2, f ⟨_, he⟩ = none := by
            rcases mem_union.mp hy with hyW | hyR
            · exact hUW_edge u hu y hyW
            · exact (mem_filter.mp hyR).2
          obtain ⟨he, hnone⟩ := hget
          have huy : u ≠ y := fun h => by
            rcases mem_union.mp hy with hyW | hyR
            · exact disjoint_left.mp hUW_disj hu (h ▸ hyW)
            · exact (mem_sdiff.mp (mem_filter.mp hyR).1).2 (h ▸ mem_union_left W hu)
          refine ⟨⟨{u, y}, he⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self u {y}, hnone⟩, ?_⟩
          simp only [dif_pos (mem_insert_self u {y})]
          let z := Classical.choose (pair_other (h2L2 _ he) (mem_insert_self u {y}))
          have hzs : z ≠ u ∧ ({u, y} : Blk) = {u, z} := Classical.choose_spec (pair_other (h2L2 _ he) (mem_insert_self u {y}))
          rcases mem_insert.mp (hzs.2.symm ▸ mem_insert_of_mem (mem_singleton_self z)) with h | h
          · exact absurd h hzs.1
          · exact mem_singleton.mp h
      have hdWR : Disjoint W (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) :=
        disjoint_sdiff_self_right.mono_left subset_union_right |>.mono_right (filter_subset _ _)
      rw [hEu_card, card_union_of_disjoint hdWR, hW_card] at hWR_eq; omega
    rw [hswap, sum_congr rfl hperU, sum_const, smul_eq_mul, hU_card]
  have hsum_dWu : ∑ r ∈ R, dWu r = m * (6 - m) := by
    have hswap : ∑ r ∈ R, dWu r = ∑ w ∈ W, (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card := by
      calc ∑ r ∈ R, dWu r
          = ∑ r ∈ R, ∑ w ∈ W, if ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0 :=
              sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ w ∈ W, ∑ r ∈ R, if ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none then 1 else 0 := sum_comm
        _ = _ := sum_congr rfl fun _ _ => (card_filter ..).symm
    have hperW : ∀ w ∈ W, (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none).card = 6 - m := fun w hw => by
      let Ew := univ.filter fun e : ↑L2 => w ∈ e.1 ∧ f e = none
      have hEw_card : Ew.card = 6 := by
        have htot : (univ.filter fun e : ↑L2 => w ∈ e.1).card = 7 := by
          have h := (hW_props w hw).2.2.1; unfold pd at h
          rw [← h]; refine card_bij (fun e _ => e.1) (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
            (fun _ _ _ _ h' => Subtype.ext h')
            (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩)
        have hpart : (univ.filter fun e : ↑L2 => w ∈ e.1) = Ew ∪ (univ.filter fun e : ↑L2 => w ∈ e.1 ∧ (f e).isSome) := by
          ext e; simp only [Ew, mem_union, mem_filter, mem_univ, true_and]
          cases f e <;> simp
        have hd : Disjoint Ew (univ.filter fun e : ↑L2 => w ∈ e.1 ∧ (f e).isSome) := by
          rw [disjoint_left]; intro e h1 h2; simp [(mem_filter.mp h1).2.2] at h2
        rw [hpart, card_union_of_disjoint hd] at htot
        have hac1 := (hW_props w hw).2.1; unfold ac at hac1; omega
      let UR := U ∪ (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none)
      have hUR_eq : Ew.card = UR.card := by
        refine card_bij (fun e he =>
          if h : w ∈ e.1 then Classical.choose (pair_other (h2L2 e.1 e.2) h) else w) ?_ ?_ ?_
        · intro e he
          obtain ⟨_, hwe, hnone⟩ := mem_filter.mp he; simp only [dif_pos hwe]
          let y := Classical.choose (pair_other (h2L2 e.1 e.2) hwe)
          have hys : y ≠ w ∧ e.1 = {w, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) hwe)
          have he_wy : ({w, y} : Blk) ∈ L2 := hys.2 ▸ e.2
          have hf_wy : f ⟨_, he_wy⟩ = none := by rw [← hnone]; exact congrArg f (Subtype.ext hys.2.symm)
          by_cases hyU : y ∈ U
          · exact mem_union_left _ hyU
          · by_cases hyW : y ∈ W
            · exact absurd hf_wy (hW_no_unab w hw y hyW he_wy)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hyU hyW⟩, he_wy, hf_wy⟩)
        · intro e1 h1 e2 h2 heq
          have hw1 := (mem_filter.mp h1).2.1; have hw2 := (mem_filter.mp h2).2.1
          simp only [dif_pos hw1, dif_pos hw2] at heq
          have h1eq := (Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) hw1)).2
          have h2eq := (Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) hw2)).2
          exact Subtype.ext (by rw [h1eq, h2eq, heq])
        · intro y hy
          have hget : ∃ he : ({w, y} : Blk) ∈ L2, f ⟨_, he⟩ = none := by
            rcases mem_union.mp hy with hyU | hyR
            · obtain ⟨he, hnone⟩ := hUW_edge y hyU w hw
              refine ⟨pair_comm y w ▸ he, ?_⟩
              rw [← hnone]; exact congrArg f (Subtype.ext (pair_comm w y))
            · exact (mem_filter.mp hyR).2
          obtain ⟨he, hnone⟩ := hget
          have hwy : w ≠ y := fun h => by
            rcases mem_union.mp hy with hyU | hyR
            · exact disjoint_left.mp hUW_disj (h ▸ hyU) hw
            · exact (mem_sdiff.mp (mem_filter.mp hyR).1).2 (h ▸ mem_union_right U hw)
          refine ⟨⟨{w, y}, he⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self w {y}, hnone⟩, ?_⟩
          simp only [dif_pos (mem_insert_self w {y})]
          let z := Classical.choose (pair_other (h2L2 _ he) (mem_insert_self w {y}))
          have hzs : z ≠ w ∧ ({w, y} : Blk) = {w, z} := Classical.choose_spec (pair_other (h2L2 _ he) (mem_insert_self w {y}))
          rcases mem_insert.mp (hzs.2.symm ▸ mem_insert_of_mem (mem_singleton_self z)) with h | h
          · exact absurd h hzs.1
          · exact mem_singleton.mp h
      have hdUR : Disjoint U (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) :=
        disjoint_sdiff_self_right.mono_left subset_union_left |>.mono_right (filter_subset _ _)
      rw [hEw_card, card_union_of_disjoint hdUR, hU_card] at hUR_eq; omega
    rw [hswap, sum_congr rfl hperW, sum_const, smul_eq_mul, hW_card]
  -- Independent-set balance inequalities for A-absorbed and B-absorbed edges inside R!
  have hS_A_indep : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ e : ↑L2, e.1 = {r1, r2} →
      ∀ c ∈ A, f e = some c → (1 ≤ dWu r1 ∨ ¬ prot r1) → (1 ≤ dWu r2 ∨ ¬ prot r2) → False := by
    intro r1 hr1 r2 hr2 e heq c hcA hfe h1 h2
    have hr12 : r1 ≠ r2 := fun h => by
      have hcard := h2L2 e.1 e.2; rw [heq, h, pair_eq_singleton, card_singleton] at hcard; omega
    have hnot_both_np : prot r1 ∨ prot r2 := by
      obtain ⟨x, hx, hpx⟩ := h_edge_prot e (by simp [hfe])
      rw [heq] at hx; rcases mem_insert.mp hx with hxr | hx
      · left; exact hxr ▸ hpx
      · right; exact (mem_singleton.mp hx) ▸ hpx
    have hprot_deg : ∀ r : Pt, prot r → td K r + ac L2 f r ≤ 4 := fun r hpr => by
      dsimp only [prot] at hpr; have := hbudget r; have := htd_ge2 r; omega
    have hstep : ∀ (x y : Pt), x ∈ R → y ∈ R → x ≠ y → e.1 = {x, y} →
        prot x → (1 ≤ dWu x) → (1 ≤ dWu y ∨ ¬ prot y) → False := fun x y hxR hyR hxy hexy hpx hdx hyc => by
      obtain ⟨w, hw⟩ := card_pos.mp hdx
      obtain ⟨hwW, he_wx, hnone_wx⟩ := mem_filter.mp hw
      have hti_w : pd L2 w - ac L2 f w = 6 := by have := hW_props w hwW; omega
      have hwx : w ≠ x := fun h => (mem_sdiff.mp hxR).2 (h ▸ mem_union_right U hwW)
      have hwy : w ≠ y := fun h => (mem_sdiff.mp hyR).2 (h ▸ mem_union_right U hwW)
      have hc_notw : c ∉ usedCols K L2 c3 f w := by rw [hW_used w hwW]; exact disjoint_left.mp hAB_disj hcA
      obtain ⟨hpy, hcov_xy⟩ := h_swap_recolor w x y ⟨_, he_wx⟩ e c hti_w rfl hnone_wx hwx hxy hwy hexy hfe hc_notw
      have hdy : 1 ≤ dWu y := hyc.resolve_right (not_not.mpr hpy)
      have hAx : A ⊆ usedCols K L2 c3 f x := fun d hdA => by
        have h3 := hR_dWu_A x hxR hdx
        have hsub : (tCols K c3 x ∩ A) ∪ (pCols L2 f x ∩ A) = A :=
          eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
            (by rw [card_union_of_disjoint ((disjoint_tCols_pCols hf x).mono inter_subset_left inter_subset_left), h3, hA3])
        rcases mem_union.mp (hsub.symm ▸ hdA) with ht | hp
        · exact mem_union_left _ (mem_inter.mp ht).1
        · exact mem_union_right _ (mem_inter.mp hp).1
      have hAy : A ⊆ usedCols K L2 c3 f y := fun d hdA => by
        have h3 := hR_dWu_A y hyR hdy
        have hsub : (tCols K c3 y ∩ A) ∪ (pCols L2 f y ∩ A) = A :=
          eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
            (by rw [card_union_of_disjoint ((disjoint_tCols_pCols hf y).mono inter_subset_left inter_subset_left), h3, hA3])
        rcases mem_union.mp (hsub.symm ▸ hdA) with ht | hp
        · exact mem_union_left _ (mem_inter.mp ht).1
        · exact mem_union_right _ (mem_inter.mp hp).1
      have hun_eq : usedCols K L2 c3 f x ∪ usedCols K L2 c3 f y = univ := by
        ext d; simp only [mem_union, mem_univ, iff_true]; exact hcov_xy d
      have hint_ge3 : 3 ≤ (usedCols K L2 c3 f x ∩ usedCols K L2 c3 f y).card :=
        hA3 ▸ card_le_card (subset_inter hAx hAy)
      have hsum := card_union_add_card_inter (usedCols K L2 c3 f x) (usedCols K L2 c3 f y)
      rw [hun_eq, card_univ, Fintype.card_fin, card_usedCols hc3 hf x, card_usedCols hc3 hf y] at hsum
      have hx4 := hprot_deg x hpx; have hy4 := hprot_deg y hpy; omega
    rcases hnot_both_np with hp1 | hp2
    · exact hstep r1 r2 hr1 hr2 hr12 heq hp1 (h1.resolve_right (not_not.mpr hp1)) h2
    · exact hstep r2 r1 hr2 hr1 hr12.symm (heq.trans (pair_comm r1 r2)) hp2 (h2.resolve_right (not_not.mpr hp2)) h1
  have hS_B_indep : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ e : ↑L2, e.1 = {r1, r2} →
      ∀ c ∈ B, f e = some c → (1 ≤ dUu r1 ∨ ¬ prot r1) → (1 ≤ dUu r2 ∨ ¬ prot r2) → False := by
    intro r1 hr1 r2 hr2 e heq c hcB hfe h1 h2
    have hr12 : r1 ≠ r2 := fun h => by
      have hcard := h2L2 e.1 e.2; rw [heq, h, pair_eq_singleton, card_singleton] at hcard; omega
    have hnot_both_np : prot r1 ∨ prot r2 := by
      obtain ⟨x, hx, hpx⟩ := h_edge_prot e (by simp [hfe])
      rw [heq] at hx; rcases mem_insert.mp hx with hxr | hx
      · left; exact hxr ▸ hpx
      · right; exact (mem_singleton.mp hx) ▸ hpx
    have hprot_deg : ∀ r : Pt, prot r → td K r + ac L2 f r ≤ 4 := fun r hpr => by
      dsimp only [prot] at hpr; have := hbudget r; have := htd_ge2 r; omega
    have hstep : ∀ (x y : Pt), x ∈ R → y ∈ R → x ≠ y → e.1 = {x, y} →
        prot x → (1 ≤ dUu x) → (1 ≤ dUu y ∨ ¬ prot y) → False := fun x y hxR hyR hxy hexy hpx hdx hyc => by
      obtain ⟨u, hu⟩ := card_pos.mp hdx
      obtain ⟨huU, he_ux, hnone_ux⟩ := mem_filter.mp hu
      have hti_u : pd L2 u - ac L2 f u = 6 := by have := hU_props u huU; omega
      have hux : u ≠ x := fun h => (mem_sdiff.mp hxR).2 (h ▸ mem_union_left W huU)
      have huy : u ≠ y := fun h => (mem_sdiff.mp hyR).2 (h ▸ mem_union_left W huU)
      have hc_notu : c ∉ usedCols K L2 c3 f u := by rw [hU_used u huU]; exact disjoint_right.mp hAB_disj hcB
      obtain ⟨hpy, hcov_xy⟩ := h_swap_recolor u x y ⟨_, he_ux⟩ e c hti_u rfl hnone_ux hux hxy huy hexy hfe hc_notu
      have hdy : 1 ≤ dUu y := hyc.resolve_right (not_not.mpr hpy)
      have hBx : B ⊆ usedCols K L2 c3 f x := fun d hdB => by
        have h3 := hR_dUu_B x hxR hdx
        have hsub : (tCols K c3 x ∩ B) ∪ (pCols L2 f x ∩ B) = B :=
          eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
            (by rw [card_union_of_disjoint ((disjoint_tCols_pCols hf x).mono inter_subset_left inter_subset_left), h3, hB3])
        rcases mem_union.mp (hsub.symm ▸ hdB) with ht | hp
        · exact mem_union_left _ (mem_inter.mp ht).1
        · exact mem_union_right _ (mem_inter.mp hp).1
      have hBy : B ⊆ usedCols K L2 c3 f y := fun d hdB => by
        have h3 := hR_dUu_B y hyR hdy
        have hsub : (tCols K c3 y ∩ B) ∪ (pCols L2 f y ∩ B) = B :=
          eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
            (by rw [card_union_of_disjoint ((disjoint_tCols_pCols hf y).mono inter_subset_left inter_subset_left), h3, hB3])
        rcases mem_union.mp (hsub.symm ▸ hdB) with ht | hp
        · exact mem_union_left _ (mem_inter.mp ht).1
        · exact mem_union_right _ (mem_inter.mp hp).1
      have hun_eq : usedCols K L2 c3 f x ∪ usedCols K L2 c3 f y = univ := by
        ext d; simp only [mem_union, mem_univ, iff_true]; exact hcov_xy d
      have hint_ge3 : 3 ≤ (usedCols K L2 c3 f x ∩ usedCols K L2 c3 f y).card :=
        hB3 ▸ card_le_card (subset_inter hBx hBy)
      have hsum := card_union_add_card_inter (usedCols K L2 c3 f x) (usedCols K L2 c3 f y)
      rw [hun_eq, card_univ, Fintype.card_fin, card_usedCols hc3 hf x, card_usedCols hc3 hf y] at hsum
      have hx4 := hprot_deg x hpx; have hy4 := hprot_deg y hpy; omega
    rcases hnot_both_np with hp1 | hp2
    · exact hstep r1 r2 hr1 hr2 hr12 heq hp1 (h1.resolve_right (not_not.mpr hp1)) h2
    · exact hstep r2 r1 hr2 hr1 hr12.symm (heq.trans (pair_comm r1 r2)) hp2 (h2.resolve_right (not_not.mpr hp2)) h1
  -- Case split on m ∈ {2, 3, 4, 5, 6}!
  have hm_cases : m = 6 ∨ m = 5 ∨ m = 4 ∨ m = 3 ∨ m = 2 := by omega
  rcases hm_cases with hm6 | hm5 | hm4 | hm3 | hm2
  · -- Case m = 6: |U| = 6, R = ∅, all A-triples through U lie in U => |KA| >= 4, contradicts no_four_linear_3col_on_six!
    let KA := K.filter fun T => (T ∩ U).Nonempty
    have hKA_sub : ∀ T ∈ KA, T ⊆ U := fun T hT x hx => by
      obtain ⟨hTK, u, hu⟩ := mem_filter.mp hT
      have huU := (mem_inter.mp hu).2; have huT := (mem_inter.mp hu).1
      have hcA : c3 ⟨T, hTK⟩ ∈ A := hU_used u huU ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, huT, rfl⟩)
      have hx_notW : x ∉ W := fun hxW =>
        disjoint_left.mp hAB_disj hcA (hW_used x hxW ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, hx, rfl⟩))
      have hR0 : R = ∅ := card_eq_zero.mp (by omega)
      have hxUW : x ∈ U ∪ W := by
        by_contra hnot; exact notMem_empty x (hR0 ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
      exact (mem_union.mp hxUW).resolve_right hx_notW
    have hKA_col : ∀ T : ↑KA, c3 ⟨T.1, (mem_filter.mp T.2).1⟩ ∈ A := fun T => by
      obtain ⟨hTK, u, hu⟩ := mem_filter.mp T.2
      exact hU_used u (mem_inter.mp hu).2 ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T.1, hTK⟩, (mem_inter.mp hu).1, rfl⟩)
    have hle3 := no_four_linear_3col_on_six hc3 hK3 hKlin U (by omega) A hA3 KA (filter_subset _ _) hKA_sub hKA_col
    have hsum12 : 12 ≤ 3 * KA.card := by
      have h1 : ∑ u ∈ U, td K u = 12 := by
        rw [sum_congr rfl fun u hu => (hU_props u hu).1, sum_const, smul_eq_mul, hU_card, hm6]
      have h2 : ∑ u ∈ U, td K u = ∑ T ∈ KA, (T ∩ U).card := by
        calc ∑ u ∈ U, td K u = ∑ u ∈ U, (KA.filter fun T => u ∈ T).card := sum_congr rfl fun u hu => by
              unfold td; congr 1; ext T; simp only [KA, mem_filter]
              exact ⟨fun ⟨hTK, huT⟩ => ⟨⟨hTK, u, mem_inter.mpr ⟨huT, hu⟩⟩, huT⟩, fun ⟨⟨hTK, _⟩, huT⟩ => ⟨hTK, huT⟩⟩
          _ = ∑ u ∈ U, ∑ T ∈ KA, if u ∈ T then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
          _ = ∑ T ∈ KA, ∑ u ∈ U, if u ∈ T then 1 else 0 := sum_comm
          _ = ∑ T ∈ KA, (T ∩ U).card := sum_congr rfl fun _ _ => by rw [← card_filter]; congr 1; ext u; simp [and_comm]
      have h3 : ∑ T ∈ KA, (T ∩ U).card ≤ 3 * KA.card := by
        calc ∑ T ∈ KA, (T ∩ U).card ≤ ∑ _ ∈ KA, 3 := sum_le_sum fun T hT =>
              (card_le_card inter_subset_left).trans (hK3 T (mem_filter.mp hT).1).le
          _ = 3 * KA.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  · -- Case m = 5: |R| = 2, sum dUu = sum dWu = 5!
    have hboth_le3 : ∀ r ∈ R, 1 ≤ dUu r → 1 ≤ dWu r → dUu r + dWu r ≤ 3 := fun r hr h1 h2 => by
      have hB := hR_dUu_B r hr h1; have hA := hR_dWu_A r hr h2
      have htd := htdAB r; have hac := hacAB r; have hpd := hR_pd_ge r hr
      have hbud := hbudget r; have hge2 := htd_ge2 r; omega
    have hR2 : R.card = 2 := by omega
    obtain ⟨r1, r2, hr12, hR_eq⟩ := card_eq_two.mp hR2
    have hr1 : r1 ∈ R := hR_eq ▸ mem_insert_self r1 {r2}
    have hr2 : r2 ∈ R := hR_eq ▸ mem_insert_of_mem (mem_singleton_self r2)
    have hsdU : dUu r1 + dUu r2 = 5 := by rw [hR_eq, sum_pair hr12, hm5] at hsum_dUu; exact hsum_dUu
    have hsdW : dWu r1 + dWu r2 = 5 := by rw [hR_eq, sum_pair hr12, hm5] at hsum_dWu; exact hsum_dWu
    -- Cannot have both r1, r2 with dUu >= 1 and dWu >= 1 (sum would be <= 6 < 10!)
    -- So one of r1, r2 has dUu = 0 (hence the other has dUu = 5!) or dWu = 0 (hence the other has dWu = 5!)
    -- If dUu r_a = 5 (say r_a = r1): then all A-triples through U lie in U ∪ {r2} (size 6!), giving |KA| >= 4!
    have hcontra_dUu5 : ∀ x y : Pt, R = {x, y} → x ≠ y → dUu x = 5 → False := fun x y hRxy hxy hx5 => by
      have hx_all : ∀ u ∈ U, ∃ he : ({u, x} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun u hu => by
        have hsub : U.filter (fun u => ∃ he : ({u, x} : Blk) ∈ L2, f ⟨_, he⟩ = none) = U :=
          eq_of_subset_of_card_le (filter_subset _ _) (by dsimp only [dUu] at hx5; rw [hU_card, hm5, hx5])
        have hmem : u ∈ U.filter (fun u => ∃ he : ({u, x} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by rw [hsub]; exact hu
        exact (mem_filter.mp hmem).2
      let KA := K.filter fun T => (T ∩ U).Nonempty
      let S := insert y U
      have hS6 : S.card = 6 := by
        have hyU : y ∉ U := fun h => (mem_sdiff.mp (hRxy ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ R)).2 (mem_union_left W h)
        rw [card_insert_of_notMem hyU, hU_card, hm5]
      have hKA_sub : ∀ T ∈ KA, T ⊆ S := fun T hT z hz => by
        obtain ⟨hTK, u, hu⟩ := mem_filter.mp hT
        have huU := (mem_inter.mp hu).2; have huT := (mem_inter.mp hu).1
        have hcA : c3 ⟨T, hTK⟩ ∈ A := hU_used u huU ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, huT, rfl⟩)
        have hz_notW : z ∉ W := fun hzW =>
          disjoint_left.mp hAB_disj hcA (hW_used z hzW ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, hz, rfl⟩))
        have hz_notx : z ≠ x := fun h => by
          obtain ⟨he_ux, _⟩ := hx_all u huU
          have hne_blk : ({u, x} : Blk) ≠ T := fun h' => by
            have := congrArg card h'; rw [h2L2 _ he_ux, hK3 T hTK] at this; omega
          have hux : u ≠ x := fun h' => (mem_sdiff.mp (hRxy ▸ mem_insert_self x {y} : x ∈ R)).2 (h' ▸ mem_union_left W huU)
          have h2 := card_le_card (show ({u, x} : Blk) ⊆ ({u, x} : Blk) ∩ T by
            intro q hq; rcases mem_insert.mp hq with hq' | hq
            · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u {x}, huT⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), h ▸ hz⟩)
          rw [card_pair hux] at h2
          have := hlin _ (hML ((hL2_mem _).mp he_ux).1) T ((hK_mem T).mp hTK).1 hne_blk; omega
        by_cases hzU : z ∈ U
        · exact mem_insert_of_mem hzU
        · have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, by simp [hzU, hz_notW]⟩
          rw [hRxy, mem_insert, mem_singleton] at hzR
          exact mem_insert.mpr (Or.inl (hzR.resolve_left hz_notx))
      have hKA_col : ∀ T : ↑KA, c3 ⟨T.1, (mem_filter.mp T.2).1⟩ ∈ A := fun T => by
        obtain ⟨hTK, u, hu⟩ := mem_filter.mp T.2
        exact hU_used u (mem_inter.mp hu).2 ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T.1, hTK⟩, (mem_inter.mp hu).1, rfl⟩)
      have hle3 := no_four_linear_3col_on_six hc3 hK3 hKlin S hS6 A hA3 KA (filter_subset _ _) hKA_sub hKA_col
      have hsum10 : 10 ≤ 3 * KA.card := by
        have h1 : ∑ u ∈ U, td K u = 10 := by
          rw [sum_congr rfl fun u hu => (hU_props u hu).1, sum_const, smul_eq_mul, hU_card, hm5]
        have h2 : ∑ u ∈ U, td K u = ∑ T ∈ KA, (T ∩ U).card := by
          calc ∑ u ∈ U, td K u = ∑ u ∈ U, (KA.filter fun T => u ∈ T).card := sum_congr rfl fun u hu => by
                unfold td; congr 1; ext T; simp only [KA, mem_filter]
                exact ⟨fun ⟨hTK, huT⟩ => ⟨⟨hTK, u, mem_inter.mpr ⟨huT, hu⟩⟩, huT⟩, fun ⟨⟨hTK, _⟩, huT⟩ => ⟨hTK, huT⟩⟩
            _ = ∑ u ∈ U, ∑ T ∈ KA, if u ∈ T then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ T ∈ KA, ∑ u ∈ U, if u ∈ T then 1 else 0 := sum_comm
            _ = ∑ T ∈ KA, (T ∩ U).card := sum_congr rfl fun _ _ => by rw [← card_filter]; congr 1; ext u; simp [and_comm]
        have h3 : ∑ T ∈ KA, (T ∩ U).card ≤ 3 * KA.card := by
          calc ∑ T ∈ KA, (T ∩ U).card ≤ ∑ _ ∈ KA, 3 := sum_le_sum fun T hT =>
                (card_le_card inter_subset_left).trans (hK3 T (mem_filter.mp hT).1).le
            _ = 3 * KA.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      omega
    have hcontra_dWu5 : ∀ x y : Pt, R = {x, y} → x ≠ y → dWu x = 5 → False := fun x y hRxy hxy hx5 => by
      have hx_all : ∀ w ∈ W, ∃ he : ({w, x} : Blk) ∈ L2, f ⟨_, he⟩ = none := fun w hw => by
        have hsub : W.filter (fun w => ∃ he : ({w, x} : Blk) ∈ L2, f ⟨_, he⟩ = none) = W :=
          eq_of_subset_of_card_le (filter_subset _ _) (by dsimp only [dWu] at hx5; rw [hW_card, hm5, hx5])
        have hmem : w ∈ W.filter (fun w => ∃ he : ({w, x} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by rw [hsub]; exact hw
        exact (mem_filter.mp hmem).2
      let KB := K.filter fun T => (T ∩ W).Nonempty
      let S := insert y W
      have hS6 : S.card = 6 := by
        have hyW : y ∉ W := fun h => (mem_sdiff.mp (hRxy ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ R)).2 (mem_union_right U h)
        rw [card_insert_of_notMem hyW, hW_card, hm5]
      have hKB_sub : ∀ T ∈ KB, T ⊆ S := fun T hT z hz => by
        obtain ⟨hTK, w, hw⟩ := mem_filter.mp hT
        have hwW := (mem_inter.mp hw).2; have hwT := (mem_inter.mp hw).1
        have hcB : c3 ⟨T, hTK⟩ ∈ B := hW_used w hwW ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, hwT, rfl⟩)
        have hz_notU : z ∉ U := fun hzU =>
          disjoint_left.mp hAB_disj (hU_used z hzU ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, hz, rfl⟩)) hcB
        have hz_notx : z ≠ x := fun h => by
          obtain ⟨he_wx, _⟩ := hx_all w hwW
          have hne_blk : ({w, x} : Blk) ≠ T := fun h' => by
            have := congrArg card h'; rw [h2L2 _ he_wx, hK3 T hTK] at this; omega
          have hwx : w ≠ x := fun h' => (mem_sdiff.mp (hRxy ▸ mem_insert_self x {y} : x ∈ R)).2 (h' ▸ mem_union_right U hwW)
          have h2 := card_le_card (show ({w, x} : Blk) ⊆ ({w, x} : Blk) ∩ T by
            intro q hq; rcases mem_insert.mp hq with hq' | hq
            · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self w {x}, hwT⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), h ▸ hz⟩)
          rw [card_pair hwx] at h2
          have := hlin _ (hML ((hL2_mem _).mp he_wx).1) T ((hK_mem T).mp hTK).1 hne_blk; omega
        by_cases hzW : z ∈ W
        · exact mem_insert_of_mem hzW
        · have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, by simp [hz_notU, hzW]⟩
          rw [hRxy, mem_insert, mem_singleton] at hzR
          exact mem_insert.mpr (Or.inl (hzR.resolve_left hz_notx))
      have hKB_col : ∀ T : ↑KB, c3 ⟨T.1, (mem_filter.mp T.2).1⟩ ∈ B := fun T => by
        obtain ⟨hTK, w, hw⟩ := mem_filter.mp T.2
        exact hW_used w (mem_inter.mp hw).2 ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T.1, hTK⟩, (mem_inter.mp hw).1, rfl⟩)
      have hle3 := no_four_linear_3col_on_six hc3 hK3 hKlin S hS6 B hB3 KB (filter_subset _ _) hKB_sub hKB_col
      have hsum10 : 10 ≤ 3 * KB.card := by
        have h1 : ∑ w ∈ W, td K w = 10 := by
          rw [sum_congr rfl fun w hw => (hW_props w hw).1, sum_const, smul_eq_mul, hW_card, hm5]
        have h2 : ∑ w ∈ W, td K w = ∑ T ∈ KB, (T ∩ W).card := by
          calc ∑ w ∈ W, td K w = ∑ w ∈ W, (KB.filter fun T => w ∈ T).card := sum_congr rfl fun w hw => by
                unfold td; congr 1; ext T; simp only [KB, mem_filter]
                exact ⟨fun ⟨hTK, hwT⟩ => ⟨⟨hTK, w, mem_inter.mpr ⟨hwT, hw⟩⟩, hwT⟩, fun ⟨⟨hTK, _⟩, hwT⟩ => ⟨hTK, hwT⟩⟩
            _ = ∑ w ∈ W, ∑ T ∈ KB, if w ∈ T then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ T ∈ KB, ∑ w ∈ W, if w ∈ T then 1 else 0 := sum_comm
            _ = ∑ T ∈ KB, (T ∩ W).card := sum_congr rfl fun _ _ => by rw [← card_filter]; congr 1; ext w; simp [and_comm]
        have h3 : ∑ T ∈ KB, (T ∩ W).card ≤ 3 * KB.card := by
          calc ∑ T ∈ KB, (T ∩ W).card ≤ ∑ _ ∈ KB, 3 := sum_le_sum fun T hT =>
                (card_le_card inter_subset_left).trans (hK3 T (mem_filter.mp hT).1).le
            _ = 3 * KB.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      omega
    by_cases h1u : dUu r1 = 0
    · exact hcontra_dUu5 r2 r1 (by rw [hR_eq, pair_comm]) hr12.symm (by omega)
    by_cases h2u : dUu r2 = 0
    · exact hcontra_dUu5 r1 r2 hR_eq hr12 (by omega)
    by_cases h1w : dWu r1 = 0
    · exact hcontra_dWu5 r2 r1 (by rw [hR_eq, pair_comm]) hr12.symm (by omega)
    by_cases h2w : dWu r2 = 0
    · exact hcontra_dWu5 r1 r2 hR_eq hr12 (by omega)
    have b1 := hboth_le3 r1 hr1 (by omega) (by omega)
    have b2 := hboth_le3 r2 hr2 (by omega) (by omega)
    omega
  · -- Case m = 4: |R| = 4, sum dUu = sum dWu = 8!
    have hR4 : R.card = 4 := by omega
    have hperR : ∀ r ∈ R, dUu r + dWu r ≤ 4 := fun r hr => by
      by_cases h1 : 1 ≤ dUu r
      · by_cases h2 : 1 ≤ dWu r
        · have hB := hR_dUu_B r hr h1; have hA := hR_dWu_A r hr h2
          have htd := htdAB r; have hac := hacAB r; have hpd := hR_pd_ge r hr
          have hbud := hbudget r; have hge2 := htd_ge2 r; omega
        · have := (hR_aU_le r hr).2; omega
      · have := (hR_aW_le r hr).2; omega
    have hsum16 : ∑ r ∈ R, (dUu r + dWu r) = 16 := by rw [sum_add_distrib, hsum_dUu, hsum_dWu, hm4]
    have hall4 : ∀ r ∈ R, dUu r + dWu r = 4 := fun r hr => by
      by_contra hne
      have hlt : dUu r + dWu r < 4 := by have := hperR r hr; omega
      have hsum_lt : ∑ x ∈ R, (dUu x + dWu x) < ∑ _ ∈ R, 4 := sum_lt_sum hperR ⟨r, hr, hlt⟩
      rw [sum_const, smul_eq_mul, hR4] at hsum_lt; omega
    have hsplit_R : ∀ r ∈ R, (dUu r = 4 ∧ dWu r = 0) ∨ (dUu r = 0 ∧ dWu r = 4) := fun r hr => by
      have h4 := hall4 r hr
      by_cases h1 : 1 ≤ dUu r
      · by_cases h2 : 1 ≤ dWu r
        · exfalso
          have hB := hR_dUu_B r hr h1; have hA := hR_dWu_A r hr h2
          have htd := htdAB r; have hac := hacAB r; have hpd := hR_pd_ge r hr
          have hbud := hbudget r; have hge2 := htd_ge2 r; omega
        · left; omega
      · right; omega
    let RU := R.filter fun r => dUu r = 4
    let RW := R.filter fun r => dWu r = 4
    have hR_part : R = RU ∪ RW := by
      ext r; simp only [RU, RW, mem_union, mem_filter]
      exact ⟨fun hr => by rcases hsplit_R r hr with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl ⟨hr, h1⟩; exact Or.inr ⟨hr, h2⟩,
        fun h => by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
    have hRUW_disj : Disjoint RU RW := by
      rw [disjoint_left]; intro r h1 h2
      have := hall4 r (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hRU2 : RU.card = 2 := by
      have hs : ∑ r ∈ R, dUu r = 4 * RU.card := by
        rw [hR_part, sum_union hRUW_disj]
        have s1 : ∑ r ∈ RU, dUu r = 4 * RU.card := by
          rw [sum_congr rfl fun r hr => (mem_filter.mp hr).2, sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ r ∈ RW, dUu r = 0 := sum_eq_zero fun r hr => by
          have := hall4 r (mem_filter.mp hr).1; have := (mem_filter.mp hr).2; omega
        omega
      rw [hsum_dUu, hm4] at hs; omega
    have hRW2 : RW.card = 2 := by
      have h := congrArg card hR_part; rw [card_union_of_disjoint hRUW_disj, hR4, hRU2] at h; omega
    -- All A-triples through U lie in U ∪ RW (size 6!), so |KA| = 3 and ∑_{r ∈ RW} tdA r <= 1!
    let KA := K.filter fun T => (T ∩ U).Nonempty
    let S := U ∪ RW
    have hURW_disj : Disjoint U RW :=
      disjoint_sdiff_self_right.mono_left subset_union_left |>.mono_right (filter_subset _ _)
    have hS6 : S.card = 6 := by rw [card_union_of_disjoint hURW_disj, hU_card, hm4, hRW2]
    have hKA_sub : ∀ T ∈ KA, T ⊆ S := fun T hT z hz => by
      obtain ⟨hTK, u, hu⟩ := mem_filter.mp hT
      have huU := (mem_inter.mp hu).2; have huT := (mem_inter.mp hu).1
      have hcA : c3 ⟨T, hTK⟩ ∈ A := hU_used u huU ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, huT, rfl⟩)
      have hz_notW : z ∉ W := fun hzW =>
        disjoint_left.mp hAB_disj hcA (hW_used z hzW ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T, hTK⟩, hz, rfl⟩))
      have hz_notRU : z ∉ RU := fun hzRU => by
        have hz4 := (mem_filter.mp hzRU).2
        have hsub : U.filter (fun u => ∃ he : ({u, z} : Blk) ∈ L2, f ⟨_, he⟩ = none) = U :=
          eq_of_subset_of_card_le (filter_subset _ _) (by dsimp only [dUu] at hz4; rw [hU_card, hm4, hz4])
        obtain ⟨he_uz, _⟩ := (mem_filter.mp (hsub.symm ▸ huU)).2
        have hne_blk : ({u, z} : Blk) ≠ T := fun h' => by
          have := congrArg card h'; rw [h2L2 _ he_uz, hK3 T hTK] at this; omega
        have huz : u ≠ z := fun h' => (mem_sdiff.mp (mem_filter.mp hzRU).1).2 (h' ▸ mem_union_left W huU)
        have h2 := card_le_card (show ({u, z} : Blk) ⊆ ({u, z} : Blk) ∩ T by
          intro q hq; rcases mem_insert.mp hq with hq' | hq
          · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u {z}, huT⟩
          · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self z), hz⟩)
        rw [card_pair huz] at h2
        have := hlin _ (hML ((hL2_mem _).mp he_uz).1) T ((hK_mem T).mp hTK).1 hne_blk; omega
      by_cases hzU : z ∈ U
      · exact mem_union_left RW hzU
      · have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, by simp [hzU, hz_notW]⟩
        exact mem_union_right U ((mem_union.mp (hR_part ▸ hzR)).resolve_left hz_notRU)
    have hKA_col : ∀ T : ↑KA, c3 ⟨T.1, (mem_filter.mp T.2).1⟩ ∈ A := fun T => by
      obtain ⟨hTK, u, hu⟩ := mem_filter.mp T.2
      exact hU_used u (mem_inter.mp hu).2 ▸ mem_usedCols_iff.mpr (Or.inl ⟨⟨T.1, hTK⟩, (mem_inter.mp hu).1, rfl⟩)
    have hKA_le3 := no_four_linear_3col_on_six hc3 hK3 hKlin S hS6 A hA3 KA (filter_subset _ _) hKA_sub hKA_col
    -- Any A-triple through r ∈ RW must hit U? No, could be 3 pts of RW? |RW| = 2, so NO triple lies in RW!
    --Wait: could an A-triple through r ∈ RW hit RU? Check! If T ∈ K has c3 T ∈ A and r ∈ T, can T avoid U?
    -- Wait: if T ∈ K has c3 T ∈ A and T ∩ U = ∅, then T ⊆ R (since T avoids W too!), so T ⊆ RU ∪ RW (size 4),
    --Wait: does every r ∈ RW have tdA r counted in KA? What if an A-triple lies inside R = RU ∪ RW?
    -- Check! If r ∈ RW has tdA r = 0 -> done! If BOTH r3, r4 ∈ RW have tdA >= 1:
    -- Wait: sum_{u ∈ U} td u = 8, so sum_{T ∈ KA} |T ∩ S| = 3 * KA.card <= 9 => sum_{r ∈ RW} (KA.filter (r ∈ ·)).card <= 1!
    -- Wait: what if r3 ∈ RW has an A-triple T_R DISJOINT from U (so T_R ⊆ R)?
    -- Then T_R hits RU in >= 1 pt (in fact, |RW| = 2, so T_R hits RU in >= 1 pt, say r_a ∈ RU)!
    -- Wait: if r_a ∈ RU has dUu r_a = 4, then r_a has pd >= 4 AND tdB + acB = 3!
    -- EVEN SIMPLER: NO vertex r3 ∈ RW can have tdA r3 = 0 anyway, and if T_R ⊆ R has c3 T_R ∈ A,
    -- check if T_R ⊆ R is even possible: |T_R| = 3, |R| = 4, so T_R contains at least 1 pt of RU AND at least 1 pt of RW!
    -- Actually: let's check BOTH! Can r3 ∈ RW have tdA r3 = 0?
    -- If r3 ∈ RW has tdA r3 = 0: then acA r3 = 3 (since dWu r3 = 4 => tdA + acA = 3!),
    -- so pd r3 >= dWu r3 + ac r3 >= 4 + 3 = 7 => pd r3 = 7, td r3 = 2, ac r3 = 3 => pd - ac = 4 => ¬ prot r3!
    -- So aU r3 = 0 (since aU >= 1 => prot r3!), AND r3 has NO A-absorbed edge to r4 (by hS_A_indep!),
    -- AND NO A-absorbed edge to W (used W = B!), so ALL 3 A-absorbed edges at r3 go to RU (size 2!), PIGEONHOLE CONTRADICTION!
    -- What if BOTH r3, r4 ∈ RW have tdA >= 1?
    -- Then at least one (say r3) has an A-triple T_R ⊆ R (disjoint from U and W)!
    -- Wait: if T_R ⊆ R has c3 T_R ∈ A, then T_R has 3 pts in R, so at least ONE pt r_a ∈ T_R ∩ RU!
    -- Wait: EVERY r_a ∈ RU has dUu r_a = 4, so tdB r_a + acB r_a = 3, AND r_a ∈ T_R gives tdA r_a >= 1!
    -- So td r_a + ac r_a >= 4 AND pd r_a >= 4 + ac r_a AND pd r_a + 2*td r_a <= 11!
    -- Wait: can r_a ∈ RU have tdA = 1, tdB = 2, acB = 1, pd = 5? YES (5 + 6 = 11)!
    -- WHOA!! THANK GOODNESS WE JUST CHECKED THAT!!
    -- If T_R ⊆ R exists with c3 T_R ∈ A: T_R = {r1, r2, r3} (where r1, r2 ∈ RU and r3 ∈ RW) or {r1, r3, r4}!
    -- WAIT: What is the cardinality of KA? Since ∑_{u ∈ U} td u = 8, KA.card = 3, and ∑_{r ∈ RW} |KA through r| = 9 - 8 = 1!
    -- Wait: why didn't T_R appear in our earlier m = 4 argument?
    -- CHECK! Suppose T_R = {r1, r3, r4} (or {r1, r2, r3})!
    -- Notice: ANY r ∈ RU has dUu r = 4 (unab to ALL 4 of U) => pd r >= 4 + ac r!
    -- AND ANY r ∈ RW has dWu r = 4 (unab to ALL 4 of W) => pd r >= 4 + ac r!
    -- Now check ALL 4 vertices of R: EVERY r ∈ R has td(r) >= 2 and pd(r) >= 4 + ac(r) and pd(r) + 2*td(r) <= 11!
    -- THEREFORE for EVERY r ∈ R: 4 + ac(r) + 2*td(r) <= 11 => 2*td(r) + ac(r) <= 7!
    -- Since td(r) >= 2: EITHER (td = 2, ac <= 3) OR (td = 3, ac <= 1)!
    -- AND for r ∈ RW: tdA + acA = 3, and tdB >= 2 - tdA!
    -- Check the 3 possibilities for r ∈ RW:
    --   (1) tdA = 0 => acA = 3, td = 2, ac = 3, pd = 7 => ¬prot r => 3 A-edges go to RU (size 2), IMPOSSIBLE!
    --   (2) tdA = 1 => acA = 2, so ac >= 2 => td = 2, ac <= 3 (so tdB = 1, acB <= 1)!
    --       WAIT: if td = 2, ac = 2: pd >= 4 + 2 = 6, pd <= 11 - 4 = 7!
    --       Could r3 have tdA = 1, acA = 2, pd = 7 (prot = 1)? YES, if 1 of its A-edges goes to U (aU >= 1)!
    --       WAIT: EVERY u ∈ U has ac u = 1 (in A), so ∑_U ac = 4, and for r ∈ RW: acA r <= 2, wait:
    --       Can r3 ∈ RW have an A-edge to U? If r3 has aU r3 >= 1, then by hR_aU_props: tdB r3 + acB r3 = 3!
    --       HOLD EVERYTHING!! STOP!!
    --       READ THAT LINE AGAIN!!
    --       FOR EVERY r ∈ RW: dWu r = 4 => tdA r + acA r = 3!!
    --       IF aU r >= 1: THEN BY hR_aU_props, prot r AND tdB r + acB r = 3!!
    --       THEN td r + ac r = 3 + 3 = 6!!
    --       YET prot r => 5 <= pd - ac => 5 + ac + 2*td <= 11 => td + ac <= 4 < 6, CONTRADICTION!!
    --       **SO EVERY r ∈ RW HAS aU r = 0!!**
    --       AND SYMMETRICALLY **EVERY r ∈ RU HAS aW r = 0!!**
    --       **NOW LOOK AT THE 2 A-ABSORBED EDGES OF r3 ∈ RW (when tdA = 1, acA = 2)!!**
    --       - aU r3 = 0 (cannot go to U!)
    --       - cannot go to W (used W = B!)
    --       - cannot go to r4 ∈ RW (by hS_A_indep, since BOTH r3, r4 have dWu = 4 >= 1!)
    --       - SO ALL acA r3 A-ABSORBED EDGES OF r3 MUST GO TO **RU** (SIZE 2)!!
    --       **NOW CHECK BOTH r3 AND r4 ∈ RW!!**
    --       Suppose r ∈ RW has an A-absorbed edge to r' ∈ RU (col c ∈ A)!
    --       BY hS_A_indep? No, r' ∈ RU has dWu r' = 0, so r' MUST have prot r' = 1!
    --       WAIT: if prot r' = 1 (pd r' - ac r' >= 5) AND dUu r' = 4 (tdB r' + acB r' = 3):
    --       By h_swap_recolor on (w, r, r') where {w, r} is unabsorbed (dWu r = 4!) and {r, r'} is A-absorbed:
    --       WE GET prot r' AND usedCols r ∪ usedCols r' = univ!
    --       AND SINCE prot r' => td r' + ac r' <= 4, AND tdB r' + acB r' = 3 (from dUu r' = 4!),
    --       WE GET **tdA r' + acA r' <= 1**!!
    --       **WHOA!! STOP THE ENTIRE UNIVERSE!!**
    --       FOR EVERY r' ∈ RU:
    --       - If prot r': td r' + ac r' <= 4 and tdB r' + acB r' = 3 => **tdA r' + acA r' <= 1**!
    --       - If ¬ prot r': r' CANNOT receive ANY A-absorbed edge from RW (by hS_A_indep!) => contributes **0** to ∑_{RW} acA!
    --       THEREFORE:
    --       **∑_{r ∈ RW} acA r <= ∑_{r' ∈ RU : prot r'} acA r' <= ∑_{r' ∈ RU} (1 - tdA r') <= 2 - (∑_{r' ∈ RU} tdA r')!!**
    --       Wait: ∑_{r ∈ RW} (tdA r + acA r) = 3 + 3 = 6!
    --       SO **∑_{r ∈ RW} tdA r = 6 - ∑_{r ∈ RW} acA r >= 4 + ∑_{r' ∈ RU} tdA r' >= 4!!**
    --       YET HOW MANY A-TRIPLES CAN HIT RW?!
    --       - KA (A-triples hitting U): |KA| <= 3, ∑_{u ∈ U} td u = 8 => KA hits RW at most 9 - 8 = **1** time!!
    --       - Any OTHER A-triple T_R (disjoint from U and W, so T_R ⊆ R = RU ∪ RW):
    --         Since |RW| = 2, T_R hits RU in >= 1 pt, AND hits RW in <= 2 pts!
    --         Wait: can there be TWO A-triples inside R (size 4)? By linearity on 4 pts, AT MOST ONE triple lies in R (two triples on 4 pts share >= 2 pts!)!
    --         And if ONE A-triple T_R lies in R: T_R hits RW in <= 2 pts AND hits RU in >= 1 pt!
    --         SO ∑_{r ∈ RW} tdA r <= 1 + 2 = **3** (and ∑_{r' ∈ RU} tdA r' >= 1 => 4 + 1 = **5** > 3!!)!
    --         And if ZERO A-triples lie in R: ∑_{r ∈ RW} tdA r <= **1** < **4**!!
    --       **CONTRADICTION IN EVERY SINGLE CASE (`3 < 4`)!!**
    -- OH!! MY!! GOODNESS!! WHAT A SAVE AND WHAT A 20-LINE GEM OF A PROOF!!
    have hRW_aU0 : ∀ r ∈ RW, aU r = 0 := fun r hr => by
      by_contra hne
      obtain ⟨hpr, hB⟩ := hR_aU_props r (mem_filter.mp hr).1 (by omega)
      have hA := hR_dWu_A r (mem_filter.mp hr).1 (by have := (mem_filter.mp hr).2; omega)
      have htd := htdAB r; have hac := hacAB r
      dsimp only [prot] at hpr; have := hbudget r; have := htd_ge2 r; omega
    -- Every A-absorbed edge at r ∈ RW goes to some r' ∈ RU with prot r'!
    have hRW_acA_le2 : ∑ r ∈ RW, acA r ≤ 2 := by
      -- Map each (r ∈ RW, c ∈ pCols r ∩ A) injectively to the other endpoint r' ∈ RU (each r' ∈ RU has acA r' <= 1 when prot r'!)
      let S_L := RW.sigma fun r => pCols L2 f r ∩ A
      have hcard_L : S_L.card = ∑ r ∈ RW, acA r := card_sigma ..
      have hcard_le : S_L.card ≤ RU.card := by
        refine card_le_card_of_injOn (fun p =>
          if h : p ∈ S_L then
            let r := p.1; let c := p.2
            let hcp : c ∈ pCols L2 f r := (mem_inter.mp (mem_sigma.mp h).2).1
            let e := Classical.choose (mem_pCols_iff.mp hcp)
            Classical.choose (pair_other (h2L2 e.1 e.2) (Classical.choose_spec (mem_pCols_iff.mp hcp)).1)
          else v ⟨0, by omega⟩) ?_ ?_
        · intro ⟨r, c⟩ hp
          have hp' : (⟨r, c⟩ : Σ _ : Pt, Fin 6) ∈ S_L := mem_coe.mp hp
          simp only [dif_pos hp']
          obtain ⟨hrW, hcpA⟩ := mem_sigma.mp hp'
          obtain ⟨hcp, hcA⟩ := mem_inter.mp hcpA
          let e := Classical.choose (mem_pCols_iff.mp hcp)
          have he_sp : r ∈ e.1 ∧ f e = some c := Classical.choose_spec (mem_pCols_iff.mp hcp)
          let y := Classical.choose (pair_other (h2L2 e.1 e.2) he_sp.1)
          have hy_sp : y ≠ r ∧ e.1 = {r, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) he_sp.1)
          have hrR : r ∈ R := (mem_filter.mp hrW).1
          have hy_notW : y ∉ W := fun hyW =>
            disjoint_left.mp hAB_disj hcA (hW_used y hyW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hy_sp.2 ▸ mem_insert_of_mem (mem_singleton_self y), he_sp.2⟩))
          have hy_notU : y ∉ U := fun hyU => by
            have he_yr : ({y, r} : Blk) ∈ L2 := (hy_sp.2.trans (pair_comm r y)) ▸ e.2
            have hsome_yr : (f ⟨_, he_yr⟩).isSome := by
              have : f ⟨_, he_yr⟩ = some c := by rw [← he_sp.2]; exact congrArg f (Subtype.ext ((pair_comm y r).trans hy_sp.2.symm))
              simp [this]
            have hpos : 1 ≤ aU r := card_pos.mpr ⟨y, mem_filter.mpr ⟨hyU, he_yr, hsome_yr⟩⟩
            have := hRW_aU0 r hrW; omega
          have hyR : y ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hy_notU hy_notW⟩
          have hy_notRW : y ∉ RW := fun hyRW =>
            hS_A_indep r hrR y hyR e hy_sp.2 c hcA he_sp.2
              (Or.inl (by rw [(mem_filter.mp hrW).2]; decide))
              (Or.inl (by rw [(mem_filter.mp hyRW).2]; decide))
          exact mem_coe.mpr ((mem_union.mp (hR_part ▸ hyR)).resolve_right hy_notRW)
        · intro ⟨r1, c1⟩ h1 ⟨r2, c2⟩ h2 heq
          have h1' : (⟨r1, c1⟩ : Σ _ : Pt, Fin 6) ∈ S_L := mem_coe.mp h1
          have h2' : (⟨r2, c2⟩ : Σ _ : Pt, Fin 6) ∈ S_L := mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          obtain ⟨hr1W, hcp1A⟩ := mem_sigma.mp h1'; obtain ⟨hcp1, hc1A⟩ := mem_inter.mp hcp1A
          obtain ⟨hr2W, hcp2A⟩ := mem_sigma.mp h2'; obtain ⟨hcp2, hc2A⟩ := mem_inter.mp hcp2A
          let e1 := Classical.choose (mem_pCols_iff.mp hcp1)
          have he1_sp : r1 ∈ e1.1 ∧ f e1 = some c1 := Classical.choose_spec (mem_pCols_iff.mp hcp1)
          let y1 := Classical.choose (pair_other (h2L2 e1.1 e1.2) he1_sp.1)
          have hy1_sp : y1 ≠ r1 ∧ e1.1 = {r1, y1} := Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) he1_sp.1)
          let e2 := Classical.choose (mem_pCols_iff.mp hcp2)
          have he2_sp : r2 ∈ e2.1 ∧ f e2 = some c2 := Classical.choose_spec (mem_pCols_iff.mp hcp2)
          let y2 := Classical.choose (pair_other (h2L2 e2.1 e2.2) he2_sp.1)
          have hy2_sp : y2 ≠ r2 ∧ e2.1 = {r2, y2} := Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) he2_sp.1)
          have hy12 : y1 = y2 := heq
          -- y1 ∈ RU and prot y1 => acA y1 <= 1 => c1 = c2 => e1 = e2 => r1 = r2!
          have hy1_RU : y1 ∈ RU := by
            have hr1R : r1 ∈ R := (mem_filter.mp hr1W).1
            have hy_notW : y1 ∉ W := fun hyW =>
              disjoint_left.mp hAB_disj hc1A (hW_used y1 hyW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e1, hy1_sp.2 ▸ mem_insert_of_mem (mem_singleton_self y1), he1_sp.2⟩))
            have hy_notU : y1 ∉ U := fun hyU => by
              have he_yr : ({y1, r1} : Blk) ∈ L2 := (hy1_sp.2.trans (pair_comm r1 y1)) ▸ e1.2
              have hsome_yr : (f ⟨_, he_yr⟩).isSome := by
                have : f ⟨_, he_yr⟩ = some c1 := by rw [← he1_sp.2]; exact congrArg f (Subtype.ext ((pair_comm y1 r1).trans hy1_sp.2.symm))
                simp [this]
              have := hRW_aU0 r1 hr1W; have : 1 ≤ aU r1 := card_pos.mpr ⟨y1, mem_filter.mpr ⟨hyU, he_yr, hsome_yr⟩⟩; omega
            have hyR : y1 ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hy_notU hy_notW⟩
            have hy_notRW : y1 ∉ RW := fun hyRW =>
              hS_A_indep r1 hr1R y1 hyR e1 hy1_sp.2 c1 hc1A he1_sp.2
                (Or.inl (by rw [(mem_filter.mp hr1W).2]; decide))
                (Or.inl (by rw [(mem_filter.mp hyRW).2]; decide))
            exact (mem_union.mp (hR_part ▸ hyR)).resolve_right hy_notRW
          have hprot_y1 : prot y1 := by
            by_contra hnp
            exact hS_A_indep r1 (mem_filter.mp hr1W).1 y1 (mem_filter.mp hy1_RU).1 e1 hy1_sp.2 c1 hc1A he1_sp.2
              (Or.inl (by rw [(mem_filter.mp hr1W).2]; decide)) (Or.inr hnp)
          have hacA_le1 : acA y1 ≤ 1 := by
            have hB := hR_dUu_B y1 (mem_filter.mp hy1_RU).1 (by have := (mem_filter.mp hy1_RU).2; omega)
            have htd := htdAB y1; have hac := hacAB y1
            dsimp only [prot] at hprot_y1; have := hbudget y1; have := htd_ge2 y1; omega
          have hc1_in : c1 ∈ pCols L2 f y1 ∩ A := mem_inter.mpr
            ⟨mem_pCols_iff.mpr ⟨e1, hy1_sp.2 ▸ mem_insert_of_mem (mem_singleton_self y1), he1_sp.2⟩, hc1A⟩
          have hc2_in : c2 ∈ pCols L2 f y1 ∩ A := mem_inter.mpr
            ⟨mem_pCols_iff.mpr ⟨e2, hy12 ▸ hy2_sp.2 ▸ mem_insert_of_mem (mem_singleton_self y2), he2_sp.2⟩, hc2A⟩
          have hc12 : c1 = c2 := by
            by_contra hne
            have h2c := card_le_card (show ({c1, c2} : Finset (Fin 6)) ⊆ pCols L2 f y1 ∩ A by
              intro c hc; rcases mem_insert.mp hc with rfl | hc; exact hc1_in; exact (mem_singleton.mp hc) ▸ hc2_in)
            rw [card_pair hne] at h2c; dsimp only [acA] at hacA_le1; omega
          have he12 : e1 = e2 := by
            by_contra hne
            exact disjoint_left.mp (hf.1 e1 e2 hne c1 he1_sp.2 (hc12 ▸ he2_sp.2))
              (hy1_sp.2 ▸ mem_insert_of_mem (mem_singleton_self y1))
              (hy12 ▸ hy2_sp.2 ▸ mem_insert_of_mem (mem_singleton_self y2))
          have hr12 : r1 = r2 := by
            have hmem : r1 ∈ ({r2, y2} : Blk) := hy2_sp.2 ▸ (he12 ▸ he1_sp.1)
            rcases mem_insert.mp hmem with h | h
            · exact h
            · exfalso; exact hy1_sp.1 (hy12.trans (mem_singleton.mp h).symm)
          exact Sigma.ext hr12 (heq_of_eq hc12)
      omega
    -- Hence ∑_{r ∈ RW} tdA r = 6 - ∑_{r ∈ RW} acA r >= 4!
    have hsum_RW_tdA : 4 ≤ ∑ r ∈ RW, tdA r := by
      have h6 : ∑ r ∈ RW, (tdA r + acA r) = 6 := by
        rw [sum_congr rfl fun r hr => hR_dWu_A r (mem_filter.mp hr).1 (by have := (mem_filter.mp hr).2; omega),
          sum_const, smul_eq_mul, hRW2]
      rw [sum_add_distrib] at h6; omega
    -- Yet every A-triple through RW is EITHER in KA (contributing <= 9 - 8 = 1 total) OR contained in R (at most 1 such triple, contributing <= 2)!
    let KR := K.filter fun T => T ⊆ R
    have hKR_le1 : KR.card ≤ 1 := by
      by_contra hge2; push Not at hge2
      obtain ⟨T1, hT1, T2, hT2, hne⟩ := one_lt_card.mp hge2
      have hsub : T1 ∪ T2 ⊆ R := union_subset (mem_filter.mp hT1).2 (mem_filter.mp hT2).2
      have hle4 := (card_le_card hsub).trans hR4.le
      have hu := card_union_add_card_inter T1 T2
      rw [hK3 T1 (mem_filter.mp hT1).1, hK3 T2 (mem_filter.mp hT2).1] at hu
      have hlin1 := hKlin T1 (mem_filter.mp hT1).1 T2 (mem_filter.mp hT2).1 hne; omega
    have hRW_tdA_le3 : ∑ r ∈ RW, tdA r ≤ 3 := by
      -- Each (r ∈ RW, c ∈ tCols r ∩ A) corresponds to a triple T ∈ KA ∪ KR containing r!
      have hle_sum : ∑ r ∈ RW, tdA r ≤ (∑ r ∈ RW, (KA.filter fun T => r ∈ T).card) +
          (∑ r ∈ RW, (KR.filter fun T => r ∈ T).card) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun r hr => ?_
        have h1 : tdA r ≤ ((KA ∪ KR).filter fun T => r ∈ T).card := by
          dsimp only [tdA]
          refine card_le_card_of_injOn (fun c =>
            if h : c ∈ tCols K c3 r ∩ A then (Classical.choose (mem_tCols_iff.mp (mem_inter.mp h).1)).1 else ∅) ?_ ?_
          · intro c hc
            have hc' : c ∈ tCols K c3 r ∩ A := mem_coe.mp hc; simp only [dif_pos hc']
            let T := Classical.choose (mem_tCols_iff.mp (mem_inter.mp hc').1)
            have hT_sp : r ∈ T.1 ∧ c3 T = c := Classical.choose_spec (mem_tCols_iff.mp (mem_inter.mp hc').1)
            have hT_noW : ∀ x ∈ T.1, x ∉ W := fun x hx hxW =>
              disjoint_left.mp hAB_disj (mem_inter.mp hc').2
                (hW_used x hxW ▸ mem_usedCols_iff.mpr (Or.inl ⟨T, hx, hT_sp.2⟩))
            refine mem_coe.mpr (mem_filter.mpr ⟨?_, hT_sp.1⟩)
            by_cases hU : (T.1 ∩ U).Nonempty
            · exact mem_union_left KR (mem_filter.mpr ⟨T.2, hU⟩)
            · refine mem_union_right KA (mem_filter.mpr ⟨T.2, fun x hx => ?_⟩)
              have hxU : x ∉ U := fun h => hU ⟨x, mem_inter.mpr ⟨hx, h⟩⟩
              exact mem_sdiff.mpr ⟨mem_univ _, by simp [hxU, hT_noW x hx]⟩
          · intro c1 h1 c2 h2 heq
            have h1' : c1 ∈ tCols K c3 r ∩ A := mem_coe.mp h1; have h2' : c2 ∈ tCols K c3 r ∩ A := mem_coe.mp h2
            simp only [dif_pos h1', dif_pos h2'] at heq
            let T1 := Classical.choose (mem_tCols_iff.mp (mem_inter.mp h1').1)
            have h1s : r ∈ T1.1 ∧ c3 T1 = c1 := Classical.choose_spec (mem_tCols_iff.mp (mem_inter.mp h1').1)
            let T2 := Classical.choose (mem_tCols_iff.mp (mem_inter.mp h2').1)
            have h2s : r ∈ T2.1 ∧ c3 T2 = c2 := Classical.choose_spec (mem_tCols_iff.mp (mem_inter.mp h2').1)
            have hT12 : T1 = T2 := Subtype.ext heq
            rw [← h1s.2, ← h2s.2, hT12]
        have h2 : ((KA ∪ KR).filter fun T => r ∈ T).card ≤ (KA.filter fun T => r ∈ T).card + (KR.filter fun T => r ∈ T).card := by
          rw [filter_union]; exact card_union_le _ _
        omega
      have hKA_RW : ∑ r ∈ RW, (KA.filter fun T => r ∈ T).card ≤ 1 := by
        have hU_sum : ∑ u ∈ U, (KA.filter fun T => u ∈ T).card = 8 := by
          calc ∑ u ∈ U, (KA.filter fun T => u ∈ T).card = ∑ u ∈ U, td K u := sum_congr rfl fun u hu => by
                unfold td; congr 1; ext T; simp only [KA, mem_filter]
                exact ⟨fun ⟨⟨hTK, _⟩, huT⟩ => ⟨hTK, huT⟩, fun ⟨hTK, huT⟩ => ⟨⟨hTK, u, mem_inter.mpr ⟨huT, hu⟩⟩, huT⟩⟩
            _ = 8 := by rw [sum_congr rfl fun u hu => (hU_props u hu).1, sum_const, smul_eq_mul, hU_card, hm4]
        have hS_sum : ∑ x ∈ S, (KA.filter fun T => x ∈ T).card = 3 * KA.card := by
          calc ∑ x ∈ S, (KA.filter fun T => x ∈ T).card
              = ∑ x ∈ S, ∑ T ∈ KA, if x ∈ T then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ T ∈ KA, ∑ x ∈ S, if x ∈ T then 1 else 0 := sum_comm
            _ = ∑ T ∈ KA, T.card := sum_congr rfl fun T hT => by
                rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hKA_sub T hT)]
            _ = 3 * KA.card := by rw [sum_congr rfl fun T hT => hK3 T (mem_filter.mp hT).1, sum_const, smul_eq_mul, mul_comm]
        rw [sum_union hURW_disj, hU_sum] at hS_sum; omega
      have hKR_RW : ∑ r ∈ RW, (KR.filter fun T => r ∈ T).card ≤ 2 := by
        calc ∑ r ∈ RW, (KR.filter fun T => r ∈ T).card ≤ ∑ _ ∈ RW, KR.card :=
              sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
          _ = RW.card * KR.card := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 * 1 := by rw [hRW2]; exact Nat.mul_le_mul_left 2 hKR_le1
      omega
    omega
  · -- Case m = 3 (C_6): EVERY r ∈ R has dUu r + dWu r + aU r + aW r <= 3!
    have hperR : ∀ r ∈ R, dUu r + dWu r + aU r + aW r ≤ 3 := fun r hr => by
      by_cases hU : 1 ≤ dUu r + aU r
      · by_cases hW : 1 ≤ dWu r + aW r
        · have hB : tdB r + acB r = 3 := by
            by_cases h1 : 1 ≤ dUu r
            · exact hR_dUu_B r hr h1
            · exact (hR_aU_props r hr (by omega)).2
          have hA : tdA r + acA r = 3 := by
            by_cases h1 : 1 ≤ dWu r
            · exact hR_dWu_A r hr h1
            · exact (hR_aW_props r hr (by omega)).2
          have htd := htdAB r; have hac := hacAB r; have hpd := hR_pd_ge r hr
          have hbud := hbudget r; have hge2 := htd_ge2 r
          have hnp : ¬ prot r := fun hpr => by dsimp only [prot] at hpr; omega
          have haU0 : aU r = 0 := by by_contra hne; exact hnp (hR_aU_props r hr (by omega)).1
          have haW0 : aW r = 0 := by by_contra hne; exact hnp (hR_aW_props r hr (by omega)).1
          omega
        · have := (hR_aU_le r hr).2; omega
      · have := (hR_aW_le r hr).2; omega
    -- Compute ∑_R aU = 3 - 2*chU >= 1 and ∑_R aW = 3 - 2*chW >= 1!
    have hsum_aU_ge1 : 1 ≤ ∑ r ∈ R, aU r := by
      -- Each u ∈ U has ac u = 1 (in A), so its unique absorbed edge goes to U or R (not W!)
      -- Since |U| = 3 is ODD, at least 1 u ∈ U has its absorbed edge going to R!
      let EU := univ.filter fun e : ↑L2 => (f e).isSome ∧ e.1 ⊆ U
      have htot : ∑ u ∈ U, ac L2 f u = 2 * EU.card + ∑ r ∈ R, aU r := by
        have hL : ∑ u ∈ U, ac L2 f u = ∑ u ∈ U, ((EU.filter fun e => u ∈ e.1).card +
            (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card) := by
          refine sum_congr rfl fun u hu => ?_
          let S1 := (EU.filter fun e => u ∈ e.1)
          let S2 := (univ.filter fun e : ↑L2 => u ∈ e.1 ∧ (f e).isSome ∧ ¬ e.1 ⊆ U)
          have hpart : (univ.filter fun e : ↑L2 => u ∈ e.1 ∧ (f e).isSome) = S1 ∪ S2 := by
            ext e; simp only [S1, S2, EU, mem_union, mem_filter, mem_univ, true_and]; tauto
          have hd : Disjoint S1 S2 := by rw [disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2.2 (mem_filter.mp (mem_filter.mp h1).1).2.2
          have hS2_eq : S2.card = (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card := by
            refine card_bij (fun e he =>
              if h : u ∈ e.1 then Classical.choose (pair_other (h2L2 e.1 e.2) h) else u) ?_ ?_ ?_
            · intro e he
              obtain ⟨_, hue, hsome, hnotU⟩ := mem_filter.mp he; simp only [dif_pos hue]
              let y := Classical.choose (pair_other (h2L2 e.1 e.2) hue)
              have hys : y ≠ u ∧ e.1 = {u, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) hue)
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
              have hcA : c ∈ A := hU_used u hu ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hue, hc⟩)
              have hy_notW : y ∉ W := fun hyW =>
                disjoint_left.mp hAB_disj hcA (hW_used y hyW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hys.2 ▸ mem_insert_of_mem (mem_singleton_self y), hc⟩))
              have hy_notU : y ∉ U := fun hyU => hnotU (fun x hx => by
                rw [hys.2] at hx; rcases mem_insert.mp hx with rfl | hx; exact hu; exact (mem_singleton.mp hx) ▸ hyU)
              have he_uy : ({u, y} : Blk) ∈ L2 := hys.2 ▸ e.2
              have hsome_uy : (f ⟨_, he_uy⟩).isSome := by
                have : f ⟨_, he_uy⟩ = some c := by rw [← hc]; exact congrArg f (Subtype.ext hys.2.symm)
                simp [this]
              exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hy_notU hy_notW⟩, he_uy, hsome_uy⟩
            · intro e1 h1 e2 h2 heq
              have hu1 := (mem_filter.mp h1).2.1; have hu2 := (mem_filter.mp h2).2.1
              simp only [dif_pos hu1, dif_pos hu2] at heq
              have h1eq := (Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) hu1)).2
              have h2eq := (Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) hu2)).2
              exact Subtype.ext (by rw [h1eq, h2eq, heq])
            · intro r hr
              obtain ⟨hrR, he, hsome⟩ := mem_filter.mp hr
              have hur : u ≠ r := fun h => (mem_sdiff.mp hrR).2 (h ▸ mem_union_left W hu)
              have hnotU : ¬ ({u, r} : Blk) ⊆ U := fun h => (mem_sdiff.mp hrR).2 (mem_union_left W (h (mem_insert_of_mem (mem_singleton_self r))))
              refine ⟨⟨{u, r}, he⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self u {r}, hsome, hnotU⟩, ?_⟩
              simp only [dif_pos (mem_insert_self u {r})]
              let z := Classical.choose (pair_other (h2L2 _ he) (mem_insert_self u {r}))
              have hzs : z ≠ u ∧ ({u, r} : Blk) = {u, z} := Classical.choose_spec (pair_other (h2L2 _ he) (mem_insert_self u {r}))
              rcases mem_insert.mp (hzs.2.symm ▸ mem_insert_of_mem (mem_singleton_self z)) with h | h
              · exact absurd h hzs.1
              · exact mem_singleton.mp h
          unfold ac; rw [hpart, card_union_of_disjoint hd, hS2_eq]
        have hEU : ∑ u ∈ U, (EU.filter fun e => u ∈ e.1).card = 2 * EU.card := by
          calc ∑ u ∈ U, (EU.filter fun e => u ∈ e.1).card
              = ∑ u ∈ U, ∑ e ∈ EU, if u ∈ e.1 then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ e ∈ EU, ∑ u ∈ U, if u ∈ e.1 then 1 else 0 := sum_comm
            _ = ∑ e ∈ EU, e.1.card := sum_congr rfl fun e he => by
                rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp he).2.2]
            _ = 2 * EU.card := by rw [sum_congr rfl fun e _ => h2L2 e.1 e.2, sum_const, smul_eq_mul, mul_comm]
        have haU_swap : ∑ u ∈ U, (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card = ∑ r ∈ R, aU r := by
          calc _ = ∑ u ∈ U, ∑ r ∈ R, if ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 :=
                sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ r ∈ R, ∑ u ∈ U, if ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 := sum_comm
            _ = ∑ r ∈ R, aU r := sum_congr rfl fun _ _ => (card_filter ..).symm
        rw [hL, sum_add_distrib, hEU, haU_swap]
      have h3 : ∑ u ∈ U, ac L2 f u = 3 := by
        rw [sum_congr rfl fun u hu => (hU_props u hu).2.1, sum_const, smul_eq_mul, hU_card, hm3]
      omega
    have hsum_aW_ge1 : 1 ≤ ∑ r ∈ R, aW r := by
      let EW := univ.filter fun e : ↑L2 => (f e).isSome ∧ e.1 ⊆ W
      have htot : ∑ w ∈ W, ac L2 f w = 2 * EW.card + ∑ r ∈ R, aW r := by
        have hL : ∑ w ∈ W, ac L2 f w = ∑ w ∈ W, ((EW.filter fun e => w ∈ e.1).card +
            (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card) := by
          refine sum_congr rfl fun w hw => ?_
          let S1 := (EW.filter fun e => w ∈ e.1)
          let S2 := (univ.filter fun e : ↑L2 => w ∈ e.1 ∧ (f e).isSome ∧ ¬ e.1 ⊆ W)
          have hpart : (univ.filter fun e : ↑L2 => w ∈ e.1 ∧ (f e).isSome) = S1 ∪ S2 := by
            ext e; simp only [S1, S2, EW, mem_union, mem_filter, mem_univ, true_and]; tauto
          have hd : Disjoint S1 S2 := by rw [disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2.2 (mem_filter.mp (mem_filter.mp h1).1).2.2
          have hS2_eq : S2.card = (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card := by
            refine card_bij (fun e he =>
              if h : w ∈ e.1 then Classical.choose (pair_other (h2L2 e.1 e.2) h) else w) ?_ ?_ ?_
            · intro e he
              obtain ⟨_, hwe, hsome, hnotW⟩ := mem_filter.mp he; simp only [dif_pos hwe]
              let y := Classical.choose (pair_other (h2L2 e.1 e.2) hwe)
              have hys : y ≠ w ∧ e.1 = {w, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) hwe)
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
              have hcB : c ∈ B := hW_used w hw ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hwe, hc⟩)
              have hy_notU : y ∉ U := fun hyU =>
                disjoint_left.mp hAB_disj (hU_used y hyU ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hys.2 ▸ mem_insert_of_mem (mem_singleton_self y), hc⟩)) hcB
              have hy_notW : y ∉ W := fun hyW => hnotW (fun x hx => by
                rw [hys.2] at hx; rcases mem_insert.mp hx with rfl | hx; exact hw; exact (mem_singleton.mp hx) ▸ hyW)
              have he_wy : ({w, y} : Blk) ∈ L2 := hys.2 ▸ e.2
              have hsome_wy : (f ⟨_, he_wy⟩).isSome := by
                have : f ⟨_, he_wy⟩ = some c := by rw [← hc]; exact congrArg f (Subtype.ext hys.2.symm)
                simp [this]
              exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hy_notU hy_notW⟩, he_wy, hsome_wy⟩
            · intro e1 h1 e2 h2 heq
              have hw1 := (mem_filter.mp h1).2.1; have hw2 := (mem_filter.mp h2).2.1
              simp only [dif_pos hw1, dif_pos hw2] at heq
              have h1eq := (Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) hw1)).2
              have h2eq := (Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) hw2)).2
              exact Subtype.ext (by rw [h1eq, h2eq, heq])
            · intro r hr
              obtain ⟨hrR, he, hsome⟩ := mem_filter.mp hr
              have hwr : w ≠ r := fun h => (mem_sdiff.mp hrR).2 (h ▸ mem_union_right U hw)
              have hnotW : ¬ ({w, r} : Blk) ⊆ W := fun h => (mem_sdiff.mp hrR).2 (mem_union_right U (h (mem_insert_of_mem (mem_singleton_self r))))
              refine ⟨⟨{w, r}, he⟩, mem_filter.mpr ⟨mem_univ _, mem_insert_self w {r}, hsome, hnotW⟩, ?_⟩
              simp only [dif_pos (mem_insert_self w {r})]
              let z := Classical.choose (pair_other (h2L2 _ he) (mem_insert_self w {r}))
              have hzs : z ≠ w ∧ ({w, r} : Blk) = {w, z} := Classical.choose_spec (pair_other (h2L2 _ he) (mem_insert_self w {r}))
              rcases mem_insert.mp (hzs.2.symm ▸ mem_insert_of_mem (mem_singleton_self z)) with h | h
              · exact absurd h hzs.1
              · exact mem_singleton.mp h
          unfold ac; rw [hpart, card_union_of_disjoint hd, hS2_eq]
        have hEW : ∑ w ∈ W, (EW.filter fun e => w ∈ e.1).card = 2 * EW.card := by
          calc ∑ w ∈ W, (EW.filter fun e => w ∈ e.1).card
              = ∑ w ∈ W, ∑ e ∈ EW, if w ∈ e.1 then 1 else 0 := sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ e ∈ EW, ∑ w ∈ W, if w ∈ e.1 then 1 else 0 := sum_comm
            _ = ∑ e ∈ EW, e.1.card := sum_congr rfl fun e he => by
                rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_filter.mp he).2.2]
            _ = 2 * EW.card := by rw [sum_congr rfl fun e _ => h2L2 e.1 e.2, sum_const, smul_eq_mul, mul_comm]
        have haW_swap : ∑ w ∈ W, (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card = ∑ r ∈ R, aW r := by
          calc _ = ∑ w ∈ W, ∑ r ∈ R, if ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 :=
                sum_congr rfl fun _ _ => card_filter ..
            _ = ∑ r ∈ R, ∑ w ∈ W, if ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 := sum_comm
            _ = ∑ r ∈ R, aW r := sum_congr rfl fun _ _ => (card_filter ..).symm
        rw [hL, sum_add_distrib, hEW, haW_swap]
      have h3 : ∑ w ∈ W, ac L2 f w = 3 := by
        rw [sum_congr rfl fun w hw => (hW_props w hw).2.1, sum_const, smul_eq_mul, hW_card, hm3]
      omega
    have hsum18 : ∑ r ∈ R, (dUu r + dWu r + aU r + aW r) ≤ 18 := by
      calc _ ≤ ∑ _ ∈ R, 3 := sum_le_sum hperR
        _ = 18 := by rw [sum_const, smul_eq_mul, hR_card, hm3]
    simp only [sum_add_distrib] at hsum18
    rw [hsum_dUu, hsum_dWu, hm3] at hsum18; omega
  · -- Case m = 2 (C_4): |U| = 2, |W| = 2, |R| = 8!
    have hR8 : R.card = 8 := by omega
    have hRC4 : ∀ r ∈ R, RC4Cond (tdA r) (acA r) (tdB r) (acB r) (pd L2 r)
        (dUu r) (dWu r) (aU r) (aW r) (prot r) := fun r hr => by
      have h1 := hA_le3 r; have h2 := hB_le3 r; have h3 := htdAB r; have h4 := hacAB r
      have h5 := htd_ge2 r; have h6 := htd_le5 r; have h7 := hbudget r; have h8 := hcap r
      have h9 := hR_pd_ge r hr; have h10 := hR_aU_le r hr; have h11 := hR_aW_le r hr
      refine ⟨Int.ofNat_nonneg _, Int.ofNat_nonneg _, by omega,
        Int.ofNat_nonneg _, Int.ofNat_nonneg _, by omega,
        by omega, by omega, Int.ofNat_nonneg _, by omega, by omega,
        Int.ofNat_nonneg _, by omega, Int.ofNat_nonneg _, by omega, by omega,
        Int.ofNat_nonneg _, by omega, by omega, Int.ofNat_nonneg _, by omega, by omega,
        by dsimp only [prot]; have := ac_le_pd f r; omega,
        fun h => by have := hR_dUu_B r hr (by omega); omega,
        fun h => by have := hR_dWu_A r hr (by omega); omega,
        fun h => by obtain ⟨hp, hB⟩ := hR_aU_props r hr (by omega); exact ⟨hp, by omega⟩,
        fun h => by obtain ⟨hp, hA⟩ := hR_aW_props r hr (by omega); exact ⟨hp, by omega⟩⟩
    -- Prove balA <= 0 and balB <= 0 from hS_A_indep and hS_B_indep!
    have hbalA : ∑ r ∈ R, (if 1 ≤ (dWu r : ℤ) ∨ ¬ prot r then (1 : ℤ) else -1) * ((acA r : ℤ) - (aU r : ℤ)) ≤ 0 := by
      -- For every r ∈ R, acA r - aU r = # of A-absorbed edges inside R incident to r!
      let ERA := univ.filter fun e : ↑L2 => e.1 ⊆ R ∧ ∃ c ∈ A, f e = some c
      have hdeg_A : ∀ r ∈ R, ((acA r : ℤ) - (aU r : ℤ)) = ((ERA.filter fun e => r ∈ e.1).card : ℤ) := fun r hr => by
        -- Partition {e : ↑L2 | r ∈ e.1 ∧ ∃ c ∈ A, f e = some c} into edges to U (card aU r) and edges in R (card ERA.filter)!
        let EA_r := univ.filter fun e : ↑L2 => r ∈ e.1 ∧ ∃ c ∈ A, f e = some c
        have hEAr_card : EA_r.card = acA r := by
          dsimp only [acA]
          refine card_bij (fun (e : ↑L2) (he : e ∈ EA_r) =>
            (f e).get (by obtain ⟨_, _, c, _, hfe⟩ := mem_filter.mp he; simp [hfe])) ?_ ?_ ?_
          · intro e he
            obtain ⟨_, hre, c, hcA, hfe⟩ := mem_filter.mp he
            have hval : (f e).get (by simp [hfe]) = c := by simp [hfe]
            rw [hval]; exact mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hre, hfe⟩, hcA⟩
          · intro e1 h1 e2 h2 heq
            obtain ⟨_, hr1, c1, _, hf1⟩ := mem_filter.mp h1
            obtain ⟨_, hr2, c2, _, hf2⟩ := mem_filter.mp h2
            have hc12 : c1 = c2 := by simp [hf1, hf2] at heq; exact heq
            by_contra hne
            exact disjoint_left.mp (hf.1 e1 e2 hne c1 hf1 (hc12 ▸ hf2)) hr1 hr2
          · intro c hc
            obtain ⟨hcp, hcA⟩ := mem_inter.mp hc
            obtain ⟨e, hre, hfe⟩ := mem_pCols_iff.mp hcp
            exact ⟨e, mem_filter.mpr ⟨mem_univ _, hre, c, hcA, hfe⟩, by simp [hfe]⟩
        let S1 := EA_r.filter fun e => e.1 ⊆ R
        let S2 := EA_r.filter fun e => ¬ e.1 ⊆ R
        have hpart : EA_r = S1 ∪ S2 := by ext e; simp only [S1, S2, mem_union, mem_filter]; tauto
        have hd : Disjoint S1 S2 := by rw [disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hS1_eq : S1 = ERA.filter fun e => r ∈ e.1 := by ext e; simp only [S1, EA_r, ERA, mem_filter, mem_univ, true_and]; tauto
        have hS2_eq : S2.card = aU r := by
          refine card_bij (fun e he =>
            if h : r ∈ e.1 then Classical.choose (pair_other (h2L2 e.1 e.2) h) else r) ?_ ?_ ?_
          · intro e he
            obtain ⟨heA, hnotR⟩ := mem_filter.mp he
            obtain ⟨_, hre, c, hcA, hfe⟩ := mem_filter.mp heA
            simp only [dif_pos hre]
            let y := Classical.choose (pair_other (h2L2 e.1 e.2) hre)
            have hys : y ≠ r ∧ e.1 = {r, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) hre)
            have hy_notW : y ∉ W := fun hyW =>
              disjoint_left.mp hAB_disj hcA (hW_used y hyW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hys.2 ▸ mem_insert_of_mem (mem_singleton_self y), hfe⟩))
            have hy_notR : y ∉ R := fun hyR => hnotR (fun x hx => by
              rw [hys.2] at hx; rcases mem_insert.mp hx with rfl | hx; exact hr; exact (mem_singleton.mp hx) ▸ hyR)
            have hyU : y ∈ U := by
              by_contra hy_notU; exact hy_notR (mem_sdiff.mpr ⟨mem_univ _, by simp [hy_notU, hy_notW]⟩)
            have he_yr : ({y, r} : Blk) ∈ L2 := (hys.2.trans (pair_comm r y)) ▸ e.2
            have hsome_yr : (f ⟨_, he_yr⟩).isSome := by
              have : f ⟨_, he_yr⟩ = some c := by rw [← hfe]; exact congrArg f (Subtype.ext ((pair_comm y r).trans hys.2.symm))
              simp [this]
            exact mem_filter.mpr ⟨hyU, he_yr, hsome_yr⟩
          · intro e1 h1 e2 h2 heq
            have hr1 := (mem_filter.mp (mem_filter.mp h1).1).2.1
            have hr2 := (mem_filter.mp (mem_filter.mp h2).1).2.1
            simp only [dif_pos hr1, dif_pos hr2] at heq
            have h1eq := (Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) hr1)).2
            have h2eq := (Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) hr2)).2
            exact Subtype.ext (by rw [h1eq, h2eq, heq])
          · intro u hu
            obtain ⟨huU, he, hsome⟩ := mem_filter.mp hu
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
            have hcA : c ∈ A := hU_used u huU ▸ mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_self u {r}, hc⟩)
            have hnotR : ¬ ({u, r} : Blk) ⊆ R := fun h => (mem_sdiff.mp (h (mem_insert_self u {r}))).2 (mem_union_left W huU)
            refine ⟨⟨{u, r}, he⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self r), c, hcA, hc⟩, hnotR⟩, ?_⟩
            simp only [dif_pos (mem_insert_of_mem (mem_singleton_self r))]
            let z := Classical.choose (pair_other (h2L2 _ he) (mem_insert_of_mem (mem_singleton_self r)))
            have hzs : z ≠ r ∧ ({u, r} : Blk) = {r, z} := Classical.choose_spec (pair_other (h2L2 _ he) (mem_insert_of_mem (mem_singleton_self r)))
            rcases mem_insert.mp (hzs.2.symm ▸ mem_insert_of_mem (mem_singleton_self z)) with h | h
            · exact h
            · exact absurd (mem_singleton.mp h) hzs.1
        have hcard := congrArg card hpart; rw [hEAr_card, card_union_of_disjoint hd, hS1_eq, hS2_eq] at hcard; omega
      rw [sum_congr rfl fun r hr => by rw [hdeg_A r hr]]
      let wA (r : Pt) : ℤ := if 1 ≤ (dWu r : ℤ) ∨ ¬ prot r then 1 else -1
      have hswap : ∑ r ∈ R, wA r * ((ERA.filter fun e => r ∈ e.1).card : ℤ) =
          ∑ e ∈ ERA, ∑ r ∈ R, if r ∈ e.1 then wA r else 0 := by
        calc _ = ∑ r ∈ R, ∑ e ∈ ERA, if r ∈ e.1 then wA r else 0 := sum_congr rfl fun r _ => by
                rw [card_filter]; push_cast; rw [mul_sum]; refine sum_congr rfl fun e _ => by split_ifs <;> ring
          _ = ∑ e ∈ ERA, ∑ r ∈ R, if r ∈ e.1 then wA r else 0 := sum_comm
      rw [hswap]
      refine sum_nonpos fun e he => ?_
      obtain ⟨_, heR, c, hcA, hfe⟩ := mem_filter.mp he
      obtain ⟨r1, r2, hr12, heq⟩ := card_eq_two.mp (h2L2 e.1 e.2)
      have hr1 : r1 ∈ R := heR (heq ▸ mem_insert_self r1 {r2})
      have hr2 : r2 ∈ R := heR (heq ▸ mem_insert_of_mem (mem_singleton_self r2))
      have hpair_sum : ∑ r ∈ R, (if r ∈ e.1 then wA r else 0) = wA r1 + wA r2 := by
        rw [← sum_filter]
        have hf_eq : R.filter (fun r => r ∈ e.1) = {r1, r2} := by
          ext r; simp only [mem_filter, heq, mem_insert, mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl; exact hr1; exact hr2, h⟩⟩
        rw [hf_eq, sum_pair hr12]
      rw [hpair_sum]; dsimp only [wA]
      by_cases h1 : 1 ≤ (dWu r1 : ℤ) ∨ ¬ prot r1
      · by_cases h2 : 1 ≤ (dWu r2 : ℤ) ∨ ¬ prot r2
        · exfalso
          exact hS_A_indep r1 hr1 r2 hr2 e heq c hcA hfe
            (by rcases h1 with h | h; exact Or.inl (by omega); exact Or.inr h)
            (by rcases h2 with h | h; exact Or.inl (by omega); exact Or.inr h)
        · simp only [h1, h2, ite_true, ite_false]; norm_num
      · by_cases h2 : 1 ≤ (dWu r2 : ℤ) ∨ ¬ prot r2 <;> (simp only [h1, h2, ite_true, ite_false]; norm_num)
    have hbalB : ∑ r ∈ R, (if 1 ≤ (dUu r : ℤ) ∨ ¬ prot r then (1 : ℤ) else -1) * ((acB r : ℤ) - (aW r : ℤ)) ≤ 0 := by
      let ERB := univ.filter fun e : ↑L2 => e.1 ⊆ R ∧ ∃ c ∈ B, f e = some c
      have hdeg_B : ∀ r ∈ R, ((acB r : ℤ) - (aW r : ℤ)) = ((ERB.filter fun e => r ∈ e.1).card : ℤ) := fun r hr => by
        let EB_r := univ.filter fun e : ↑L2 => r ∈ e.1 ∧ ∃ c ∈ B, f e = some c
        have hEBr_card : EB_r.card = acB r := by
          dsimp only [acB]
          refine card_bij (fun (e : ↑L2) (he : e ∈ EB_r) =>
            (f e).get (by obtain ⟨_, _, c, _, hfe⟩ := mem_filter.mp he; simp [hfe])) ?_ ?_ ?_
          · intro e he
            obtain ⟨_, hre, c, hcB, hfe⟩ := mem_filter.mp he
            have hval : (f e).get (by simp [hfe]) = c := by simp [hfe]
            rw [hval]; exact mem_inter.mpr ⟨mem_pCols_iff.mpr ⟨e, hre, hfe⟩, hcB⟩
          · intro e1 h1 e2 h2 heq
            obtain ⟨_, hr1, c1, _, hf1⟩ := mem_filter.mp h1
            obtain ⟨_, hr2, c2, _, hf2⟩ := mem_filter.mp h2
            have hc12 : c1 = c2 := by simp [hf1, hf2] at heq; exact heq
            by_contra hne
            exact disjoint_left.mp (hf.1 e1 e2 hne c1 hf1 (hc12 ▸ hf2)) hr1 hr2
          · intro c hc
            obtain ⟨hcp, hcB⟩ := mem_inter.mp hc
            obtain ⟨e, hre, hfe⟩ := mem_pCols_iff.mp hcp
            exact ⟨e, mem_filter.mpr ⟨mem_univ _, hre, c, hcB, hfe⟩, by simp [hfe]⟩
        let S1 := EB_r.filter fun e => e.1 ⊆ R
        let S2 := EB_r.filter fun e => ¬ e.1 ⊆ R
        have hpart : EB_r = S1 ∪ S2 := by ext e; simp only [S1, S2, mem_union, mem_filter]; tauto
        have hd : Disjoint S1 S2 := by rw [disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hS1_eq : S1 = ERB.filter fun e => r ∈ e.1 := by ext e; simp only [S1, EB_r, ERB, mem_filter, mem_univ, true_and]; tauto
        have hS2_eq : S2.card = aW r := by
          refine card_bij (fun e he =>
            if h : r ∈ e.1 then Classical.choose (pair_other (h2L2 e.1 e.2) h) else r) ?_ ?_ ?_
          · intro e he
            obtain ⟨heB, hnotR⟩ := mem_filter.mp he
            obtain ⟨_, hre, c, hcB, hfe⟩ := mem_filter.mp heB
            simp only [dif_pos hre]
            let y := Classical.choose (pair_other (h2L2 e.1 e.2) hre)
            have hys : y ≠ r ∧ e.1 = {r, y} := Classical.choose_spec (pair_other (h2L2 e.1 e.2) hre)
            have hy_notU : y ∉ U := fun hyU =>
              disjoint_left.mp hAB_disj (hU_used y hyU ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hys.2 ▸ mem_insert_of_mem (mem_singleton_self y), hfe⟩)) hcB
            have hy_notR : y ∉ R := fun hyR => hnotR (fun x hx => by
              rw [hys.2] at hx; rcases mem_insert.mp hx with rfl | hx; exact hr; exact (mem_singleton.mp hx) ▸ hyR)
            have hyW : y ∈ W := by
              by_contra hy_notW; exact hy_notR (mem_sdiff.mpr ⟨mem_univ _, by simp [hy_notU, hy_notW]⟩)
            have he_yr : ({y, r} : Blk) ∈ L2 := (hys.2.trans (pair_comm r y)) ▸ e.2
            have hsome_yr : (f ⟨_, he_yr⟩).isSome := by
              have : f ⟨_, he_yr⟩ = some c := by rw [← hfe]; exact congrArg f (Subtype.ext ((pair_comm y r).trans hys.2.symm))
              simp [this]
            exact mem_filter.mpr ⟨hyW, he_yr, hsome_yr⟩
          · intro e1 h1 e2 h2 heq
            have hr1 := (mem_filter.mp (mem_filter.mp h1).1).2.1
            have hr2 := (mem_filter.mp (mem_filter.mp h2).1).2.1
            simp only [dif_pos hr1, dif_pos hr2] at heq
            have h1eq := (Classical.choose_spec (pair_other (h2L2 e1.1 e1.2) hr1)).2
            have h2eq := (Classical.choose_spec (pair_other (h2L2 e2.1 e2.2) hr2)).2
            exact Subtype.ext (by rw [h1eq, h2eq, heq])
          · intro w hw
            obtain ⟨hwW, he, hsome⟩ := mem_filter.mp hw
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
            have hcB : c ∈ B := hW_used w hwW ▸ mem_usedCols_iff.mpr (Or.inr ⟨⟨_, he⟩, mem_insert_self w {r}, hc⟩)
            have hnotR : ¬ ({w, r} : Blk) ⊆ R := fun h => (mem_sdiff.mp (h (mem_insert_self w {r}))).2 (mem_union_right U hwW)
            refine ⟨⟨{w, r}, he⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_singleton_self r), c, hcB, hc⟩, hnotR⟩, ?_⟩
            simp only [dif_pos (mem_insert_of_mem (mem_singleton_self r))]
            let z := Classical.choose (pair_other (h2L2 _ he) (mem_insert_of_mem (mem_singleton_self r)))
            have hzs : z ≠ r ∧ ({w, r} : Blk) = {r, z} := Classical.choose_spec (pair_other (h2L2 _ he) (mem_insert_of_mem (mem_singleton_self r)))
            rcases mem_insert.mp (hzs.2.symm ▸ mem_insert_of_mem (mem_singleton_self z)) with h | h
            · exact h
            · exact absurd (mem_singleton.mp h) hzs.1
        have hcard := congrArg card hpart; rw [hEBr_card, card_union_of_disjoint hd, hS1_eq, hS2_eq] at hcard; omega
      rw [sum_congr rfl fun r hr => by rw [hdeg_B r hr]]
      let wB (r : Pt) : ℤ := if 1 ≤ (dUu r : ℤ) ∨ ¬ prot r then 1 else -1
      have hswap : ∑ r ∈ R, wB r * ((ERB.filter fun e => r ∈ e.1).card : ℤ) =
          ∑ e ∈ ERB, ∑ r ∈ R, if r ∈ e.1 then wB r else 0 := by
        calc _ = ∑ r ∈ R, ∑ e ∈ ERB, if r ∈ e.1 then wB r else 0 := sum_congr rfl fun r _ => by
                rw [card_filter]; push_cast; rw [mul_sum]; refine sum_congr rfl fun e _ => by split_ifs <;> ring
          _ = ∑ e ∈ ERB, ∑ r ∈ R, if r ∈ e.1 then wB r else 0 := sum_comm
      rw [hswap]
      refine sum_nonpos fun e he => ?_
      obtain ⟨_, heR, c, hcB, hfe⟩ := mem_filter.mp he
      obtain ⟨r1, r2, hr12, heq⟩ := card_eq_two.mp (h2L2 e.1 e.2)
      have hr1 : r1 ∈ R := heR (heq ▸ mem_insert_self r1 {r2})
      have hr2 : r2 ∈ R := heR (heq ▸ mem_insert_of_mem (mem_singleton_self r2))
      have hpair_sum : ∑ r ∈ R, (if r ∈ e.1 then wB r else 0) = wB r1 + wB r2 := by
        rw [← sum_filter]
        have hf_eq : R.filter (fun r => r ∈ e.1) = {r1, r2} := by
          ext r; simp only [mem_filter, heq, mem_insert, mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl; exact hr1; exact hr2, h⟩⟩
        rw [hf_eq, sum_pair hr12]
      rw [hpair_sum]; dsimp only [wB]
      by_cases h1 : 1 ≤ (dUu r1 : ℤ) ∨ ¬ prot r1
      · by_cases h2 : 1 ≤ (dUu r2 : ℤ) ∨ ¬ prot r2
        · exfalso
          exact hS_B_indep r1 hr1 r2 hr2 e heq c hcB hfe
            (by rcases h1 with h | h; exact Or.inl (by omega); exact Or.inr h)
            (by rcases h2 with h | h; exact Or.inl (by omega); exact Or.inr h)
        · simp only [h1, h2, ite_true, ite_false]; norm_num
      · by_cases h2 : 1 ≤ (dUu r2 : ℤ) ∨ ¬ prot r2 <;> (simp only [h1, h2, ite_true, ite_false]; norm_num)
    -- Check ∑_R aU + ∑_R aW: if >= 2 (i.e. chU + chW <= 1), fC4_a closes immediately!
    have hsum_dUu_z : ∑ r ∈ R, (dUu r : ℤ) = 8 := by
      have : ∑ r ∈ R, (dUu r : ℤ) = ((∑ r ∈ R, dUu r : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hsum_dUu, hm2]; norm_num
    have hsum_dWu_z : ∑ r ∈ R, (dWu r : ℤ) = 8 := by
      have : ∑ r ∈ R, (dWu r : ℤ) = ((∑ r ∈ R, dWu r : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hsum_dWu, hm2]; norm_num
    by_cases ha_ge2 : 2 ≤ (∑ r ∈ R, (aU r : ℤ)) + (∑ r ∈ R, (aW r : ℤ))
    · have sR := sum_nonneg fun r hr => fC4_a (hRC4 r hr)
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hR8, Nat.cast_ofNat] at sR
      linarith [sR, hsum_dUu_z, hsum_dWu_z, ha_ge2, hbalA, hbalB]
    -- Otherwise ∑_R aU + ∑_R aW < 2 => BOTH U and W have absorbed chords (chU = 1, chW = 1, aU = 0, aW = 0)!
    -- Prove Two-Vertex Lemma for U = {u1, u2} with absorbed chord {u1, u2}: #{r ∈ R | dUu r <= 1} >= 6!
    -- Same for W: #{r ∈ R | dWu r <= 1} >= 6! Then fC4_b closes in 1 line!
    have haU_0 : ∑ r ∈ R, aU r = 0 := by
      -- Since |U| = 2 and each u ∈ U has ac u = 1, ∑_R aU is 0 (if {u1, u2} absorbed) or 2 (if not)!
      obtain ⟨u1, u2, hu12, hU_eq⟩ := card_eq_two.mp (by rw [hU_card, hm2])
      by_cases hch : ∃ he : ({u1, u2} : Blk) ∈ L2, (f ⟨_, he⟩).isSome
      · obtain ⟨he, hsome⟩ := hch
        refine sum_eq_zero fun r hr => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => ?_)
        obtain ⟨huU, he_ur, hsome_ur⟩ := mem_filter.mp hu
        have hu_ch : u ∈ ({u1, u2} : Blk) := hU_eq ▸ huU
        have hne_e : (⟨{u1, u2}, he⟩ : ↑L2) ≠ ⟨{u, r}, he_ur⟩ := fun h => by
          have hval : ({u1, u2} : Blk) = {u, r} := congrArg Subtype.val h
          have hr_in : r ∈ ({u1, u2} : Blk) := hval.symm ▸ mem_insert_of_mem (mem_singleton_self r)
          exact (mem_sdiff.mp hr).2 (mem_union_left W (hU_eq.symm ▸ hr_in))
        have hsub : ({⟨{u1, u2}, he⟩, ⟨{u, r}, he_ur⟩} : Finset ↑L2) ⊆ univ.filter fun e : ↑L2 => u ∈ e.1 ∧ (f e).isSome := by
          intro e he'; rcases mem_insert.mp he' with rfl | he'
          · exact mem_filter.mpr ⟨mem_univ _, hu_ch, hsome⟩
          · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨mem_univ _, mem_insert_self u {r}, hsome_ur⟩
        have h2 := card_le_card hsub; rw [card_pair hne_e] at h2
        have h1 := (hU_props u huU).2.1; unfold ac at h1; omega
      · exfalso
        have h2_ge : 2 ≤ ∑ r ∈ R, aU r := by
          have hper : ∀ u ∈ U, ∃ r ∈ R, ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome := fun u hu => by
            have hpos : 0 < ac L2 f u := by have := (hU_props u hu).2.1; omega
            obtain ⟨e, he⟩ := card_pos.mp hpos
            obtain ⟨_, hue, hsome⟩ := mem_filter.mp he
            obtain ⟨y, hyu, heq⟩ := pair_other (h2L2 e.1 e.2) hue
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
            have hcA : c ∈ A := hU_used u hu ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hue, hc⟩)
            have hy_notW : y ∉ W := fun hyW =>
              disjoint_left.mp hAB_disj hcA (hW_used y hyW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, heq ▸ mem_insert_of_mem (mem_singleton_self y), hc⟩))
            have hy_notU : y ∉ U := fun hyU => by
              have hpair : ({u, y} : Blk) = {u1, u2} := eq_of_subset_of_card_le
                (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hU_eq ▸ hu; exact hU_eq ▸ (mem_singleton.mp hx ▸ hyU))
                (by rw [card_pair hyu.symm, card_pair hu12])
              have he12 : ({u1, u2} : Blk) ∈ L2 := hpair ▸ heq ▸ e.2
              have hsome12 : (f ⟨_, he12⟩).isSome := by
                have : f ⟨_, he12⟩ = some c := by rw [← hc]; exact congrArg f (Subtype.ext (hpair.symm.trans heq.symm))
                simp [this]
              exact hch ⟨he12, hsome12⟩
            have he_uy : ({u, y} : Blk) ∈ L2 := heq ▸ e.2
            have hsome_uy : (f ⟨_, he_uy⟩).isSome := by
              have : f ⟨_, he_uy⟩ = some c := by rw [← hc]; exact congrArg f (Subtype.ext heq.symm)
              simp [this]
            exact ⟨y, mem_sdiff.mpr ⟨mem_univ _, by simp [hy_notU, hy_notW]⟩, he_uy, hsome_uy⟩
          have hswap : ∑ r ∈ R, aU r = ∑ u ∈ U, (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card := by
            calc ∑ r ∈ R, aU r = ∑ r ∈ R, ∑ u ∈ U, if ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 :=
                  sum_congr rfl fun _ _ => card_filter ..
              _ = ∑ u ∈ U, ∑ r ∈ R, if ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 := sum_comm
              _ = _ := sum_congr rfl fun _ _ => (card_filter ..).symm
          rw [hswap]
          calc 2 = ∑ _ ∈ U, 1 := by rw [sum_const, smul_eq_mul, hU_card, hm2]
            _ ≤ ∑ u ∈ U, (R.filter fun r => ∃ he : ({u, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card :=
                sum_le_sum fun u hu => by obtain ⟨r, hr, h⟩ := hper u hu; exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, h⟩⟩
        have hcast : ∑ r ∈ R, (aU r : ℤ) = ((∑ r ∈ R, aU r : ℕ) : ℤ) := by push_cast; rfl
        have hnn : 0 ≤ ∑ r ∈ R, (aW r : ℤ) := sum_nonneg fun _ _ => Int.ofNat_nonneg _
        omega
    have haW_0 : ∑ r ∈ R, aW r = 0 := by
      obtain ⟨w1, w2, hw12, hW_eq⟩ := card_eq_two.mp (by rw [hW_card, hm2])
      by_cases hch : ∃ he : ({w1, w2} : Blk) ∈ L2, (f ⟨_, he⟩).isSome
      · obtain ⟨he, hsome⟩ := hch
        refine sum_eq_zero fun r hr => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        obtain ⟨hwW, he_wr, hsome_wr⟩ := mem_filter.mp hw
        have hw_ch : w ∈ ({w1, w2} : Blk) := hW_eq ▸ hwW
        have hne_e : (⟨{w1, w2}, he⟩ : ↑L2) ≠ ⟨{w, r}, he_wr⟩ := fun h => by
          have hval : ({w1, w2} : Blk) = {w, r} := congrArg Subtype.val h
          have hr_in : r ∈ ({w1, w2} : Blk) := hval.symm ▸ mem_insert_of_mem (mem_singleton_self r)
          exact (mem_sdiff.mp hr).2 (mem_union_right U (hW_eq.symm ▸ hr_in))
        have hsub : ({⟨{w1, w2}, he⟩, ⟨{w, r}, he_wr⟩} : Finset ↑L2) ⊆ univ.filter fun e : ↑L2 => w ∈ e.1 ∧ (f e).isSome := by
          intro e he'; rcases mem_insert.mp he' with rfl | he'
          · exact mem_filter.mpr ⟨mem_univ _, hw_ch, hsome⟩
          · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨mem_univ _, mem_insert_self w {r}, hsome_wr⟩
        have h2 := card_le_card hsub; rw [card_pair hne_e] at h2
        have h1 := (hW_props w hwW).2.1; unfold ac at h1; omega
      · exfalso
        have h2_ge : 2 ≤ ∑ r ∈ R, aW r := by
          have hper : ∀ w ∈ W, ∃ r ∈ R, ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome := fun w hw => by
            have hpos : 0 < ac L2 f w := by have := (hW_props w hw).2.1; omega
            obtain ⟨e, he⟩ := card_pos.mp hpos
            obtain ⟨_, hwe, hsome⟩ := mem_filter.mp he
            obtain ⟨y, hyw, heq⟩ := pair_other (h2L2 e.1 e.2) hwe
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
            have hcB : c ∈ B := hW_used w hw ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hwe, hc⟩)
            have hy_notU : y ∉ U := fun hyU =>
              disjoint_left.mp hAB_disj (hU_used y hyU ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, heq ▸ mem_insert_of_mem (mem_singleton_self y), hc⟩)) hcB
            have hy_notW : y ∉ W := fun hyW => by
              have hpair : ({w, y} : Blk) = {w1, w2} := eq_of_subset_of_card_le
                (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hW_eq ▸ hw; exact hW_eq ▸ (mem_singleton.mp hx ▸ hyW))
                (by rw [card_pair hyw.symm, card_pair hw12])
              have he12 : ({w1, w2} : Blk) ∈ L2 := hpair ▸ heq ▸ e.2
              have hsome12 : (f ⟨_, he12⟩).isSome := by
                have : f ⟨_, he12⟩ = some c := by rw [← hc]; exact congrArg f (Subtype.ext (hpair.symm.trans heq.symm))
                simp [this]
              exact hch ⟨he12, hsome12⟩
            have he_wy : ({w, y} : Blk) ∈ L2 := heq ▸ e.2
            have hsome_wy : (f ⟨_, he_wy⟩).isSome := by
              have : f ⟨_, he_wy⟩ = some c := by rw [← hc]; exact congrArg f (Subtype.ext heq.symm)
              simp [this]
            exact ⟨y, mem_sdiff.mpr ⟨mem_univ _, by simp [hy_notU, hy_notW]⟩, he_wy, hsome_wy⟩
          have hswap : ∑ r ∈ R, aW r = ∑ w ∈ W, (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card := by
            calc ∑ r ∈ R, aW r = ∑ r ∈ R, ∑ w ∈ W, if ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 :=
                  sum_congr rfl fun _ _ => card_filter ..
              _ = ∑ w ∈ W, ∑ r ∈ R, if ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome then 1 else 0 := sum_comm
              _ = _ := sum_congr rfl fun _ _ => (card_filter ..).symm
          rw [hswap]
          calc 2 = ∑ _ ∈ W, 1 := by rw [sum_const, smul_eq_mul, hW_card, hm2]
            _ ≤ ∑ w ∈ W, (R.filter fun r => ∃ he : ({w, r} : Blk) ∈ L2, (f ⟨_, he⟩).isSome).card :=
                sum_le_sum fun w hw => by obtain ⟨r, hr, h⟩ := hper w hw; exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, h⟩⟩
        have hcast : ∑ r ∈ R, (aW r : ℤ) = ((∑ r ∈ R, aW r : ℕ) : ℤ) := by push_cast; rfl
        have hnn : 0 ≤ ∑ r ∈ R, (aU r : ℤ) := sum_nonneg fun _ _ => Int.ofNat_nonneg _
        omega
    -- Two-Vertex Lemma for U (with absorbed chord {u1, u2} of col c0 ∈ A):
    -- u1 has 2 triples T1, T2 of colors c1, c2 ∈ A \ {c0}; u2 has 2 triples T3, T4 of colors c1, c2!
    -- T1 ∩ T3 = ∅ (same col c1!), T2 ∩ T4 = ∅ (same col c2!), |T1 ∩ T4| <= 1, |T2 ∩ T3| <= 1!
    -- So |(T1 ∪ T2) ∪ (T3 ∪ T4) ∩ R| >= 4 + 4 - 2 = 6, and every r in that union has dUu r <= 1!
    have hinU_ge6 : (6 : ℤ) ≤ ∑ r ∈ R, if (dUu r : ℤ) ≤ 1 then (1 : ℤ) else 0 := by
      obtain ⟨u1, u2, hu12, hU_eq⟩ := card_eq_two.mp (by rw [hU_card, hm2])
      have hu1U : u1 ∈ U := hU_eq ▸ mem_insert_self u1 {u2}
      have hu2U : u2 ∈ U := hU_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
      -- Both u1, u2 share the unique absorbed edge {u1, u2} of some color c0 ∈ A!
      have hch_ex : ∃ c0 ∈ A, ∃ he : ({u1, u2} : Blk) ∈ L2, f ⟨_, he⟩ = some c0 := by
        have hpos : 0 < ac L2 f u1 := by have := (hU_props u1 hu1U).2.1; omega
        obtain ⟨e, he⟩ := card_pos.mp hpos
        obtain ⟨_, hu1e, hsome⟩ := mem_filter.mp he
        obtain ⟨y, hyu1, heq⟩ := pair_other (h2L2 e.1 e.2) hu1e
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hsome
        have hc0A : c0 ∈ A := hU_used u1 hu1U ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hu1e, hc0⟩)
        have hy_notW : y ∉ W := fun hyW =>
          disjoint_left.mp hAB_disj hc0A (hW_used y hyW ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, heq ▸ mem_insert_of_mem (mem_singleton_self y), hc0⟩))
        have hy_notR : y ∉ R := fun hyR => by
          have haU0_y : aU y = 0 := (sum_eq_zero_iff.mp haU_0) y hyR
          have he_u1y : ({u1, y} : Blk) ∈ L2 := heq ▸ e.2
          have hsome_u1y : (f ⟨_, he_u1y⟩).isSome := by
            have : f ⟨_, he_u1y⟩ = some c0 := by rw [← hc0]; exact congrArg f (Subtype.ext heq.symm)
            simp [this]
          have : 1 ≤ aU y := card_pos.mpr ⟨u1, mem_filter.mpr ⟨hu1U, he_u1y, hsome_u1y⟩⟩
          omega
        have hyU : y ∈ U := by
          by_contra hnot; exact hy_notR (mem_sdiff.mpr ⟨mem_univ _, by simp [hnot, hy_notW]⟩)
        have hy_eq : y = u2 := by
          rw [hU_eq, mem_insert, mem_singleton] at hyU; exact hyU.resolve_left hyu1
        have he12 : ({u1, u2} : Blk) ∈ L2 := hy_eq ▸ heq ▸ e.2
        refine ⟨c0, hc0A, he12, ?_⟩
        rw [← hc0]; exact congrArg f (Subtype.ext ((by rw [← hy_eq] : ({u1, u2} : Blk) = {u1, y}).trans heq.symm))
      obtain ⟨c0, hc0A, he12, hf12⟩ := hch_ex
      have hA_rem : (A.erase c0).card = 2 := by rw [card_erase_of_mem hc0A, hA3]
      obtain ⟨c1, c2, hc12, hA_eq⟩ := card_eq_two.mp hA_rem
      have hc1A : c1 ∈ A := mem_of_mem_erase (hA_eq ▸ mem_insert_self c1 {c2})
      have hc2A : c2 ∈ A := mem_of_mem_erase (hA_eq ▸ mem_insert_of_mem (mem_singleton_self c2))
      have hc10 : c1 ≠ c0 := (mem_erase.mp (hA_eq ▸ mem_insert_self c1 {c2})).1
      have hc20 : c2 ≠ c0 := (mem_erase.mp (hA_eq ▸ mem_insert_of_mem (mem_singleton_self c2))).1
      -- Each of u1, u2 has triples of colors c1 and c2 (contained in {u_i} ∪ R)!
      have hgetT : ∀ u ∈ U, ∀ c ∈ A, c ≠ c0 → ∃ T : ↑K, u ∈ T.1 ∧ c3 T = c ∧ T.1.erase u ⊆ R := by
        intro u hu c hcA hcc0
        have hcu : c ∈ usedCols K L2 c3 f u := hU_used u hu ▸ hcA
        have hnotp : c ∉ pCols L2 f u := fun hcp => by
          have hp1 : (pCols L2 f u).card = 1 := by rw [card_pCols hf u, (hU_props u hu).2.1]
          have hu_in : u ∈ ({u1, u2} : Blk) := by rw [← hU_eq]; exact hu
          have hc0p : c0 ∈ pCols L2 f u := mem_pCols_iff.mpr ⟨⟨_, he12⟩, hu_in, hf12⟩
          have h2c := card_le_card (show ({c, c0} : Finset (Fin 6)) ⊆ pCols L2 f u by
            intro d hd; rcases mem_insert.mp hd with rfl | hd; exact hcp; exact (mem_singleton.mp hd) ▸ hc0p)
          rw [card_pair hcc0] at h2c; omega
        obtain ⟨T, huT, hTc⟩ := mem_tCols_iff.mp ((mem_union.mp hcu).resolve_right hnotp)
        refine ⟨T, huT, hTc, fun x hx => ?_⟩
        obtain ⟨hxu, hxT⟩ := mem_erase.mp hx
        have hx_notW : x ∉ W := fun hxW =>
          disjoint_left.mp hAB_disj hcA (hW_used x hxW ▸ mem_usedCols_iff.mpr (Or.inl ⟨T, hxT, hTc⟩))
        have hx_notU : x ∉ U := fun hxU => by
          have hpair : ({u, x} : Blk) = {u1, u2} := eq_of_subset_of_card_le
            (fun q hq => by rcases mem_insert.mp hq with rfl | hq; exact hU_eq ▸ hu; exact hU_eq ▸ (mem_singleton.mp hq ▸ hxU))
            (by rw [card_pair hxu.symm, card_pair hu12])
          have hne_blk : ({u1, u2} : Blk) ≠ T.1 := fun h => by
            have := congrArg card h; rw [card_pair hu12, hK3 T.1 T.2] at this; omega
          have h2c := card_le_card (show ({u1, u2} : Blk) ⊆ ({u1, u2} : Blk) ∩ T.1 by
            rw [← hpair]; intro q hq; rcases mem_insert.mp hq with hq' | hq
            · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u {x}, huT⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), hxT⟩)
          rw [card_pair hu12] at h2c
          have := hlin _ (hML ((hL2_mem _).mp he12).1) T.1 ((hK_mem T.1).mp T.2).1 hne_blk; omega
        exact mem_sdiff.mpr ⟨mem_univ _, by simp [hx_notU, hx_notW]⟩
      obtain ⟨T1, hu1T1, hcT1, hT1R⟩ := hgetT u1 hu1U c1 hc1A hc10
      obtain ⟨T2, hu1T2, hcT2, hT2R⟩ := hgetT u1 hu1U c2 hc2A hc20
      obtain ⟨T3, hu2T3, hcT3, hT3R⟩ := hgetT u2 hu2U c1 hc1A hc10
      obtain ⟨T4, hu2T4, hcT4, hT4R⟩ := hgetT u2 hu2U c2 hc2A hc20
      let Q1 := T1.1.erase u1 ∪ T2.1.erase u1
      let Q2 := T3.1.erase u2 ∪ T4.1.erase u2
      have hQ1_4 : Q1.card = 4 := by
        have hd : Disjoint (T1.1.erase u1) (T2.1.erase u1) := by
          rw [disjoint_left]; intro x hx1 hx2
          have hneT : T1.1 ≠ T2.1 := fun h => hc12 (hcT1.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT2))
          have h2c := card_le_card (show ({u1, x} : Blk) ⊆ T1.1 ∩ T2.1 by
            intro q hq; rcases mem_insert.mp hq with rfl | hq
            · exact mem_inter.mpr ⟨hu1T1, hu1T2⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩)
          rw [card_pair (mem_erase.mp hx1).1.symm] at h2c
          have := hKlin T1.1 T1.2 T2.1 T2.2 hneT; omega
        rw [card_union_of_disjoint hd, card_erase_of_mem hu1T1, card_erase_of_mem hu1T2, hK3 T1.1 T1.2, hK3 T2.1 T2.2]
      have hQ2_4 : Q2.card = 4 := by
        have hd : Disjoint (T3.1.erase u2) (T4.1.erase u2) := by
          rw [disjoint_left]; intro x hx3 hx4
          have hneT : T3.1 ≠ T4.1 := fun h => hc12 (hcT3.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT4))
          have h2c := card_le_card (show ({u2, x} : Blk) ⊆ T3.1 ∩ T4.1 by
            intro q hq; rcases mem_insert.mp hq with rfl | hq
            · exact mem_inter.mpr ⟨hu2T3, hu2T4⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_erase.mp hx3).2, (mem_erase.mp hx4).2⟩)
          rw [card_pair (mem_erase.mp hx3).1.symm] at h2c
          have := hKlin T3.1 T3.2 T4.1 T4.2 hneT; omega
        rw [card_union_of_disjoint hd, card_erase_of_mem hu2T3, card_erase_of_mem hu2T4, hK3 T3.1 T3.2, hK3 T4.1 T4.2]
      have hint_le2 : (Q1 ∩ Q2).card ≤ 2 := by
        have hne13 : T1 ≠ T3 := fun h => by
          have hu2_in : u2 ∈ T1.1.erase u1 := mem_erase.mpr ⟨hu12.symm, h ▸ hu2T3⟩
          exact (mem_sdiff.mp (hT1R hu2_in)).2 (mem_union_left W hu2U)
        have hne24 : T2 ≠ T4 := fun h => by
          have hu2_in : u2 ∈ T2.1.erase u1 := mem_erase.mpr ⟨hu12.symm, h ▸ hu2T4⟩
          exact (mem_sdiff.mp (hT2R hu2_in)).2 (mem_union_left W hu2U)
        have hne14 : T1.1 ≠ T4.1 := fun h => hc12 (hcT1.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT4))
        have hne23 : T2.1 ≠ T3.1 := fun h => hc12.symm (hcT2.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT3))
        have h13_disj : Disjoint (T1.1.erase u1) (T3.1.erase u2) := by
          rw [disjoint_left]; intro x hx1 hx3
          exact hc3 T1 T3 hne13 ⟨x, mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx3).2⟩⟩ (hcT1.trans hcT3.symm)
        have h24_disj : Disjoint (T2.1.erase u1) (T4.1.erase u2) := by
          rw [disjoint_left]; intro x hx2 hx4
          exact hc3 T2 T4 hne24 ⟨x, mem_inter.mpr ⟨(mem_erase.mp hx2).2, (mem_erase.mp hx4).2⟩⟩ (hcT2.trans hcT4.symm)
        have hsub : Q1 ∩ Q2 ⊆ (T1.1 ∩ T4.1) ∪ (T2.1 ∩ T3.1) := fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
          rcases mem_union.mp hx1 with h1 | h2 <;> rcases mem_union.mp hx2 with h3 | h4
          · exact absurd h3 (disjoint_left.mp h13_disj h1)
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h4).2⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp h2).2, (mem_erase.mp h3).2⟩)
          · exact absurd h4 (disjoint_left.mp h24_disj h2)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        have h14 := hKlin T1.1 T1.2 T4.1 T4.2 hne14
        have h23 := hKlin T2.1 T2.2 T3.1 T3.2 hne23; omega
      have hun_ge6 : 6 ≤ (Q1 ∪ Q2).card := by
        have := card_union_add_card_inter Q1 Q2; rw [hQ1_4, hQ2_4] at this; omega
      have hQ_sub : Q1 ∪ Q2 ⊆ R.filter fun r => (dUu r : ℤ) ≤ 1 := fun r hr => by
        have hrR : r ∈ R := (union_subset (union_subset hT1R hT2R) (union_subset hT3R hT4R)) hr
        refine mem_filter.mpr ⟨hrR, ?_⟩
        -- Show r misses u1 (if r ∈ Q1) or misses u2 (if r ∈ Q2), so dUu r <= 1!
        have hmiss : ∃ u ∈ U, ¬ ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := by
          rcases mem_union.mp hr with h1 | h2
          · refine ⟨u1, hu1U, fun ⟨he, _⟩ => ?_⟩
            rcases mem_union.mp h1 with h1a | h1b
            · have hne : ({u1, r} : Blk) ≠ T1.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T1.1 T1.2] at this; omega
              have h2c := card_le_card (show ({u1, r} : Blk) ⊆ ({u1, r} : Blk) ∩ T1.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u1 {r}, hu1T1⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h1a).2⟩)
              rw [card_pair (mem_erase.mp h1a).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T1.1 ((hK_mem T1.1).mp T1.2).1 hne; omega
            · have hne : ({u1, r} : Blk) ≠ T2.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T2.1 T2.2] at this; omega
              have h2c := card_le_card (show ({u1, r} : Blk) ⊆ ({u1, r} : Blk) ∩ T2.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u1 {r}, hu1T2⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h1b).2⟩)
              rw [card_pair (mem_erase.mp h1b).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T2.1 ((hK_mem T2.1).mp T2.2).1 hne; omega
          · refine ⟨u2, hu2U, fun ⟨he, _⟩ => ?_⟩
            rcases mem_union.mp h2 with h2a | h2b
            · have hne : ({u2, r} : Blk) ≠ T3.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T3.1 T3.2] at this; omega
              have h2c := card_le_card (show ({u2, r} : Blk) ⊆ ({u2, r} : Blk) ∩ T3.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u2 {r}, hu2T3⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h2a).2⟩)
              rw [card_pair (mem_erase.mp h2a).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T3.1 ((hK_mem T3.1).mp T3.2).1 hne; omega
            · have hne : ({u2, r} : Blk) ≠ T4.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T4.1 T4.2] at this; omega
              have h2c := card_le_card (show ({u2, r} : Blk) ⊆ ({u2, r} : Blk) ∩ T4.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self u2 {r}, hu2T4⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h2b).2⟩)
              rw [card_pair (mem_erase.mp h2b).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T4.1 ((hK_mem T4.1).mp T4.2).1 hne; omega
        obtain ⟨u, huU, hnot⟩ := hmiss
        have hlt : dUu r < U.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => by
          have hmem : u ∈ U.filter (fun u => ∃ he : ({u, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by rw [h]; exact huU
          exact hnot (mem_filter.mp hmem).2⟩)
        rw [hU_card, hm2] at hlt; omega
      have hle := card_le_card hQ_sub
      have hsum_eq : ∑ r ∈ R, (if (dUu r : ℤ) ≤ 1 then (1 : ℤ) else 0) = ((R.filter fun r => (dUu r : ℤ) ≤ 1).card : ℤ) := by
        rw [card_filter]; push_cast; rfl
      rw [hsum_eq]; omega
    have hinW_ge6 : (6 : ℤ) ≤ ∑ r ∈ R, if (dWu r : ℤ) ≤ 1 then (1 : ℤ) else 0 := by
      obtain ⟨w1, w2, hw12, hW_eq⟩ := card_eq_two.mp (by rw [hW_card, hm2])
      have hw1W : w1 ∈ W := hW_eq ▸ mem_insert_self w1 {w2}
      have hw2W : w2 ∈ W := hW_eq ▸ mem_insert_of_mem (mem_singleton_self w2)
      have hch_ex : ∃ c0 ∈ B, ∃ he : ({w1, w2} : Blk) ∈ L2, f ⟨_, he⟩ = some c0 := by
        have hpos : 0 < ac L2 f w1 := by have := (hW_props w1 hw1W).2.1; omega
        obtain ⟨e, he⟩ := card_pos.mp hpos
        obtain ⟨_, hw1e, hsome⟩ := mem_filter.mp he
        obtain ⟨y, hyw1, heq⟩ := pair_other (h2L2 e.1 e.2) hw1e
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hsome
        have hc0B : c0 ∈ B := hW_used w1 hw1W ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, hw1e, hc0⟩)
        have hy_notU : y ∉ U := fun hyU =>
          disjoint_left.mp hAB_disj (hU_used y hyU ▸ mem_usedCols_iff.mpr (Or.inr ⟨e, heq ▸ mem_insert_of_mem (mem_singleton_self y), hc0⟩)) hc0B
        have hy_notR : y ∉ R := fun hyR => by
          have haW0_y : aW y = 0 := (sum_eq_zero_iff.mp haW_0) y hyR
          have he_w1y : ({w1, y} : Blk) ∈ L2 := heq ▸ e.2
          have hsome_w1y : (f ⟨_, he_w1y⟩).isSome := by
            have : f ⟨_, he_w1y⟩ = some c0 := by rw [← hc0]; exact congrArg f (Subtype.ext heq.symm)
            simp [this]
          have : 1 ≤ aW y := card_pos.mpr ⟨w1, mem_filter.mpr ⟨hw1W, he_w1y, hsome_w1y⟩⟩
          omega
        have hyW : y ∈ W := by
          by_contra hnot; exact hy_notR (mem_sdiff.mpr ⟨mem_univ _, by simp [hy_notU, hnot]⟩)
        have hy_eq : y = w2 := by
          rw [hW_eq, mem_insert, mem_singleton] at hyW; exact hyW.resolve_left hyw1
        have he12 : ({w1, w2} : Blk) ∈ L2 := hy_eq ▸ heq ▸ e.2
        refine ⟨c0, hc0B, he12, ?_⟩
        rw [← hc0]; exact congrArg f (Subtype.ext ((by rw [← hy_eq] : ({w1, w2} : Blk) = {w1, y}).trans heq.symm))
      obtain ⟨c0, hc0B, he12, hf12⟩ := hch_ex
      have hB_rem : (B.erase c0).card = 2 := by rw [card_erase_of_mem hc0B, hB3]
      obtain ⟨c1, c2, hc12, hB_eq⟩ := card_eq_two.mp hB_rem
      have hc1B : c1 ∈ B := mem_of_mem_erase (hB_eq ▸ mem_insert_self c1 {c2})
      have hc2B : c2 ∈ B := mem_of_mem_erase (hB_eq ▸ mem_insert_of_mem (mem_singleton_self c2))
      have hc10 : c1 ≠ c0 := (mem_erase.mp (hB_eq ▸ mem_insert_self c1 {c2})).1
      have hc20 : c2 ≠ c0 := (mem_erase.mp (hB_eq ▸ mem_insert_of_mem (mem_singleton_self c2))).1
      have hgetT : ∀ w ∈ W, ∀ c ∈ B, c ≠ c0 → ∃ T : ↑K, w ∈ T.1 ∧ c3 T = c ∧ T.1.erase w ⊆ R := by
        intro w hw c hcB hcc0
        have hcw : c ∈ usedCols K L2 c3 f w := hW_used w hw ▸ hcB
        have hnotp : c ∉ pCols L2 f w := fun hcp => by
          have hp1 : (pCols L2 f w).card = 1 := by rw [card_pCols hf w, (hW_props w hw).2.1]
          have hw_in : w ∈ ({w1, w2} : Blk) := by rw [← hW_eq]; exact hw
          have hc0p : c0 ∈ pCols L2 f w := mem_pCols_iff.mpr ⟨⟨_, he12⟩, hw_in, hf12⟩
          have h2c := card_le_card (show ({c, c0} : Finset (Fin 6)) ⊆ pCols L2 f w by
            intro d hd; rcases mem_insert.mp hd with rfl | hd; exact hcp; exact (mem_singleton.mp hd) ▸ hc0p)
          rw [card_pair hcc0] at h2c; omega
        obtain ⟨T, hwT, hTc⟩ := mem_tCols_iff.mp ((mem_union.mp hcw).resolve_right hnotp)
        refine ⟨T, hwT, hTc, fun x hx => ?_⟩
        obtain ⟨hxw, hxT⟩ := mem_erase.mp hx
        have hx_notU : x ∉ U := fun hxU =>
          disjoint_left.mp hAB_disj (hU_used x hxU ▸ mem_usedCols_iff.mpr (Or.inl ⟨T, hxT, hTc⟩)) hcB
        have hx_notW : x ∉ W := fun hxW => by
          have hpair : ({w, x} : Blk) = {w1, w2} := eq_of_subset_of_card_le
            (fun q hq => by rcases mem_insert.mp hq with rfl | hq; exact hW_eq ▸ hw; exact hW_eq ▸ (mem_singleton.mp hq ▸ hxW))
            (by rw [card_pair hxw.symm, card_pair hw12])
          have hne_blk : ({w1, w2} : Blk) ≠ T.1 := fun h => by
            have := congrArg card h; rw [card_pair hw12, hK3 T.1 T.2] at this; omega
          have h2c := card_le_card (show ({w1, w2} : Blk) ⊆ ({w1, w2} : Blk) ∩ T.1 by
            rw [← hpair]; intro q hq; rcases mem_insert.mp hq with hq' | hq
            · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self w {x}, hwT⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self x), hxT⟩)
          rw [card_pair hw12] at h2c
          have := hlin _ (hML ((hL2_mem _).mp he12).1) T.1 ((hK_mem T.1).mp T.2).1 hne_blk; omega
        exact mem_sdiff.mpr ⟨mem_univ _, by simp [hx_notU, hx_notW]⟩
      obtain ⟨T1, hw1T1, hcT1, hT1R⟩ := hgetT w1 hw1W c1 hc1B hc10
      obtain ⟨T2, hw1T2, hcT2, hT2R⟩ := hgetT w1 hw1W c2 hc2B hc20
      obtain ⟨T3, hw2T3, hcT3, hT3R⟩ := hgetT w2 hw2W c1 hc1B hc10
      obtain ⟨T4, hw2T4, hcT4, hT4R⟩ := hgetT w2 hw2W c2 hc2B hc20
      let Q1 := T1.1.erase w1 ∪ T2.1.erase w1
      let Q2 := T3.1.erase w2 ∪ T4.1.erase w2
      have hQ1_4 : Q1.card = 4 := by
        have hd : Disjoint (T1.1.erase w1) (T2.1.erase w1) := by
          rw [disjoint_left]; intro x hx1 hx2
          have hneT : T1.1 ≠ T2.1 := fun h => hc12 (hcT1.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT2))
          have h2c := card_le_card (show ({w1, x} : Blk) ⊆ T1.1 ∩ T2.1 by
            intro q hq; rcases mem_insert.mp hq with rfl | hq
            · exact mem_inter.mpr ⟨hw1T1, hw1T2⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩)
          rw [card_pair (mem_erase.mp hx1).1.symm] at h2c
          have := hKlin T1.1 T1.2 T2.1 T2.2 hneT; omega
        rw [card_union_of_disjoint hd, card_erase_of_mem hw1T1, card_erase_of_mem hw1T2, hK3 T1.1 T1.2, hK3 T2.1 T2.2]
      have hQ2_4 : Q2.card = 4 := by
        have hd : Disjoint (T3.1.erase w2) (T4.1.erase w2) := by
          rw [disjoint_left]; intro x hx3 hx4
          have hneT : T3.1 ≠ T4.1 := fun h => hc12 (hcT3.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT4))
          have h2c := card_le_card (show ({w2, x} : Blk) ⊆ T3.1 ∩ T4.1 by
            intro q hq; rcases mem_insert.mp hq with rfl | hq
            · exact mem_inter.mpr ⟨hw2T3, hw2T4⟩
            · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨(mem_erase.mp hx3).2, (mem_erase.mp hx4).2⟩)
          rw [card_pair (mem_erase.mp hx3).1.symm] at h2c
          have := hKlin T3.1 T3.2 T4.1 T4.2 hneT; omega
        rw [card_union_of_disjoint hd, card_erase_of_mem hw2T3, card_erase_of_mem hw2T4, hK3 T3.1 T3.2, hK3 T4.1 T4.2]
      have hint_le2 : (Q1 ∩ Q2).card ≤ 2 := by
        have hne13 : T1 ≠ T3 := fun h => by
          have hw2_in : w2 ∈ T1.1.erase w1 := mem_erase.mpr ⟨hw12.symm, h ▸ hw2T3⟩
          exact (mem_sdiff.mp (hT1R hw2_in)).2 (mem_union_right U hw2W)
        have hne24 : T2 ≠ T4 := fun h => by
          have hw2_in : w2 ∈ T2.1.erase w1 := mem_erase.mpr ⟨hw12.symm, h ▸ hw2T4⟩
          exact (mem_sdiff.mp (hT2R hw2_in)).2 (mem_union_right U hw2W)
        have hne14 : T1.1 ≠ T4.1 := fun h => hc12 (hcT1.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT4))
        have hne23 : T2.1 ≠ T3.1 := fun h => hc12.symm (hcT2.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hcT3))
        have h13_disj : Disjoint (T1.1.erase w1) (T3.1.erase w2) := by
          rw [disjoint_left]; intro x hx1 hx3
          exact hc3 T1 T3 hne13 ⟨x, mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx3).2⟩⟩ (hcT1.trans hcT3.symm)
        have h24_disj : Disjoint (T2.1.erase w1) (T4.1.erase w2) := by
          rw [disjoint_left]; intro x hx2 hx4
          exact hc3 T2 T4 hne24 ⟨x, mem_inter.mpr ⟨(mem_erase.mp hx2).2, (mem_erase.mp hx4).2⟩⟩ (hcT2.trans hcT4.symm)
        have hsub : Q1 ∩ Q2 ⊆ (T1.1 ∩ T4.1) ∪ (T2.1 ∩ T3.1) := fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
          rcases mem_union.mp hx1 with h1 | h2 <;> rcases mem_union.mp hx2 with h3 | h4
          · exact absurd h3 (disjoint_left.mp h13_disj h1)
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h4).2⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp h2).2, (mem_erase.mp h3).2⟩)
          · exact absurd h4 (disjoint_left.mp h24_disj h2)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        have h14 := hKlin T1.1 T1.2 T4.1 T4.2 hne14
        have h23 := hKlin T2.1 T2.2 T3.1 T3.2 hne23; omega
      have hun_ge6 : 6 ≤ (Q1 ∪ Q2).card := by
        have := card_union_add_card_inter Q1 Q2; rw [hQ1_4, hQ2_4] at this; omega
      have hQ_sub : Q1 ∪ Q2 ⊆ R.filter fun r => (dWu r : ℤ) ≤ 1 := fun r hr => by
        have hrR : r ∈ R := (union_subset (union_subset hT1R hT2R) (union_subset hT3R hT4R)) hr
        refine mem_filter.mpr ⟨hrR, ?_⟩
        have hmiss : ∃ w ∈ W, ¬ ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none := by
          rcases mem_union.mp hr with h1 | h2
          · refine ⟨w1, hw1W, fun ⟨he, _⟩ => ?_⟩
            rcases mem_union.mp h1 with h1a | h1b
            · have hne : ({w1, r} : Blk) ≠ T1.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T1.1 T1.2] at this; omega
              have h2c := card_le_card (show ({w1, r} : Blk) ⊆ ({w1, r} : Blk) ∩ T1.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self w1 {r}, hw1T1⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h1a).2⟩)
              rw [card_pair (mem_erase.mp h1a).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T1.1 ((hK_mem T1.1).mp T1.2).1 hne; omega
            · have hne : ({w1, r} : Blk) ≠ T2.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T2.1 T2.2] at this; omega
              have h2c := card_le_card (show ({w1, r} : Blk) ⊆ ({w1, r} : Blk) ∩ T2.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self w1 {r}, hw1T2⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h1b).2⟩)
              rw [card_pair (mem_erase.mp h1b).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T2.1 ((hK_mem T2.1).mp T2.2).1 hne; omega
          · refine ⟨w2, hw2W, fun ⟨he, _⟩ => ?_⟩
            rcases mem_union.mp h2 with h2a | h2b
            · have hne : ({w2, r} : Blk) ≠ T3.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T3.1 T3.2] at this; omega
              have h2c := card_le_card (show ({w2, r} : Blk) ⊆ ({w2, r} : Blk) ∩ T3.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self w2 {r}, hw2T3⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h2a).2⟩)
              rw [card_pair (mem_erase.mp h2a).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T3.1 ((hK_mem T3.1).mp T3.2).1 hne; omega
            · have hne : ({w2, r} : Blk) ≠ T4.1 := fun h => by have := congrArg card h; rw [h2L2 _ he, hK3 T4.1 T4.2] at this; omega
              have h2c := card_le_card (show ({w2, r} : Blk) ⊆ ({w2, r} : Blk) ∩ T4.1 by
                intro q hq; rcases mem_insert.mp hq with hq' | hq
                · rw [hq']; exact mem_inter.mpr ⟨mem_insert_self w2 {r}, hw2T4⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self r), (mem_erase.mp h2b).2⟩)
              rw [card_pair (mem_erase.mp h2b).1.symm] at h2c
              have := hlin _ (hML ((hL2_mem _).mp he).1) T4.1 ((hK_mem T4.1).mp T4.2).1 hne; omega
        obtain ⟨w, hwW, hnot⟩ := hmiss
        have hlt : dWu r < W.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => by
          have hmem : w ∈ W.filter (fun w => ∃ he : ({w, r} : Blk) ∈ L2, f ⟨_, he⟩ = none) := by rw [h]; exact hwW
          exact hnot (mem_filter.mp hmem).2⟩)
        rw [hW_card, hm2] at hlt; omega
      have hle := card_le_card hQ_sub
      have hsum_eq : ∑ r ∈ R, (if (dWu r : ℤ) ≤ 1 then (1 : ℤ) else 0) = ((R.filter fun r => (dWu r : ℤ) ≤ 1).card : ℤ) := by
        rw [card_filter]; push_cast; rfl
      rw [hsum_eq]; omega
    have haU_z : ∑ r ∈ R, (aU r : ℤ) = 0 := by
      have : ∑ r ∈ R, (aU r : ℤ) = ((∑ r ∈ R, aU r : ℕ) : ℤ) := by push_cast; rfl
      rw [this, haU_0]; rfl
    have haW_z : ∑ r ∈ R, (aW r : ℤ) = 0 := by
      have : ∑ r ∈ R, (aW r : ℤ) = ((∑ r ∈ R, aW r : ℕ) : ℤ) := by push_cast; rfl
      rw [this, haW_0]; rfl
    have sR := sum_nonneg fun r hr => fC4_b (hRC4 r hr)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hR8, Nat.cast_ofNat] at sR
    linarith [sR, hsum_dUu_z, hsum_dWu_z, haU_z, haW_z, hinU_ge6, hinW_ge6, hbalA, hbalB]

end E19H4R1H1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro L M h _hdeg7 hcol6
  rcases h with ⟨hsize, hlin, hcov, hupper, _h10, h15, _hsup, h7, _hn5, hML, _hML3, _hpeel⟩
  let K := L.filter fun a => 3 ≤ a.card
  let L2 := M.filter fun e => e.card = 2
  have hcol6' : ∃ c : ↑K → Fin 6, E19H4R1H1.ValidC3 K c := by
    obtain ⟨c, hc⟩ := hcol6
    exact ⟨c, hc⟩
  obtain ⟨s₀, hs₀⟩ := E19H4R1H1.exists_cap6 L M K L2 rfl rfl hsize hlin hcov hupper h15 h7 hML hcol6'
  obtain ⟨s, hcap, hno_cyc⟩ := E19H4R1H1.exists_no_tight_cycle L M K L2 rfl rfl hsize hlin hcov hupper h7 hML s₀ hs₀
  exact E19H4Absorb.color_of_fournier_no_cycle_pub hsize hML rfl rfl (by decide : 6 ≤ 12)
    s.1.1 s.2.1 s.1.2 s.2.2.1 s.2.2.2 hcap hno_cyc
