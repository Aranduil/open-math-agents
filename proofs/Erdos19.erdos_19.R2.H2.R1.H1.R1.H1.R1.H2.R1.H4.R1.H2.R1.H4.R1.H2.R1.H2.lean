import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-! Step B: Forest condition and coloring from feasible 6-star matching for Cone m in {10, 11}. -/

open Finset
open scoped Classical

open private
  BaseHyp BaseHyp.size BaseHyp.linear BaseHyp.covers BaseHyp.maxSize
  BaseHyp.cone BaseHyp.supp11 BaseHyp.m_ge10 BaseHyp.m_le11 Colorable
  triple_card_eq3 deg_pair_add_two_triple
  pair_mem_of_not_in_triple sum_choose_two_triples_le
  Compatible Compatible.mk Compatible.pairs Compatible.matching Compatible.avoids Compatible.unique
  color_of_simple_seed
  r_bounds_m10_11 SCol6 mem_SCol6
  SCol6_card SCol6_sub_V11
  SCol6_inter_le_four count_SCol6_eq_deg sum_SCol6_card
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

private abbrev P_deg_pair_add_two_triple := @deg_pair_add_two_triple
private abbrev P_sum_choose_two_triples_le := @sum_choose_two_triples_le
private abbrev P_r_bounds_m10_11 := @r_bounds_m10_11
private abbrev P_count_SCol6_eq_deg := @count_SCol6_eq_deg
private abbrev P_SCol6_sub_V11 := @SCol6_sub_V11
private abbrev P_SCol6_card := @SCol6_card
private abbrev P_sum_SCol6_card := @sum_SCol6_card
private abbrev P_pair_mem_of_not_in_triple := @pair_mem_of_not_in_triple
private abbrev P_triple_card_eq3 := @triple_card_eq3

namespace E19H2H4H2H2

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

private lemma sum_SCol6_card {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∑ γ : Fin 6, (SCol6 c γ).card = 3 * (TSet L).card :=
  @P_sum_SCol6_card L hmax c hc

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


/- Part 3B Step B Core: shortest_cycle_of_not_forest, No-Add, No-Swap, Bijection, Pair-Gain, and Slack4 lemmas -/

private lemma shortest_cycle_of_not_forest {B : Block} {adj : Point → Point → Prop}
    [DecidableRel adj] (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hnot : ¬ ∀ K ⊆ B, K.Nonempty → ∃ x ∈ K, (K.filter fun y => adj x y).card ≤ 1) :
    (∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adj x y ∧ adj y z ∧ adj x z) ∨
    (∃ (L : ℕ) (hL : 4 ≤ L) (f : Fin L → Point), Function.Injective f ∧ (∀ i, f i ∈ B) ∧
      (∀ i : Fin L, adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i j : Fin L, adj (f i) (f j) →
        j.1 = (i.1 + 1) % L ∨ i.1 = (j.1 + 1) % L)) := by
  push Not at hnot
  obtain ⟨K, hKB, hKne, hK2⟩ := hnot
  -- Build an infinite non-backtracking walk in K: g 0 ∈ K, adj (g n) (g (n+1)), g (n+2) ≠ g n!
  obtain ⟨x0, hx0⟩ := hKne
  have hex_next : ∀ (prev cur : Point), cur ∈ K → ∃ nxt ∈ K, adj cur nxt ∧ nxt ≠ prev := by
    intro prev cur hcur
    have h2 := hK2 cur hcur
    have hpos : 0 < ((K.filter fun y => adj cur y).erase prev).card := by
      by_cases hm : prev ∈ K.filter fun y => adj cur y
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨nxt, hnxt⟩ := card_pos.mp hpos
    exact ⟨nxt, (mem_filter.mp (mem_erase.mp hnxt).2).1, (mem_filter.mp (mem_erase.mp hnxt).2).2, (mem_erase.mp hnxt).1⟩
  -- Define walk as pair (prev, cur) by recursion on ℕ!
  let step : ℕ → {p : Point × Point // p.2 ∈ K} := fun n =>
    Nat.rec ⟨(x0, x0), hx0⟩ (fun _ ih =>
      let h := hex_next ih.1.1 ih.1.2 ih.2
      ⟨(ih.1.2, h.choose), h.choose_spec.1⟩) n
  let g : ℕ → Point := fun n => (step n).1.2
  have hgK : ∀ n, g n ∈ K := fun n => (step n).2
  have hg_adj : ∀ n, adj (g n) (g (n + 1)) := fun n => by
    dsimp only [g, step]
    exact (hex_next (step n).1.1 (step n).1.2 (step n).2).choose_spec.2.1
  have hg_nb : ∀ n, g (n + 2) ≠ g n := fun n => by
    dsimp only [g, step]
    exact (hex_next (step (n + 1)).1.1 (step (n + 1)).1.2 (step (n + 1)).2).choose_spec.2.2
  -- By pigeonhole on Fin (K.card + 1) → K, there exist a < b with g a = g b!
  have hex_rep : ∃ a b : ℕ, a < b ∧ g a = g b := by
    by_contra hno; push Not at hno
    have hinj : Set.InjOn g (↑(range (K.card + 1)) : Set ℕ) := by
      intro a ha b hb heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno a b hlt heq
      · exact hno b a hgt heq.symm
    have hsub : (range (K.card + 1)).image g ⊆ K := by
      intro x hx; obtain ⟨n, _, rfl⟩ := mem_image.mp hx; exact hgK n
    have hcard := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at hcard; omega
  -- Take a minimal-length closed walk (L = b - a ≥ 3) with g a = g b!
  have hex_cyc : ∃ L : ℕ, ∃ (_hL : 3 ≤ L), ∃ f : Fin L → Point, Function.Injective f ∧ (∀ i, f i ∈ B) ∧
      ∀ i : Fin L, adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    have hex_len : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, g a = g (a + d) := by
      obtain ⟨a, b, hab, heq⟩ := hex_rep
      exact ⟨b - a, by omega, a, by rw [Nat.add_sub_cancel' (le_of_lt hab)]; exact heq⟩
    let d := Nat.find hex_len
    have hd_spec := Nat.find_spec hex_len
    obtain ⟨hd1, a, hga⟩ := hd_spec
    have hd_min : ∀ d', 1 ≤ d' → d' < d → ∀ x, g x ≠ g (x + d') := fun d' h1 hlt x heq =>
      Nat.find_min hex_len hlt ⟨h1, x, heq⟩
    have hd_ne1 : d ≠ 1 := fun h => by
      have h1 : g a = g (a + 1) := by rw [← h]; exact hga
      exact hirr (g a) (h1 ▸ hg_adj a)
    have hd_ne2 : d ≠ 2 := fun h => by
      have h2 : g a = g (a + 2) := by rw [← h]; exact hga
      exact hg_nb a h2.symm
    have hd3 : 3 ≤ d := by omega
    refine ⟨d, hd3, fun i => g (a + i.1), ?_, fun i => hKB (hgK (a + i.1)), fun i => ?_⟩
    · intro i j heq; by_contra hne
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hd_min (j.1 - i.1) (by omega) (by omega) (a + i.1) (by
          have : a + i.1 + (j.1 - i.1) = a + j.1 := by omega
          rw [this]; exact heq)
      · exact hd_min (i.1 - j.1) (by omega) (by omega) (a + j.1) (by
          have : a + j.1 + (i.1 - j.1) = a + i.1 := by omega
          rw [this]; exact heq.symm)
    · dsimp only; by_cases hlast : i.1 + 1 < d
      · rw [Nat.mod_eq_of_lt hlast]; exact hg_adj (a + i.1)
      · have hi_eq : i.1 + 1 = d := by omega
        rw [hi_eq, Nat.mod_self, add_zero, hga]
        have ha_eq : a + d = a + i.1 + 1 := by omega
        rw [ha_eq]; exact hg_adj (a + i.1)
  -- Take minimum L ≥ 3 among ALL simple cycles in B!
  let L := Nat.find hex_cyc
  have hL_spec := Nat.find_spec hex_cyc
  obtain ⟨hL3, f, hf_inj, hfB, hf_adj⟩ := hL_spec
  by_cases hLeq3 : L = 3
  · left
    refine ⟨f ⟨0, by omega⟩, hfB _, f ⟨1, by omega⟩, hfB _, f ⟨2, by omega⟩, hfB _,
            fun h => by have := congrArg Fin.val (hf_inj h); simp at this,
            fun h => by have := congrArg Fin.val (hf_inj h); simp at this,
            fun h => by have := congrArg Fin.val (hf_inj h); simp at this, ?_, ?_, ?_⟩
    · have h0 := hf_adj ⟨0, by omega⟩; convert h0 using 2; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
    · have h1 := hf_adj ⟨1, by omega⟩; convert h1 using 2; ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
    · have h2 := hf_adj ⟨2, by omega⟩
      have h2' : adj (f ⟨2, by omega⟩) (f ⟨0, by omega⟩) := by convert h2 using 2; ext; dsimp only; rw [show 2 + 1 = L by omega, Nat.mod_self]
      exact hsym _ _ h2'
  · right
    refine ⟨L, by omega, f, hf_inj, hfB, hf_adj, ?_⟩
    intro i j hadj; by_contra hno; push Not at hno
    obtain ⟨hn1, hn2⟩ := hno
    have hij_ne : i ≠ j := fun h => hirr (f i) (h ▸ hadj)
    -- Rotate so i < j (using symmetry of adj) and build a shorter cycle of length d+1 = (j - i) + 1 or (L - (j - i)) + 1!
    have hchord_contra : ∀ p q : Fin L, p.1 < q.1 → adj (f p) (f q) →
        q.1 ≠ (p.1 + 1) % L → p.1 ≠ (q.1 + 1) % L → False := by
      intro p q hpq hadjpq hq1 hp1
      have hd1 : 2 ≤ q.1 - p.1 := by
        by_contra hlt; have : q.1 = p.1 + 1 := by omega
        exact hq1 (by rw [this, Nat.mod_eq_of_lt (by omega)])
      have hd2 : q.1 - p.1 ≤ L - 2 := by
        by_contra hgt; have hqL : q.1 = L - 1 := by omega
        have hp0 : p.1 = 0 := by omega
        exact hp1 (by rw [hp0, hqL, Nat.sub_add_cancel (by omega), Nat.mod_self])
      let L' := q.1 - p.1 + 1
      have hL'3 : 3 ≤ L' := by omega
      have hL'lt : L' < L := by omega
      refine Nat.find_min hex_cyc hL'lt ⟨hL'3, fun k => f ⟨p.1 + k.1, by omega⟩, ?_, fun k => hfB _, fun k => ?_⟩
      · intro a b heq; have := congrArg Fin.val (hf_inj heq); dsimp only at this; exact Fin.ext (by omega)
      · dsimp only; by_cases hkl : k.1 + 1 < L'
        · have hstep := hf_adj ⟨p.1 + k.1, by omega⟩
          convert hstep using 2; ext; dsimp only; rw [Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt (by omega)]; omega
        · have hk_eq : k.1 + 1 = L' := by omega
          have h1 : (⟨p.1 + k.1, by omega⟩ : Fin L) = q := Fin.ext (by dsimp only; omega)
          have h2 : (⟨p.1 + (k.1 + 1) % L', by rw [hk_eq, Nat.mod_self, add_zero]; exact p.2⟩ : Fin L) = p :=
            Fin.ext (by dsimp only; rw [hk_eq, Nat.mod_self, add_zero])
          rw [h1, h2]; exact hsym _ _ hadjpq
    rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with hlt | hgt
    · exact hchord_contra i j hlt hadj hn1 hn2
    · exact hchord_contra j i hgt (hsym _ _ hadj) hn2 hn1

private lemma triple_pairs_in_R12_le_slack4 {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    let U := V11 v₀ \ (R₁ ∪ R₂)
    2 * ∑ t ∈ TSet L, (t ∩ (R₁ ∪ R₂)).card.choose 2 + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤
      6 * (TSet L).card + U.card * (U.card - 1) := by
  intro R₁ R₂ U
  let T := TSet L
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hR12_sub : R₁ ∪ R₂ ⊆ V11 v₀ := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum_V11 : ∑ v ∈ V11 v₀, deg T v = 3 * T.card := by
    have hall : ∑ v ∈ univ, deg T v = 3 * T.card := by
      have hdbl : ∑ v ∈ univ, deg T v = ∑ t ∈ T, t.card := by
        simp_rw [deg, card_eq_sum_ones, sum_filter]; rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_; rw [← sum_filter]
        have heq : univ.filter (fun v => v ∈ t) = t := by ext v; simp
        rw [heq]
      rw [hdbl, sum_congr rfl (fun t ht => triple_card_eq3 hmax ht), sum_const, smul_eq_mul, mul_comm]
    have hdv0 : deg T v₀ = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
      have h1 := (mem_filter.mp ht).1; have h2 := (mem_filter.mp ht).2
      have := hv₀ t (mem_filter.mp h1).1 h2; have := triple_card_eq3 hmax h1; omega)
    have hsp : ∑ v ∈ univ, deg T v = deg T v₀ + ∑ v ∈ V11 v₀, deg T v :=
      (add_sum_erase univ (fun v => deg T v) (mem_univ v₀)).symm
    omega
  have hsumU : ∑ v ∈ U, deg T v + R₁.card + 2 * R₂.card = 3 * T.card := by
    have hsp1 : ∑ v ∈ V11 v₀, deg T v = ∑ v ∈ U, deg T v + ∑ v ∈ R₁ ∪ R₂, deg T v := by
      rw [← sum_union disjoint_sdiff.symm, sdiff_union_of_subset hR12_sub]
    have hsp2 : ∑ v ∈ R₁ ∪ R₂, deg T v = ∑ v ∈ R₁, deg T v + ∑ v ∈ R₂, deg T v := sum_union hR12_disj
    have h1 : ∑ v ∈ R₁, deg T v = R₁.card := by
      rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ R₂, deg T v = 2 * R₂.card := by
      rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul, mul_comm]
    omega
  have hdblU : ∑ v ∈ U, deg T v = ∑ t ∈ T, (t ∩ U).card := by
    simp_rw [deg, card_eq_sum_ones, sum_filter]; rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_; rw [← sum_filter]
    have heq : U.filter (fun v => v ∈ t) = t ∩ U := by ext v; simp [and_comm]
    rw [heq]
  -- Pointwise identity: for each t ∈ T, t ⊆ V11 v₀, so (t ∩ U).card + (t ∩ (R₁ ∪ R₂)).card = 3,
  -- hence 2 * (3 - k).choose 2 + 4 * k = 6 + 2 * k.choose 2!
  have hpt : ∀ t ∈ T, 2 * (t ∩ (R₁ ∪ R₂)).card.choose 2 + 4 * (t ∩ U).card =
      6 + 2 * (t ∩ U).card.choose 2 := by
    intro t ht
    have ht_sub : t ⊆ V11 v₀ := fun x hx => mem_erase.mpr ⟨fun h => by
      have := hv₀ t (mem_filter.mp ht).1 (h ▸ hx); have := triple_card_eq3 hmax ht; omega, mem_univ x⟩
    have hpart : t = (t ∩ U) ∪ (t ∩ (R₁ ∪ R₂)) := by
      ext x; rw [mem_union, mem_inter, mem_inter, mem_sdiff]
      constructor
      · intro hxt; by_cases hm : x ∈ R₁ ∪ R₂; exact Or.inr ⟨hxt, hm⟩; exact Or.inl ⟨hxt, ht_sub hxt, hm⟩
      · rintro (⟨hxt, _⟩ | ⟨hxt, _⟩) <;> exact hxt
    have hdisj : Disjoint (t ∩ U) (t ∩ (R₁ ∪ R₂)) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hsum3 : (t ∩ U).card + (t ∩ (R₁ ∪ R₂)).card = 3 := by
      rw [← card_union_of_disjoint hdisj, ← hpart, triple_card_eq3 hmax ht]
    have hk_le3 : (t ∩ U).card ≤ 3 := by omega
    have h03 : (t ∩ U).card = 0 ∨ (t ∩ U).card = 1 ∨ (t ∩ U).card = 2 ∨ (t ∩ U).card = 3 := by omega
    rcases h03 with hk | hk | hk | hk
    · have hr : (t ∩ (R₁ ∪ R₂)).card = 3 := by omega
      rw [hr, hk]; decide
    · have hr : (t ∩ (R₁ ∪ R₂)).card = 2 := by omega
      rw [hr, hk]; decide
    · have hr : (t ∩ (R₁ ∪ R₂)).card = 1 := by omega
      rw [hr, hk]; decide
    · have hr : (t ∩ (R₁ ∪ R₂)).card = 0 := by omega
      rw [hr, hk]; decide
  have hsum_eq : 2 * ∑ t ∈ T, (t ∩ (R₁ ∪ R₂)).card.choose 2 + 4 * ∑ t ∈ T, (t ∩ U).card =
      6 * T.card + 2 * ∑ t ∈ T, (t ∩ U).card.choose 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm T.card 6, ← mul_sum]
  have hlinT : Linear T := fun a ha b hb hne => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have hpairU := sum_choose_two_triples_le hlinT U
  have h2c : 2 * U.card.choose 2 = U.card * (U.card - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have _ := hsupp11
  change 2 * ∑ t ∈ T, (t ∩ (R₁ ∪ R₂)).card.choose 2 + 4 * (3 * T.card - R₁.card - 2 * R₂.card) ≤ 6 * T.card + U.card * (U.card - 1)
  omega



/- Pair-gain bounds (from SCol6_inter_le_four), nt_inter_le3_of_same_free, and No-Add / No-Swap / Bijection -/

private lemma pair_gain_le2 {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {C : Finset (Fin 6)} (hC3 : C.card = 3)
    {u z : Point} (huz : u ≠ z)
    (hu_av : ∀ γ ∈ C, u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ))
    (hz_av : ∀ γ ∈ C, z ∈ (V11 v₀ \ SCol6 c γ).erase (w γ))
    {Bcomm : Block} (hB2 : Bcomm.card ≤ 2) :
    let gain (γ : Fin 6) := ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z \ Bcomm).card
    (∑ γ ∈ C, (SCol6 c γ).card = 18 → 2 ≤ ∑ γ ∈ C, gain γ) ∧
    (∑ γ ∈ C, (SCol6 c γ).card = 15 → 4 ≤ ∑ γ ∈ C, gain γ) ∧
    (∑ γ ∈ C, (SCol6 c γ).card = 12 → 6 ≤ ∑ γ ∈ C, gain γ) ∧
    (∑ γ ∈ C, (SCol6 c γ).card ≤ 9 → 7 ≤ ∑ γ ∈ C, gain γ) := by
  intro gain
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hAv_card : ∀ γ ∈ C, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z).card = 8 - (SCol6 c γ).card := fun γ hγ => by
    have h1 := hu_av γ hγ; have h2 := hz_av γ hγ
    have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
    rw [card_erase_of_mem (mem_erase.mpr ⟨huz.symm, h2⟩), card_erase_of_mem h1,
        card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
  have hgain_lb : ∀ γ ∈ C, (8 - (SCol6 c γ).card) - Bcomm.card ≤ gain γ := fun γ hγ => by
    dsimp only [gain]
    have h1 := card_sdiff_add_card_inter ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z) Bcomm
    have h2 : (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z) ∩ Bcomm).card ≤ Bcomm.card := card_le_card inter_subset_right
    rw [hAv_card γ hγ] at h1; omega
  -- Key: at most ONE γ ∈ C with (SCol6 c γ).card = 6 can have gain γ = 0!
  have hat_most_one_zero : ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≠ γ₂ →
      (SCol6 c γ₁).card = 6 → (SCol6 c γ₂).card = 6 → 1 ≤ gain γ₁ + gain γ₂ := by
    intro γ₁ h1 γ₂ h2 h12 hS1 hS2
    by_contra h0; push Not at h0
    have hg1 : gain γ₁ = 0 := by omega
    have hg2 : gain γ₂ = 0 := by omega
    have hsub_B : ∀ γ ∈ C, (SCol6 c γ).card = 6 → gain γ = 0 →
        SCol6 c γ ⊆ V11 v₀ \ ({u, z} ∪ Bcomm) ∧ Bcomm ⊆ V11 v₀ ∧ Bcomm.card = 2 ∧ u ∉ Bcomm ∧ z ∉ Bcomm := by
      intro γ hγ hS6 hg0
      let Av := (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z
      have hAv2 : Av.card = 2 := by rw [hAv_card γ hγ, hS6]
      have hAv_sub_B : Av ⊆ Bcomm := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hg0)
      have hB_eq2 : Bcomm.card = 2 := by have := card_le_card hAv_sub_B; omega
      have hAv_eq_B : Av = Bcomm := eq_of_subset_of_card_le hAv_sub_B (by omega)
      refine ⟨fun x hx => mem_sdiff.mpr ⟨SCol6_sub_V11 hmax hv₀ γ hx, fun hbad => ?_⟩,
              fun x hx => by rw [← hAv_eq_B] at hx; exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2).1,
              hB_eq2,
              fun hm => by rw [← hAv_eq_B] at hm; exact (mem_erase.mp (mem_erase.mp hm).2).1 rfl,
              fun hm => by rw [← hAv_eq_B] at hm; exact (mem_erase.mp hm).1 rfl⟩
      rcases mem_union.mp hbad with huzm | hBm
      · simp only [mem_insert, mem_singleton] at huzm
        rcases huzm with rfl | rfl
        · exact (mem_sdiff.mp (mem_erase.mp (hu_av γ hγ)).2).2 hx
        · exact (mem_sdiff.mp (mem_erase.mp (hz_av γ hγ)).2).2 hx
      · rw [← hAv_eq_B] at hBm
        exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hBm).2).2).2).2 hx
    obtain ⟨hsub1, hBV11, hBeq2, hunB, hznB⟩ := hsub_B γ₁ h1 hS1 hg1
    obtain ⟨hsub2, _, _, _, _⟩ := hsub_B γ₂ h2 hS2 hg2
    have huz_sub : ({u, z} : Block) ⊆ V11 v₀ := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
      · exact (mem_sdiff.mp (mem_erase.mp (hu_av γ₁ h1)).2).1
      · exact (mem_sdiff.mp (mem_erase.mp (hz_av γ₁ h1)).2).1
    have hdisj : Disjoint ({u, z} : Block) Bcomm := disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl; exact hunB h2; exact hznB h2
    have hcard7 : (V11 v₀ \ ({u, z} ∪ Bcomm)).card = 7 := by
      rw [card_sdiff_of_subset (union_subset huz_sub hBV11), hW11, card_union_of_disjoint hdisj, card_pair huz, hBeq2]
    have hunion := card_le_card (union_subset hsub1 hsub2)
    have hiu := card_union_add_card_inter (SCol6 c γ₁) (SCol6 c γ₂)
    have h4 := SCol6_inter_le_four hlin hpair h12
    omega
  obtain ⟨a, b, d, hab, had, hbd, hCeq⟩ := card_eq_three.mp hC3
  have haC : a ∈ C := hCeq ▸ by simp
  have hbC : b ∈ C := hCeq ▸ by simp
  have hdC : d ∈ C := hCeq ▸ by simp
  have hsum_S : ∑ γ ∈ C, (SCol6 c γ).card = (SCol6 c a).card + (SCol6 c b).card + (SCol6 c d).card := by
    rw [hCeq, sum_insert (by simp [hab, had]), sum_pair hbd]; omega
  have hsum_g : ∑ γ ∈ C, gain γ = gain a + gain b + gain d := by
    rw [hCeq, sum_insert (by simp [hab, had]), sum_pair hbd]; omega
  have ha_lb := hgain_lb a haC; have hb_lb := hgain_lb b hbC; have hd_lb := hgain_lb d hdC
  have h1ab := hat_most_one_zero a haC b hbC hab
  have h1ad := hat_most_one_zero a haC d hdC had
  have h1bd := hat_most_one_zero b hbC d hdC hbd
  rcases hSc_vals a with ha | ha | ha <;> rcases hSc_vals b with hb | hb | hb <;> rcases hSc_vals d with hd | hd | hd
  all_goals
    rw [ha, hb, hd] at hsum_S
    rw [ha] at ha_lb; rw [hb] at hb_lb; rw [hd] at hd_lb
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals try omega


private lemma pair_gain_le3 {L : Space} {v₀ : Point}
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {C : Finset (Fin 6)} (hC3 : C.card = 3)
    {u z : Point} (huz : u ≠ z)
    (hu_av : ∀ γ ∈ C, u ∈ (V11 v₀ \ SCol6 c γ).erase (w γ))
    (hz_av : ∀ γ ∈ C, z ∈ (V11 v₀ \ SCol6 c γ).erase (w γ))
    {Bcomm : Block} (hB3 : Bcomm.card ≤ 3) :
    let gain (γ : Fin 6) := ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z \ Bcomm).card
    (∑ γ ∈ C, (SCol6 c γ).card = 15 → 2 ≤ ∑ γ ∈ C, gain γ) ∧
    (∑ γ ∈ C, (SCol6 c γ).card = 12 → 4 ≤ ∑ γ ∈ C, gain γ) ∧
    (∑ γ ∈ C, (SCol6 c γ).card ≤ 9 → 5 ≤ ∑ γ ∈ C, gain γ) := by
  intro gain
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hgain_lb : ∀ γ ∈ C, (8 - (SCol6 c γ).card) - Bcomm.card ≤ gain γ := fun γ hγ => by
    dsimp only [gain]
    have h1 := card_sdiff_add_card_inter ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z) Bcomm
    have h2 : (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z) ∩ Bcomm).card ≤ Bcomm.card := card_le_card inter_subset_right
    have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
    have hAv : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z).card = 8 - (SCol6 c γ).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huz.symm, hz_av γ hγ⟩), card_erase_of_mem (hu_av γ hγ),
          card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
    omega
  obtain ⟨a, b, d, hab, had, hbd, hCeq⟩ := card_eq_three.mp hC3
  have haC : a ∈ C := hCeq ▸ by simp
  have hbC : b ∈ C := hCeq ▸ by simp
  have hdC : d ∈ C := hCeq ▸ by simp
  have hsum_S : ∑ γ ∈ C, (SCol6 c γ).card = (SCol6 c a).card + (SCol6 c b).card + (SCol6 c d).card := by
    rw [hCeq, sum_insert (by simp [hab, had]), sum_pair hbd]; omega
  have hsum_g : ∑ γ ∈ C, gain γ = gain a + gain b + gain d := by
    rw [hCeq, sum_insert (by simp [hab, had]), sum_pair hbd]; omega
  have ha_lb := hgain_lb a haC; have hb_lb := hgain_lb b hbC; have hd_lb := hgain_lb d hdC
  rcases hSc_vals a with ha | ha | ha <;> rcases hSc_vals b with hb | hb | hb <;> rcases hSc_vals d with hd | hd | hd
  all_goals
    rw [ha, hb, hd] at hsum_S
    rw [ha] at ha_lb; rw [hb] at hb_lb; rw [hd] at hd_lb
    refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

private lemma nt_inter_le3_of_same_free {L : Space}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {x z : Point} (hxz : x ≠ z) (hdx2 : deg (TSet L) x = 2) (hdz2 : deg (TSet L) z = 2)
    (hnot_tri : ∀ t ∈ TSet L, ¬ ({x, z} : Block) ⊆ t)
    {C2 : Finset (Fin 6)} (hC2 : C2.card = 3)
    (hxC2 : ∀ A : ↑(TSet L), x ∈ A.1 → c A ∈ C2)
    (hzC2 : ∀ A : ↑(TSet L), z ∈ A.1 → c A ∈ C2) :
    ((univ.filter fun v => ∃ t ∈ TSet L, x ∈ t ∧ v ∈ t ∧ v ≠ x) ∩
     (univ.filter fun v => ∃ t ∈ TSet L, z ∈ t ∧ v ∈ t ∧ v ≠ z)).card ≤ 3 := by
  by_contra hgt
  obtain ⟨tx1, tx2, htx12, htx_eq⟩ := card_eq_two.mp hdx2
  obtain ⟨tz1, tz2, htz12, htz_eq⟩ := card_eq_two.mp hdz2
  have htx1m : tx1 ∈ (TSet L).filter (fun t => x ∈ t) := htx_eq ▸ by simp
  have htx2m : tx2 ∈ (TSet L).filter (fun t => x ∈ t) := htx_eq ▸ by simp
  have htz1m : tz1 ∈ (TSet L).filter (fun t => z ∈ t) := htz_eq ▸ by simp
  have htz2m : tz2 ∈ (TSet L).filter (fun t => z ∈ t) := htz_eq ▸ by simp
  have htx1T := (mem_filter.mp htx1m).1; have hx1 := (mem_filter.mp htx1m).2
  have htx2T := (mem_filter.mp htx2m).1; have hx2 := (mem_filter.mp htx2m).2
  have htz1T := (mem_filter.mp htz1m).1; have hz1 := (mem_filter.mp htz1m).2
  have htz2T := (mem_filter.mp htz2m).1; have hz2 := (mem_filter.mp htz2m).2
  let Nx := tx1.erase x ∪ tx2.erase x
  let Nz := tz1.erase z ∪ tz2.erase z
  have hNx_eq : (univ.filter fun v => ∃ t ∈ TSet L, x ∈ t ∧ v ∈ t ∧ v ≠ x) = Nx := by
    let T := TSet L
    change (univ.filter fun v => ∃ t ∈ T, x ∈ t ∧ v ∈ t ∧ v ≠ x) = Nx
    ext v; simp only [Nx, mem_filter, mem_univ, true_and, mem_union, mem_erase]
    constructor
    · rintro ⟨t, htT, hxt, hvt, hvx⟩
      have htm : t ∈ ({tx1, tx2} : Space) := htx_eq ▸ mem_filter.mpr ⟨htT, hxt⟩
      simp only [mem_insert, mem_singleton] at htm
      rcases htm with rfl | rfl; exact Or.inl ⟨hvx, hvt⟩; exact Or.inr ⟨hvx, hvt⟩
    · rintro (⟨hvx, hvt⟩ | ⟨hvx, hvt⟩); exact ⟨tx1, htx1T, hx1, hvt, hvx⟩; exact ⟨tx2, htx2T, hx2, hvt, hvx⟩
  have hNz_eq : (univ.filter fun v => ∃ t ∈ TSet L, z ∈ t ∧ v ∈ t ∧ v ≠ z) = Nz := by
    let T := TSet L
    change (univ.filter fun v => ∃ t ∈ T, z ∈ t ∧ v ∈ t ∧ v ≠ z) = Nz
    ext v; simp only [Nz, mem_filter, mem_univ, true_and, mem_union, mem_erase]
    constructor
    · rintro ⟨t, htT, hzt, hvt, hvz⟩
      have htm : t ∈ ({tz1, tz2} : Space) := htz_eq ▸ mem_filter.mpr ⟨htT, hzt⟩
      simp only [mem_insert, mem_singleton] at htm
      rcases htm with rfl | rfl; exact Or.inl ⟨hvz, hvt⟩; exact Or.inr ⟨hvz, hvt⟩
    · rintro (⟨hvz, hvt⟩ | ⟨hvz, hvt⟩); exact ⟨tz1, htz1T, hz1, hvt, hvz⟩; exact ⟨tz2, htz2T, hz2, hvt, hvz⟩
  rw [hNx_eq, hNz_eq] at hgt
  have hNx_le4 : Nx.card ≤ 4 := (card_union_le _ _).trans (by rw [card_erase_of_mem hx1, card_erase_of_mem hx2, triple_card_eq3 hmax htx1T, triple_card_eq3 hmax htx2T])
  have hNz_le4 : Nz.card ≤ 4 := (card_union_le _ _).trans (by rw [card_erase_of_mem hz1, card_erase_of_mem hz2, triple_card_eq3 hmax htz1T, triple_card_eq3 hmax htz2T])
  have hNx_eq_Nz : Nx = Nz := by
    have h1 : Nx ∩ Nz = Nx := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : Nx ∩ Nz = Nz := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h1.symm.trans h2
  -- Every tx_i intersects EVERY tz_j!
  have hall_inter : ∀ tx ∈ ({tx1, tx2} : Space), ∀ tz ∈ ({tz1, tz2} : Space), (tx ∩ tz).Nonempty := by
    intro tx htx tz htz
    have htxT : tx ∈ TSet L := by simp only [mem_insert, mem_singleton] at htx; rcases htx with rfl | rfl; exact htx1T; exact htx2T
    have hxt : x ∈ tx := by simp only [mem_insert, mem_singleton] at htx; rcases htx with rfl | rfl; exact hx1; exact hx2
    have htzT : tz ∈ TSet L := by simp only [mem_insert, mem_singleton] at htz; rcases htz with rfl | rfl; exact htz1T; exact htz2T
    have hzt : z ∈ tz := by simp only [mem_insert, mem_singleton] at htz; rcases htz with rfl | rfl; exact hz1; exact hz2
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    -- Then tx.erase x (size 2) ⊆ Nz \ tz.erase z ⊆ other tz'!
    have hsub_other : ∀ tz' ∈ ({tz1, tz2} : Space), tz' ≠ tz → tx.erase x ⊆ tz'.erase z := by
      intro tz' htz' hne v hv
      have hvNz : v ∈ Nz := hNx_eq_Nz ▸ (by
        simp only [mem_insert, mem_singleton] at htx; rcases htx with rfl | rfl
        · exact mem_union_left _ hv
        · exact mem_union_right _ hv)
      have hvnt : v ∉ tz := fun hvt => by
        have : v ∈ tx ∩ tz := mem_inter.mpr ⟨(mem_erase.mp hv).2, hvt⟩
        rw [hdisj] at this; exact notMem_empty v this
      simp only [mem_insert, mem_singleton] at htz htz'
      rcases htz with rfl | rfl <;> rcases htz' with rfl | rfl
      · exact absurd rfl hne
      · exact (mem_union.mp hvNz).resolve_left (fun hm => hvnt (mem_erase.mp hm).2)
      · exact (mem_union.mp hvNz).resolve_right (fun hm => hvnt (mem_erase.mp hm).2)
      · exact absurd rfl hne
    have hex_other : ∃ tz' ∈ ({tz1, tz2} : Space), tz' ≠ tz := by
      simp only [mem_insert, mem_singleton] at htz; rcases htz with rfl | rfl
      · exact ⟨tz2, by simp, htz12.symm⟩
      · exact ⟨tz1, by simp, htz12⟩
    obtain ⟨tz', htz', hne'⟩ := hex_other
    have htz'T : tz' ∈ TSet L := by simp only [mem_insert, mem_singleton] at htz'; rcases htz' with rfl | rfl; exact htz1T; exact htz2T
    have hzt' : z ∈ tz' := by simp only [mem_insert, mem_singleton] at htz'; rcases htz' with rfl | rfl; exact hz1; exact hz2
    have hsub2 : tx.erase x ⊆ tx ∩ tz' := fun v hv => mem_inter.mpr ⟨(mem_erase.mp hv).2, (mem_erase.mp (hsub_other tz' htz' hne' hv)).2⟩
    have hne_xt : tx ≠ tz' := fun heq => hnot_tri tx htxT (fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exact hxt; exact heq ▸ hzt')
    have hle1 := hlin tx (mem_filter.mp htxT).1 tz' (mem_filter.mp htz'T).1 hne_xt
    have hcard2 : (tx.erase x).card = 2 := by rw [card_erase_of_mem hxt, triple_card_eq3 hmax htxT]
    have := card_le_card hsub2; omega
  -- So the 4 triples tx1, tx2, tz1, tz2 are pairwise distinct AND pairwise intersecting, hence have 4 distinct colors in C2 (card 3)!
  let S4 : Finset ↑(TSet L) := {⟨tx1, htx1T⟩, ⟨tx2, htx2T⟩, ⟨tz1, htz1T⟩, ⟨tz2, htz2T⟩}
  have hne_xz : ∀ tx ∈ ({tx1, tx2} : Space), ∀ tz ∈ ({tz1, tz2} : Space), tx ≠ tz := fun tx htx tz htz heq => by
    have htxT : tx ∈ TSet L := by simp only [mem_insert, mem_singleton] at htx; rcases htx with rfl | rfl; exact htx1T; exact htx2T
    have hxt : x ∈ tx := by simp only [mem_insert, mem_singleton] at htx; rcases htx with rfl | rfl; exact hx1; exact hx2
    have hzt : z ∈ tz := by simp only [mem_insert, mem_singleton] at htz; rcases htz with rfl | rfl; exact hz1; exact hz2
    exact hnot_tri tx htxT (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exact hxt; exact heq ▸ hzt)
  have hS4_card : S4.card = 4 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Subtype.mk.injEq, not_or]; exact ⟨htx12, hne_xz tx1 (by simp) tz1 (by simp), hne_xz tx1 (by simp) tz2 (by simp)⟩)]
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Subtype.mk.injEq, not_or]; exact ⟨hne_xz tx2 (by simp) tz1 (by simp), hne_xz tx2 (by simp) tz2 (by simp)⟩)]
    rw [card_pair (by intro h; exact htz12 (congrArg Subtype.val h))]
  have hinj : Set.InjOn c ↑S4 := by
    intro A hA B hB hceq; by_contra hne
    have hA' := Finset.mem_coe.mp hA; have hB' := Finset.mem_coe.mp hB
    simp only [S4, mem_insert, mem_singleton] at hA' hB'
    have hinter : (A.1 ∩ B.1).Nonempty := by
      rcases hA' with rfl | rfl | rfl | rfl <;> rcases hB' with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
      · exact hall_inter tx1 (by simp) tz1 (by simp)
      · exact hall_inter tx1 (by simp) tz2 (by simp)
      · exact ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩
      · exact absurd rfl hne
      · exact hall_inter tx2 (by simp) tz1 (by simp)
      · exact hall_inter tx2 (by simp) tz2 (by simp)
      · exact (inter_comm tx1 tz1) ▸ hall_inter tx1 (by simp) tz1 (by simp)
      · exact (inter_comm tx2 tz1) ▸ hall_inter tx2 (by simp) tz1 (by simp)
      · exact absurd rfl hne
      · exact ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩
      · exact (inter_comm tx1 tz2) ▸ hall_inter tx1 (by simp) tz2 (by simp)
      · exact (inter_comm tx2 tz2) ▸ hall_inter tx2 (by simp) tz2 (by simp)
      · exact ⟨z, mem_inter.mpr ⟨hz2, hz1⟩⟩
      · exact absurd rfl hne
    exact hc A B hne hinter hceq
  have him_sub : S4.image c ⊆ C2 := by
    intro γ hγ; obtain ⟨A, hA, rfl⟩ := mem_image.mp hγ
    simp only [S4, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact hxC2 ⟨tx1, htx1T⟩ hx1
    · exact hxC2 ⟨tx2, htx2T⟩ hx2
    · exact hzC2 ⟨tz1, htz1T⟩ hz1
    · exact hzC2 ⟨tz2, htz2T⟩ hz2
  have hle := card_le_card him_sub
  rw [card_image_of_injOn hinj, hS4_card, hC2] at hle; omega


/- Part 3B Step B: MinFeas definitions, No-Add, No-Swap, Bijection, and Triangle Kill -/

private def ERem (L : Space) (N : Fin 6 → Space) : Space := PSet L \ Absorbed N

private def BSet (L : Space) (N : Fin 6 → Space) : Block :=
  univ.filter fun v : Point => deg (ERem L N) v = 6

private def ExtraN (v₀ : Point) (w : Fin 6 → Point) (N : Fin 6 → Space) (γ : Fin 6) : Space :=
  (N γ).erase {v₀, w γ}

private def MVerts (v₀ : Point) (w : Fin 6 → Point) (N : Fin 6 → Space) (γ : Fin 6) : Block :=
  (ExtraN v₀ w N γ).biUnion id

private def FreeN {L : Space} (v₀ : Point) (c : ↑(TSet L) → Fin 6) (w : Fin 6 → Point)
    (N : Fin 6 → Space) (v : Point) : Finset (Fin 6) :=
  univ.filter fun γ : Fin 6 =>
    v ∈ (V11 v₀ \ SCol6 c γ).erase (w γ) ∧ v ∉ MVerts v₀ w N γ

private def CExtra (v₀ : Point) (w : Fin 6 → Point) (N : Fin 6 → Space) (v : Point) : ℕ :=
  (univ.filter fun γ : Fin 6 => v ∈ MVerts v₀ w N γ).card

private def H5Set (L : Space) (v₀ : Point) (w : Fin 6 → Point) (N : Fin 6 → Space) : Block :=
  (V11 v₀).filter fun v => 5 ≤ deg (ERem L N) v ∧ 1 ≤ CExtra v₀ w N v

private lemma mem_MVerts {v₀ : Point} {w : Fin 6 → Point} {N : Fin 6 → Space} {γ : Fin 6} {v : Point} :
    v ∈ MVerts v₀ w N γ ↔ ∃ e ∈ ExtraN v₀ w N γ, v ∈ e := by
  simp [MVerts]

private lemma MVerts_sub_Avail0 {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    (hN : Compatible L c N) (hstar : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) (γ : Fin 6) :
    MVerts v₀ w N γ ⊆ (V11 v₀ \ SCol6 c γ).erase (w γ) := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_MVerts.mp hv
  have hene : e ≠ {v₀, w γ} := (mem_erase.mp he).1
  have heN : e ∈ N γ := (mem_erase.mp he).2
  have hdisj := (Compatible.matching hN) γ e heN {v₀, w γ} (hstar γ) hene
  have hv_ne_v0 : v ≠ v₀ := fun h => disjoint_left.mp hdisj hve (h ▸ mem_insert_self _ _)
  have hv_ne_w : v ≠ w γ := fun h => disjoint_left.mp hdisj hve (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hv_nS : v ∉ SCol6 c γ := fun hm => by
    obtain ⟨A, hcA, hvA⟩ := mem_SCol6.mp hm
    exact disjoint_left.mp ((Compatible.avoids hN) A e (hcA.symm ▸ heN)) hvA hve
  exact mem_erase.mpr ⟨hv_ne_w, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv_ne_v0, mem_univ v⟩, hv_nS⟩⟩

private lemma MVerts_partner {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    (hN : Compatible L c N) {γ : Fin 6} {a : Point} (ha : a ∈ MVerts v₀ w N γ) :
    ∃ b : Point, b ≠ a ∧ ({a, b} : Block) ∈ ExtraN v₀ w N γ := by
  obtain ⟨e, he, hae⟩ := mem_MVerts.mp ha
  have heP : e ∈ PSet L := (Compatible.pairs hN) γ (mem_erase.mp he).2
  have he2 : e.card = 2 := (mem_filter.mp heP).2
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hae, he2])
  have hbm : b ∈ e.erase a := hb_eq ▸ mem_singleton_self _
  have hba : b ≠ a := (mem_erase.mp hbm).1
  have hbe : b ∈ e := (mem_erase.mp hbm).2
  have he_eq : e = {a, b} := (eq_of_subset_of_card_le
    (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hae; exact hbe)
    (by rw [he2, card_pair hba.symm])).symm
  exact ⟨b, hba, he_eq ▸ he⟩

private lemma MVerts_partner_unique {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    (hN : Compatible L c N) {γ : Fin 6} {a b₁ b₂ : Point}
    (h1 : ({a, b₁} : Block) ∈ ExtraN v₀ w N γ) (h2 : ({a, b₂} : Block) ∈ ExtraN v₀ w N γ)
    (hb1 : b₁ ≠ a) : b₁ = b₂ := by
  have heq : ({a, b₁} : Block) = {a, b₂} := by
    by_contra hne
    exact disjoint_left.mp ((Compatible.matching hN) γ _ (mem_erase.mp h1).2 _ (mem_erase.mp h2).2 hne)
      (mem_insert_self _ _) (mem_insert_self _ _)
  have hm : b₁ ∈ ({a, b₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hm
  exact hm.resolve_left hb1

private lemma deg_absorbed_eq_star_add_CExtra {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    (hw_inj : Function.Injective w) (_hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ)
    {v : Point} (hv : v ∈ V11 v₀) :
    deg (Absorbed N) v = (if v ∈ univ.image w then 1 else 0) + CExtra v₀ w N v := by
  have hv0 : v ≠ v₀ := (mem_erase.mp hv).1
  -- Bijection between (Absorbed N).filter (v ∈ ·) and {γ | v ∈ N γ.biUnion id}!
  have hbij : deg (Absorbed N) v = (univ.filter fun γ : Fin 6 => ∃ e ∈ N γ, v ∈ e).card := by
    rw [deg]
    refine card_bij (fun e he => (mem_biUnion.mp (mem_filter.mp he).1).choose) ?_ ?_ ?_
    · intro e he
      have hsp := (mem_biUnion.mp (mem_filter.mp he).1).choose_spec
      exact mem_filter.mpr ⟨mem_univ _, e, hsp.2, (mem_filter.mp he).2⟩
    · intro e₁ h1 e₂ h2 hceq
      have hsp1 := (mem_biUnion.mp (mem_filter.mp h1).1).choose_spec
      have hsp2 := (mem_biUnion.mp (mem_filter.mp h2).1).choose_spec
      by_contra hne
      exact disjoint_left.mp ((Compatible.matching hN) _ e₁ hsp1.2 e₂ (hceq ▸ hsp2.2) hne)
        (mem_filter.mp h1).2 (mem_filter.mp h2).2
    · intro γ hγ
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hγ).2
      have heAbs : e ∈ Absorbed N := mem_biUnion.mpr ⟨γ, mem_univ _, heN⟩
      refine ⟨e, mem_filter.mpr ⟨heAbs, hve⟩, ?_⟩
      have hsp := (mem_biUnion.mp heAbs).choose_spec
      by_contra hne
      exact disjoint_left.mp ((Compatible.unique hN) _ γ hne) hsp.2 heN
  rw [hbij]
  -- Split {γ | ∃ e ∈ N γ, v ∈ e} into {γ | w γ = v} and {γ | v ∈ MVerts v₀ w N γ} (disjoint!)
  have hpart : (univ.filter fun γ : Fin 6 => ∃ e ∈ N γ, v ∈ e) =
      (univ.filter fun γ : Fin 6 => w γ = v) ∪ (univ.filter fun γ : Fin 6 => v ∈ MVerts v₀ w N γ) := by
    ext γ; simp only [mem_filter, mem_union, mem_univ, true_and, mem_MVerts, ExtraN, mem_erase]
    constructor
    · rintro ⟨e, heN, hve⟩
      by_cases he : e = {v₀, w γ}
      · left; rw [he, mem_insert, mem_singleton] at hve; exact (hve.resolve_left hv0).symm
      · right; exact ⟨e, ⟨he, heN⟩, hve⟩
    · rintro (rfl | ⟨e, ⟨_, heN⟩, hve⟩)
      · exact ⟨{v₀, w γ}, hstar γ, mem_insert_of_mem (mem_singleton_self _)⟩
      · exact ⟨e, heN, hve⟩
  have hdisj : Disjoint (univ.filter fun γ : Fin 6 => w γ = v)
      (univ.filter fun γ : Fin 6 => v ∈ MVerts v₀ w N γ) :=
    disjoint_left.mpr fun γ h1 h2 => by
      have hw := (mem_filter.mp h1).2
      have hvM := (mem_filter.mp h2).2
      exact (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ hvM)).1 hw.symm
  rw [hpart, card_union_of_disjoint hdisj]
  have hw_card : (univ.filter fun γ : Fin 6 => w γ = v).card = if v ∈ univ.image w then 1 else 0 := by
    by_cases hm : v ∈ univ.image w
    · rw [if_pos hm]; obtain ⟨γ, _, rfl⟩ := mem_image.mp hm
      have heq : (univ.filter fun i : Fin 6 => w i = w γ) = {γ} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hw_inj h, fun h => h ▸ rfl⟩
      rw [heq, card_singleton]
    · rw [if_neg hm]; exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun γ hγ =>
        hm (mem_image.mpr ⟨γ, mem_univ _, (mem_filter.mp hγ).2⟩))
  rw [hw_card]; rfl

private lemma FreeN_card {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ)
    {v : Point} (hv : v ∈ V11 v₀) :
    (FreeN v₀ c w N v).card + deg (TSet L) v + (if v ∈ univ.image w then 1 else 0) + CExtra v₀ w N v = 6 := by
  let S1 := univ.filter fun γ : Fin 6 => v ∈ SCol6 c γ
  let S2 := univ.filter fun γ : Fin 6 => w γ = v
  let S3 := univ.filter fun γ : Fin 6 => v ∈ MVerts v₀ w N γ
  have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun γ h1 h2 =>
    (mem_sdiff.mp (hw_av γ)).2 ((mem_filter.mp h2).2.symm ▸ (mem_filter.mp h1).2)
  have hd13 : Disjoint S1 S3 := disjoint_left.mpr fun γ h1 h3 =>
    (mem_sdiff.mp (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ (mem_filter.mp h3).2)).2).2 (mem_filter.mp h1).2
  have hd23 : Disjoint S2 S3 := disjoint_left.mpr fun γ h2 h3 =>
    (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ (mem_filter.mp h3).2)).1 (mem_filter.mp h2).2.symm
  have hpart : (univ : Finset (Fin 6)) = FreeN v₀ c w N v ∪ (S1 ∪ (S2 ∪ S3)) := by
    ext γ; rw [mem_union, mem_union, mem_union]
    simp only [FreeN, S1, S2, S3, mem_univ, mem_filter, true_and, true_iff]
    by_cases h1 : v ∈ SCol6 c γ
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : w γ = v
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : v ∈ MVerts v₀ w N γ
        · exact Or.inr (Or.inr (Or.inr h3))
        · exact Or.inl ⟨mem_erase.mpr ⟨Ne.symm h2, mem_sdiff.mpr ⟨hv, h1⟩⟩, h3⟩
  have hdF : Disjoint (FreeN v₀ c w N v) (S1 ∪ (S2 ∪ S3)) := disjoint_left.mpr fun γ hF hU => by
    have hF' := (mem_filter.mp hF).2
    rcases mem_union.mp hU with h1 | h23
    · exact (mem_sdiff.mp (mem_erase.mp hF'.1).2).2 (mem_filter.mp h1).2
    · rcases mem_union.mp h23 with h2 | h3
      · exact (mem_erase.mp hF'.1).1 (mem_filter.mp h2).2.symm
      · exact hF'.2 (mem_filter.mp h3).2
  have hcard := congrArg Finset.card hpart
  rw [card_univ, Fintype.card_fin, card_union_of_disjoint hdF,
      card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12, hd13⟩),
      card_union_of_disjoint hd23] at hcard
  have hS1 : S1.card = deg (TSet L) v := count_SCol6_eq_deg hc v
  have hS2 : S2.card = if v ∈ univ.image w then 1 else 0 := by
    by_cases hm : v ∈ univ.image w
    · rw [if_pos hm]; obtain ⟨γ, _, rfl⟩ := mem_image.mp hm
      have heq : S2 = {γ} := by ext i; simp only [S2, mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨fun h => hw_inj h, fun h => h ▸ rfl⟩
      rw [heq, card_singleton]
    · rw [if_neg hm]; exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun γ hγ => hm (mem_image.mpr ⟨γ, mem_univ _, (mem_filter.mp hγ).2⟩))
  rw [hS1, hS2] at hcard
  change 6 = (FreeN v₀ c w N v).card + (deg (TSet L) v + ((if v ∈ univ.image w then 1 else 0) + CExtra v₀ w N v)) at hcard
  omega

private lemma sum_H5_MVerts_eq {L : Space} {v₀ : Point} {w : Fin 6 → Point} {N : Fin 6 → Space} :
    ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card =
      ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v := by
  have h1 : ∀ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card =
      ∑ v ∈ H5Set L v₀ w N, if v ∈ MVerts v₀ w N γ then 1 else 0 := fun γ => by
    rw [← sum_filter]
    have heq : (H5Set L v₀ w N).filter (fun v => v ∈ MVerts v₀ w N γ) = H5Set L v₀ w N ∩ MVerts v₀ w N γ := by
      ext v; rw [mem_filter, mem_inter]
    rw [heq, card_eq_sum_ones]
  have h2 : ∀ v ∈ H5Set L v₀ w N, CExtra v₀ w N v = ∑ γ : Fin 6, if v ∈ MVerts v₀ w N γ then 1 else 0 := fun v _ => by
    rw [CExtra, card_eq_sum_ones, sum_filter]
  calc ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card
      = ∑ γ : Fin 6, ∑ v ∈ H5Set L v₀ w N, if v ∈ MVerts v₀ w N γ then 1 else 0 := sum_congr rfl fun γ _ => h1 γ
    _ = ∑ v ∈ H5Set L v₀ w N, ∑ γ : Fin 6, if v ∈ MVerts v₀ w N γ then 1 else 0 := sum_comm
    _ = ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v := sum_congr rfl fun v hv => (h2 v hv).symm

-- No-Add, No-Swap, and Bijection lemmas for a cardinality-minimal N in Feas!
private lemma no_add_of_min {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u v : Point} (huB : u ∈ BSet L N) (huvE : ({u, v} : Block) ∈ ERem L N)
    {γ : Fin 6} (huF : γ ∈ FreeN v₀ c w N u) : γ ∉ FreeN v₀ c w N v := by
  intro hvF
  have hNsub : Absorbed N ⊆ PSet L := biUnion_subset.mpr fun i _ => (Compatible.pairs hN) i
  have huvP := (mem_sdiff.mp huvE).1; have huvNot := (mem_sdiff.mp huvE).2
  have huF' := (mem_filter.mp huF).2; have hvF' := (mem_filter.mp hvF).2
  have hdisjS : Disjoint ({u, v} : Block) (SCol6 c γ) := disjoint_left.mpr fun x hx hxS => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
    · exact (mem_sdiff.mp (mem_erase.mp huF'.1).2).2 hxS
    · exact (mem_sdiff.mp (mem_erase.mp hvF'.1).2).2 hxS
  have hdisjN : ∀ f ∈ N γ, Disjoint ({u, v} : Block) f := fun f hf =>
    disjoint_left.mpr fun x hx hxf => by
      simp only [mem_insert, mem_singleton] at hx
      by_cases hfe : f = {v₀, w γ}
      · rw [hfe, mem_insert, mem_singleton] at hxf
        rcases hx with rfl | rfl <;> rcases hxf with rfl | rfl
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp huF'.1).2).1).1 rfl
        · exact (mem_erase.mp huF'.1).1 rfl
        · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hvF'.1).2).1).1 rfl
        · exact (mem_erase.mp hvF'.1).1 rfl
      · rcases hx with rfl | rfl
        · exact huF'.2 (mem_MVerts.mpr ⟨f, mem_erase.mpr ⟨hfe, hf⟩, hxf⟩)
        · exact hvF'.2 (mem_MVerts.mpr ⟨f, mem_erase.mpr ⟨hfe, hf⟩, hxf⟩)
  let N' := addEdgeN N γ {u, v}
  have hN'c := addEdgeN_compat hN huvP huvNot hdisjS hdisjN
  have hN's : ∀ i, ({v₀, w i} : Block) ∈ N' i := fun i => addEdgeN_mem_of_mem (hstar i)
  have hN'd : ∀ x, deg (ERem L N') x = if x ∈ ({u, v} : Block) then deg (ERem L N) x - 1 else deg (ERem L N) x :=
    fun x => deg_sdiff_addEdgeN hNsub huvP huvNot x
  have hdeg6' : ∀ x, deg (ERem L N') x ≤ 6 := fun x => by rw [hN'd x]; have := hdeg6 x; split_ifs <;> omega
  have hsubB : BSet L N' ⊆ (BSet L N).erase u := by
    intro x hx; have hx6 := (mem_filter.mp hx).2; rw [hN'd x] at hx6
    by_cases hxu : x = u
    · subst hxu; rw [if_pos (mem_insert_self _ _)] at hx6; have := (mem_filter.mp huB).2; omega
    · refine mem_erase.mpr ⟨hxu, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      split_ifs at hx6; · have := hdeg6 x; omega
      · exact hx6
  have hle := hmin N' hN'c hN's hdeg6'
  have hlt := (card_le_card hsubB).trans_lt (card_erase_lt_of_mem huB)
  omega

private lemma no_swap_of_min {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u a b : Point} (huB : u ∈ BSet L N) {γ : Fin 6} (huF : γ ∈ FreeN v₀ c w N u)
    (hab : ({a, b} : Block) ∈ ExtraN v₀ w N γ) (hba : b ≠ a)
    (huaE : ({u, a} : Block) ∈ ERem L N) : b ∈ H5Set L v₀ w N := by
  have hbM : b ∈ MVerts v₀ w N γ := mem_MVerts.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
  have hbV11 : b ∈ V11 v₀ := (mem_sdiff.mp (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ hbM)).2).1
  have hbC1 : 1 ≤ CExtra v₀ w N b := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, hbM⟩⟩
  refine mem_filter.mpr ⟨hbV11, ?_, hbC1⟩
  by_contra hlt5
  -- Swap {a, b} in N γ for {u, a}!
  let N' : Fin 6 → Space := fun i => if i = γ then insert {u, a} ((N i).erase {a, b}) else N i
  have habN : ({a, b} : Block) ∈ N γ := (mem_erase.mp hab).2
  have hab_ne_star : ({a, b} : Block) ≠ {v₀, w γ} := (mem_erase.mp hab).1
  have huaP := (mem_sdiff.mp huaE).1; have huaNot := (mem_sdiff.mp huaE).2
  have huF' := (mem_filter.mp huF).2
  have haM : a ∈ MVerts v₀ w N γ := mem_MVerts.mpr ⟨{a, b}, hab, mem_insert_self _ _⟩
  have haAv := MVerts_sub_Avail0 hN hstar γ haM
  have hua_ne_ab : ({u, a} : Block) ≠ {a, b} := fun h => huaNot (h ▸ mem_biUnion.mpr ⟨γ, mem_univ _, habN⟩)
  have hu_ne_a : u ≠ a := fun h => huF'.2 (h ▸ haM)
  have hu_ne_b : u ≠ b := fun h => huF'.2 (h ▸ hbM)
  have hN'c : Compatible L c N' := by
    refine Compatible.mk ?_ ?_ ?_ ?_
    · intro i e he; dsimp only [N'] at he; split_ifs at he with hi
      · rcases mem_insert.mp he with rfl | he'; exact huaP; exact (Compatible.pairs hN) i (mem_erase.mp he').2
      · exact (Compatible.pairs hN) i he
    · intro i e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hi
      · subst hi
        have hdisj_ua : ∀ f ∈ (N i).erase {a, b}, Disjoint ({u, a} : Block) f := fun f hf =>
          disjoint_left.mpr fun x hxu hxf => by
            have hf_ne_ab := (mem_erase.mp hf).1; have hfN := (mem_erase.mp hf).2
            simp only [mem_insert, mem_singleton] at hxu
            rcases hxu with rfl | rfl
            · by_cases hfs : f = {v₀, w i}
              · rw [hfs, mem_insert, mem_singleton] at hxf
                rcases hxf with rfl | rfl
                · exact (mem_erase.mp (mem_sdiff.mp (mem_erase.mp huF'.1).2).1).1 rfl
                · exact (mem_erase.mp huF'.1).1 rfl
              · exact huF'.2 (mem_MVerts.mpr ⟨f, mem_erase.mpr ⟨hfs, hfN⟩, hxf⟩)
            · exact disjoint_left.mp ((Compatible.matching hN) i _ habN f hfN hf_ne_ab.symm) (mem_insert_self _ _) hxf
        rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
        · exact absurd (h1e.trans h2e.symm) hne
        · rw [h1e]; exact hdisj_ua e₂ h2'
        · rw [h2e]; exact (hdisj_ua e₁ h1').symm
        · exact (Compatible.matching hN) i e₁ (mem_erase.mp h1').2 e₂ (mem_erase.mp h2').2 hne
      · exact (Compatible.matching hN) i e₁ h1 e₂ h2 hne
    · intro A e he; dsimp only [N'] at he; split_ifs at he with hi
      · rcases mem_insert.mp he with rfl | he'
        · exact disjoint_left.mpr fun x hxA hxe => by
            simp only [mem_insert, mem_singleton] at hxe; rcases hxe with rfl | rfl
            · exact (mem_sdiff.mp (mem_erase.mp huF'.1).2).2 (mem_SCol6.mpr ⟨A, hi, hxA⟩)
            · exact (mem_sdiff.mp (mem_erase.mp haAv).2).2 (mem_SCol6.mpr ⟨A, hi, hxA⟩)
        · exact (Compatible.avoids hN) A e (mem_erase.mp he').2
      · exact (Compatible.avoids hN) A e he
    · intro i j hij; rw [disjoint_left]; intro e h1 h2; dsimp only [N'] at h1 h2
      by_cases hi : i = γ <;> by_cases hj : j = γ
      · exact hij (hi.trans hj.symm)
      · subst hi; rw [if_pos rfl] at h1; rw [if_neg hj] at h2
        rcases mem_insert.mp h1 with rfl | h1'
        · exact huaNot (mem_biUnion.mpr ⟨j, mem_univ _, h2⟩)
        · exact disjoint_left.mp ((Compatible.unique hN) i j hij) (mem_erase.mp h1').2 h2
      · subst hj; rw [if_neg hi] at h1; rw [if_pos rfl] at h2
        rcases mem_insert.mp h2 with rfl | h2'
        · exact huaNot (mem_biUnion.mpr ⟨i, mem_univ _, h1⟩)
        · exact disjoint_left.mp ((Compatible.unique hN) i j hij) h1 (mem_erase.mp h2').2
      · rw [if_neg hi] at h1; rw [if_neg hj] at h2
        exact disjoint_left.mp ((Compatible.unique hN) i j hij) h1 h2
  have hN's : ∀ i, ({v₀, w i} : Block) ∈ N' i := fun i => by
    dsimp only [N']; split_ifs with hi
    · subst hi; exact mem_insert_of_mem (mem_erase.mpr ⟨hab_ne_star.symm, hstar i⟩)
    · exact hstar i
  have hAbs' : Absorbed N' = insert {u, a} ((Absorbed N).erase {a, b}) := by
    ext e; simp only [Absorbed, N', mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨i, hi⟩; by_cases h : i = γ
      · subst h; rw [if_pos rfl] at hi; rcases mem_insert.mp hi with rfl | hi'
        · exact Or.inl rfl
        · exact Or.inr ⟨(mem_erase.mp hi').1, i, (mem_erase.mp hi').2⟩
      · rw [if_neg h] at hi
        exact Or.inr ⟨fun heq => disjoint_left.mp ((Compatible.unique hN) i γ h) hi (heq ▸ habN), i, hi⟩
    · rintro (rfl | ⟨hne, i, hi⟩)
      · exact ⟨γ, by rw [if_pos rfl]; exact mem_insert_self _ _⟩
      · by_cases h : i = γ
        · subst h; exact ⟨i, by rw [if_pos rfl]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hi⟩)⟩
        · exact ⟨i, by rw [if_neg h]; exact hi⟩
  have hERem' : ERem L N' = insert {a, b} ((ERem L N).erase {u, a}) := by
    have habP : ({a, b} : Block) ∈ PSet L := (Compatible.pairs hN) γ habN
    ext e; simp only [ERem, hAbs', mem_sdiff, mem_insert, mem_erase, not_or]
    constructor
    · rintro ⟨heP, hne_ua, hnot_er⟩
      by_cases heab : e = {a, b}
      · exact Or.inl heab
      · exact Or.inr ⟨hne_ua, heP, fun hm => hnot_er ⟨heab, hm⟩⟩
    · rintro (rfl | ⟨hne_ua, heP, hnot⟩)
      · exact ⟨habP, hua_ne_ab.symm, fun h => h.1 rfl⟩
      · exact ⟨heP, hne_ua, fun h => hnot h.2⟩
  have habNot_E : ({a, b} : Block) ∉ (ERem L N).erase {u, a} := fun hm =>
    (mem_sdiff.mp (mem_erase.mp hm).2).2 (mem_biUnion.mpr ⟨γ, mem_univ _, habN⟩)
  have hdeg' : ∀ x : Point, deg (ERem L N') x =
      if x = u then deg (ERem L N) u - 1
      else if x = b then deg (ERem L N) b + 1
      else deg (ERem L N) x := by
    intro x
    have hfilt : (ERem L N').filter (fun e => x ∈ e) =
        (if x ∈ ({a, b} : Block) then insert {a, b} else id) (((ERem L N).filter fun e => x ∈ e).erase {u, a}) := by
      ext e; rw [hERem']
      by_cases hxab : x ∈ ({a, b} : Block)
      · rw [if_pos hxab]; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, heE⟩, hxe⟩; exact Or.inl rfl; exact Or.inr ⟨hne, heE, hxe⟩
        · rintro (rfl | ⟨hne, heE, hxe⟩); exact ⟨Or.inl rfl, hxab⟩; exact ⟨Or.inr ⟨hne, heE⟩, hxe⟩
      · rw [if_neg hxab]; simp only [id, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, heE⟩, hxe⟩; exact absurd hxe hxab; exact ⟨hne, heE, hxe⟩
        · rintro ⟨hne, heE, hxe⟩; exact ⟨Or.inr ⟨hne, heE⟩, hxe⟩
    rw [deg, hfilt]
    by_cases hxu : x = u
    · subst hxu; rw [if_pos rfl, if_neg (by simp [hu_ne_a, hu_ne_b])]
      dsimp only [id]
      have hm : ({x, a} : Block) ∈ (ERem L N).filter (fun e => x ∈ e) := mem_filter.mpr ⟨huaE, mem_insert_self _ _⟩
      rw [card_erase_of_mem hm]
    · rw [if_neg hxu]; by_cases hxb : x = b
      · subst hxb; rw [if_pos rfl, if_pos (mem_insert_of_mem (mem_singleton_self _))]
        have hnot1 : ({a, x} : Block) ∉ ((ERem L N).filter fun e => x ∈ e).erase {u, a} := fun hm =>
          habNot_E (mem_erase.mpr ⟨(mem_erase.mp hm).1, (mem_filter.mp (mem_erase.mp hm).2).1⟩)
        have hnot2 : ({u, a} : Block) ∉ (ERem L N).filter (fun e => x ∈ e) := fun hm => by
          have hbm := (mem_filter.mp hm).2; simp only [mem_insert, mem_singleton] at hbm
          rcases hbm with h | h; exact hu_ne_b h.symm; exact hba h
        rw [card_insert_of_notMem hnot1, erase_eq_of_notMem hnot2]
      · rw [if_neg hxb]; by_cases hxa : x = a
        · subst hxa; rw [if_pos (mem_insert_self _ _)]
          have hnot1 : ({x, b} : Block) ∉ ((ERem L N).filter fun e => x ∈ e).erase {u, x} := fun hm =>
            habNot_E (mem_erase.mpr ⟨(mem_erase.mp hm).1, (mem_filter.mp (mem_erase.mp hm).2).1⟩)
          have hm2 : ({u, x} : Block) ∈ (ERem L N).filter (fun e => x ∈ e) :=
            mem_filter.mpr ⟨huaE, mem_insert_of_mem (mem_singleton_self _)⟩
          rw [card_insert_of_notMem hnot1, card_erase_of_mem hm2]
          have hpos : 1 ≤ ((ERem L N).filter fun e => x ∈ e).card := card_pos.mpr ⟨{u, x}, hm2⟩
          change ((ERem L N).filter fun e => x ∈ e).card - 1 + 1 = ((ERem L N).filter fun e => x ∈ e).card; omega
        · rw [if_neg (by simp [hxa, hxb])]; dsimp only [id]
          have hnot2 : ({u, a} : Block) ∉ (ERem L N).filter (fun e => x ∈ e) := fun hm => by
            have hxm := (mem_filter.mp hm).2; simp only [mem_insert, mem_singleton] at hxm
            rcases hxm with h | h; exact hxu h; exact hxa h
          rw [erase_eq_of_notMem hnot2]
  have hdeg6' : ∀ x, deg (ERem L N') x ≤ 6 := fun x => by
    rw [hdeg' x]; split_ifs with h1 h2
    · have := hdeg6 u; omega
    · omega
    · exact hdeg6 x
  have hsubB : BSet L N' ⊆ (BSet L N).erase u := by
    intro x hx; have hx6 := (mem_filter.mp hx).2; rw [hdeg' x] at hx6
    split_ifs at hx6 with h1 h2
    · have := (mem_filter.mp huB).2; omega
    · omega
    · exact mem_erase.mpr ⟨h1, mem_filter.mpr ⟨mem_univ _, hx6⟩⟩
  have hle := hmin N' hN'c hN's hdeg6'
  have hlt := (card_le_card hsubB).trans_lt (card_erase_lt_of_mem huB)
  omega

-- Bijection lemma for a single u ∈ B and for a pair u ≠ z ∈ B!
private lemma bijection_one_of_min {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u : Point} (huB : u ∈ BSet L N) {γ : Fin 6} (huF : γ ∈ FreeN v₀ c w N u) :
    (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u |>.filter fun a => ({u, a} : Block) ∈ ERem L N).card ≤
      (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := by
  let S := (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).filter fun a => ({u, a} : Block) ∈ ERem L N
  have hmemM : ∀ a ∈ S, a ∈ MVerts v₀ w N γ := fun a ha => by
    by_contra hnotM
    have haAv := (mem_erase.mp (mem_filter.mp ha).1).2
    have haF : γ ∈ FreeN v₀ c w N a := mem_filter.mpr ⟨mem_univ _, haAv, hnotM⟩
    exact no_add_of_min hN hstar hdeg6 hmin huB (mem_filter.mp ha).2 huF haF
  let f : Point → Point := fun a => if h : a ∈ MVerts v₀ w N γ then (MVerts_partner hN h).choose else a
  have hf_map : ∀ a ∈ S, f a ∈ H5Set L v₀ w N ∩ MVerts v₀ w N γ := by
    intro a ha
    have haM := hmemM a ha
    dsimp only [f]; rw [dif_pos haM]
    have hsp := (MVerts_partner hN haM).choose_spec
    exact mem_inter.mpr ⟨no_swap_of_min hN hstar hdeg6 hmin huB huF hsp.2 hsp.1 (mem_filter.mp ha).2,
      mem_MVerts.mpr ⟨{a, _}, hsp.2, mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have hf_inj : Set.InjOn f ↑S := by
    intro a₁ h1 a₂ h2 heq
    have ha1M := hmemM a₁ (Finset.mem_coe.mp h1); have ha2M := hmemM a₂ (Finset.mem_coe.mp h2)
    dsimp only [f] at heq; rw [dif_pos ha1M, dif_pos ha2M] at heq
    set b := (MVerts_partner hN ha1M).choose
    have hsp1 := (MVerts_partner hN ha1M).choose_spec
    have hsp2 := (MVerts_partner hN ha2M).choose_spec
    have h1' : ({b, a₁} : Block) ∈ ExtraN v₀ w N γ := by rw [pair_comm]; exact hsp1.2
    have h2' : ({b, a₂} : Block) ∈ ExtraN v₀ w N γ := by rw [pair_comm, heq]; exact hsp2.2
    exact MVerts_partner_unique hN h1' h2' hsp1.1.symm
  have hsub : S.image f ⊆ H5Set L v₀ w N ∩ MVerts v₀ w N γ := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy; exact hf_map a ha
  calc S.card = (S.image f).card := (card_image_of_injOn hf_inj).symm
    _ ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := card_le_card hsub

private lemma bijection_pair_of_min {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u z : Point} (huB : u ∈ BSet L N) (hzB : z ∈ BSet L N)
    {γ : Fin 6} (huF : γ ∈ FreeN v₀ c w N u) (hzF : γ ∈ FreeN v₀ c w N z) :
    (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z).filter
        fun a => ({u, a} : Block) ∈ ERem L N ∨ ({z, a} : Block) ∈ ERem L N).card ≤
      (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := by
  let S := ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z).filter
      fun a => ({u, a} : Block) ∈ ERem L N ∨ ({z, a} : Block) ∈ ERem L N
  have hmemM : ∀ a ∈ S, a ∈ MVerts v₀ w N γ := fun a ha => by
    by_contra hnotM
    have haAv := (mem_erase.mp (mem_erase.mp (mem_filter.mp ha).1).2).2
    have haF : γ ∈ FreeN v₀ c w N a := mem_filter.mpr ⟨mem_univ _, haAv, hnotM⟩
    rcases (mem_filter.mp ha).2 with h | h
    · exact no_add_of_min hN hstar hdeg6 hmin huB h huF haF
    · exact no_add_of_min hN hstar hdeg6 hmin hzB h hzF haF
  let f : Point → Point := fun a => if h : a ∈ MVerts v₀ w N γ then (MVerts_partner hN h).choose else a
  have hf_map : ∀ a ∈ S, f a ∈ H5Set L v₀ w N ∩ MVerts v₀ w N γ := by
    intro a ha
    have haM := hmemM a ha
    dsimp only [f]; rw [dif_pos haM]
    have hsp := (MVerts_partner hN haM).choose_spec
    refine mem_inter.mpr ⟨?_, mem_MVerts.mpr ⟨{a, _}, hsp.2, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    rcases (mem_filter.mp ha).2 with h | h
    · exact no_swap_of_min hN hstar hdeg6 hmin huB huF hsp.2 hsp.1 h
    · exact no_swap_of_min hN hstar hdeg6 hmin hzB hzF hsp.2 hsp.1 h
  have hf_inj : Set.InjOn f ↑S := by
    intro a₁ h1 a₂ h2 heq
    have ha1M := hmemM a₁ (Finset.mem_coe.mp h1); have ha2M := hmemM a₂ (Finset.mem_coe.mp h2)
    dsimp only [f] at heq; rw [dif_pos ha1M, dif_pos ha2M] at heq
    set b := (MVerts_partner hN ha1M).choose
    have hsp1 := (MVerts_partner hN ha1M).choose_spec
    have hsp2 := (MVerts_partner hN ha2M).choose_spec
    have h1' : ({b, a₁} : Block) ∈ ExtraN v₀ w N γ := by rw [pair_comm]; exact hsp1.2
    have h2' : ({b, a₂} : Block) ∈ ExtraN v₀ w N γ := by rw [pair_comm, heq]; exact hsp2.2
    exact MVerts_partner_unique hN h1' h2' hsp1.1.symm
  have hsub : S.image f ⊆ H5Set L v₀ w N ∩ MVerts v₀ w N γ := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy; exact hf_map a ha
  calc S.card = (S.image f).card := (card_image_of_injOn hf_inj).symm
    _ ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := card_le_card hsub


/- Part 3B Step B Kills (Part 1): BSet/H5 properties, kill_triangle, kill_case_B1, kill_case_B2 -/

private lemma v0_not_in_BSet {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ) :
    v₀ ∉ BSet L N := by
  intro hm
  have h6 : deg (ERem L N) v₀ = 6 := (mem_filter.mp hm).2
  have hsub : Absorbed N ⊆ PSet L := biUnion_subset.mpr fun i _ => (Compatible.pairs hN) i
  have hsp := deg_sdiff_add_absorbed hsub v₀
  have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v₀
  have h6a : 6 ≤ deg (Absorbed N) v₀ := by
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
  change deg (ERem L N) v₀ + deg (Absorbed N) v₀ = deg (PSet L) v₀ at hsp
  omega

private lemma BSet_and_H5_props {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    (BSet L N ⊆ R₁ ∪ R₂) ∧ (H5Set L v₀ w N ⊆ R₁ ∪ R₂) ∧
    (∀ v ∈ BSet L N, (v ∈ R₁ → CExtra v₀ w N v = 2 ∧ (FreeN v₀ c w N v).card = 2) ∧
                     (v ∈ R₂ → v ∈ univ.image w → CExtra v₀ w N v = 0 ∧ (FreeN v₀ c w N v).card = 3 ∧ v ∉ H5Set L v₀ w N) ∧
                     (v ∈ R₂ → v ∉ univ.image w → CExtra v₀ w N v = 1 ∧ (FreeN v₀ c w N v).card = 3)) ∧
    (∀ v ∈ H5Set L v₀ w N, (v ∈ R₁ → CExtra v₀ w N v ≤ 3) ∧
                           (v ∈ R₂ → v ∈ univ.image w → CExtra v₀ w N v ≤ 1) ∧
                           (v ∈ R₂ → v ∉ univ.image w → CExtra v₀ w N v ≤ 2)) := by
  intro R₁ R₂
  have hNsub : Absorbed N ⊆ PSet L := biUnion_subset.mpr fun i _ => (Compatible.pairs hN) i
  have hdeg_eq : ∀ v ∈ V11 v₀, deg (ERem L N) v + (if v ∈ univ.image w then 1 else 0) + CExtra v₀ w N v + 2 * deg (TSet L) v = 11 := by
    intro v hv
    have hsp := deg_sdiff_add_absorbed hNsub v
    have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
    have habs := deg_absorbed_eq_star_add_CExtra hw_inj hw_av hN hstar hv
    change deg (ERem L N) v + deg (Absorbed N) v = deg (PSet L) v at hsp
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv0 : v ≠ v₀ := fun h => v0_not_in_BSet hsize hlin hcov hmax hw_inj hw_av hN hstar (h ▸ hv)
    have hvV11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv0, mem_univ v⟩
    have h6 : deg (ERem L N) v = 6 := (mem_filter.mp hv).2
    have h1 := hsupp11 v hvV11; have heq := hdeg_eq v hvV11
    by_cases hd1 : deg (TSet L) v = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hvV11, hd1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvV11, by omega⟩)
  · intro v hv
    have hvV11 : v ∈ V11 v₀ := (mem_filter.mp hv).1
    have h5 : 5 ≤ deg (ERem L N) v := (mem_filter.mp hv).2.1
    have hc1 : 1 ≤ CExtra v₀ w N v := (mem_filter.mp hv).2.2
    have h1 := hsupp11 v hvV11; have heq := hdeg_eq v hvV11
    by_cases hd1 : deg (TSet L) v = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hvV11, hd1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvV11, by omega⟩)
  · intro v hv
    have hv0 : v ≠ v₀ := fun h => v0_not_in_BSet hsize hlin hcov hmax hw_inj hw_av hN hstar (h ▸ hv)
    have hvV11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv0, mem_univ v⟩
    have h6 : deg (ERem L N) v = 6 := (mem_filter.mp hv).2
    have heq := hdeg_eq v hvV11
    have hF := FreeN_card hc hw_inj hw_av hN hstar hvV11
    refine ⟨fun h1 => ?_, fun h2 hw => ?_, fun h2 hnw => ?_⟩
    · have hw := hR1_sub h1; have hd1 := (mem_filter.mp h1).2
      rw [if_pos hw, hd1] at heq hF; omega
    · have hd2 := (mem_filter.mp h2).2; rw [if_pos hw, hd2] at heq hF
      refine ⟨by omega, by omega, fun hm => by have := (mem_filter.mp hm).2.2; omega⟩
    · have hd2 := (mem_filter.mp h2).2; rw [if_neg hnw, hd2] at heq hF; omega
  · intro v hv
    have hvV11 : v ∈ V11 v₀ := (mem_filter.mp hv).1
    have h5 : 5 ≤ deg (ERem L N) v := (mem_filter.mp hv).2.1
    have heq := hdeg_eq v hvV11
    refine ⟨fun h1 => ?_, fun h2 hw => ?_, fun h2 hnw => ?_⟩
    · have hw := hR1_sub h1; have hd1 := (mem_filter.mp h1).2; rw [if_pos hw, hd1] at heq; omega
    · have hd2 := (mem_filter.mp h2).2; rw [if_pos hw, hd2] at heq; omega
    · have hd2 := (mem_filter.mp h2).2; rw [if_neg hnw, hd2] at heq; omega

-- 1. KILL TRIANGLE IN B (|K| = 3)!
private lemma kill_triangle {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {x y z : Point} (hxB : x ∈ BSet L N) (hyB : y ∈ BSet L N) (hzB : z ∈ BSet L N)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hExy : ({x, y} : Block) ∈ ERem L N) (hEyz : ({y, z} : Block) ∈ ERem L N) (hExz : ({x, z} : Block) ∈ ERem L N) :
    False := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  -- FreeN x, FreeN y, FreeN z are pairwise disjoint subsets of Fin 6 of size ≥ 2!
  have hd_xy : Disjoint (FreeN v₀ c w N x) (FreeN v₀ c w N y) := disjoint_left.mpr fun γ hx hy =>
    no_add_of_min hN hstar hdeg6 hmin hxB hExy hx hy
  have hd_xz : Disjoint (FreeN v₀ c w N x) (FreeN v₀ c w N z) := disjoint_left.mpr fun γ hx hz =>
    no_add_of_min hN hstar hdeg6 hmin hxB hExz hx hz
  have hd_yz : Disjoint (FreeN v₀ c w N y) (FreeN v₀ c w N z) := disjoint_left.mpr fun γ hy hz =>
    no_add_of_min hN hstar hdeg6 hmin hyB hEyz hy hz
  have hF_ge2 : ∀ u ∈ BSet L N, (u ∈ R₁ → (FreeN v₀ c w N u).card = 2) ∧ (u ∈ R₂ → (FreeN v₀ c w N u).card = 3) := fun u hu => by
    refine ⟨fun h1 => (hB_p u hu).1 h1 |>.2, fun h2 => ?_⟩
    by_cases hw : u ∈ univ.image w
    · exact ((hB_p u hu).2.1 h2 hw).2.1
    · exact ((hB_p u hu).2.2 h2 hw).2
  have hF_card_ge2 : ∀ u ∈ BSet L N, 2 ≤ (FreeN v₀ c w N u).card := fun u hu => by
    rcases mem_union.mp (hB_sub hu) with h1 | h2
    · rw [(hF_ge2 u hu).1 h1]
    · rw [(hF_ge2 u hu).2 h2]; omega
  have hunion_le6 : (FreeN v₀ c w N x ∪ (FreeN v₀ c w N y ∪ FreeN v₀ c w N z)).card ≤ 6 :=
    (card_le_card (subset_univ _)).trans (by simp)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_xy, hd_xz⟩), card_union_of_disjoint hd_yz] at hunion_le6
  have hFx2 : (FreeN v₀ c w N x).card = 2 := by have := hF_card_ge2 x hxB; have := hF_card_ge2 y hyB; have := hF_card_ge2 z hzB; omega
  have hFy2 : (FreeN v₀ c w N y).card = 2 := by have := hF_card_ge2 x hxB; have := hF_card_ge2 y hyB; have := hF_card_ge2 z hzB; omega
  have hFz2 : (FreeN v₀ c w N z).card = 2 := by have := hF_card_ge2 x hxB; have := hF_card_ge2 y hyB; have := hF_card_ge2 z hzB; omega
  have hxR1 : x ∈ R₁ := (mem_union.mp (hB_sub hxB)).resolve_right (fun h2 => by have := (hF_ge2 x hxB).2 h2; omega)
  have hyR1 : y ∈ R₁ := (mem_union.mp (hB_sub hyB)).resolve_right (fun h2 => by have := (hF_ge2 y hyB).2 h2; omega)
  have hzR1 : z ∈ R₁ := (mem_union.mp (hB_sub hzB)).resolve_right (fun h2 => by have := (hF_ge2 z hzB).2 h2; omega)
  have hR1_eq : R₁ = {x, y, z} := (eq_of_subset_of_card_le
    (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl; exact hxR1; exact hyR1; exact hzR1)
    (by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]; exact hrb.1)).symm
  have hr1_3 : R₁.card = 3 := by rw [hR1_eq, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hr2_le1 : R₂.card ≤ 1 := hrb.2.1 hr1_3
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hR2_in_w : R₂ ⊆ univ.image w := by
    by_contra hnot; have hne : (R₂ \ univ.image w).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; exact hnot (sdiff_eq_empty_iff_subset.mp he)
    have h5 := hU2_bound hne
    change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at h5
    have hle4 : ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card ≤ 4 :=
      (card_filter_le _ _).trans (by rw [card_union_of_disjoint hR12_disj]; omega)
    omega
  -- Partition of Fin 6: FreeN x ∪ FreeN y ∪ FreeN z = univ!
  have hpart_univ : FreeN v₀ c w N x ∪ (FreeN v₀ c w N y ∪ FreeN v₀ c w N z) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_xy, hd_xz⟩), card_union_of_disjoint hd_yz,
          hFx2, hFy2, hFz2, card_univ, Fintype.card_fin])
  -- Every extra edge incident to {x, y, z} has its other endpoint in H5Set \ {x, y, z} ⊆ R₂ (≤ 1 incidence)!
  let S_xyz := (univ.filter fun γ : Fin 6 => x ∈ MVerts v₀ w N γ).image (fun γ => (γ, x)) ∪
               ((univ.filter fun γ : Fin 6 => y ∈ MVerts v₀ w N γ).image (fun γ => (γ, y)) ∪
                (univ.filter fun γ : Fin 6 => z ∈ MVerts v₀ w N γ).image (fun γ => (γ, z)))
  have hS6 : S_xyz.card = 6 := by
    have hd1 : Disjoint ((univ.filter fun γ => x ∈ MVerts v₀ w N γ).image fun γ => (γ, x))
        (((univ.filter fun γ => y ∈ MVerts v₀ w N γ).image fun γ => (γ, y)) ∪
         ((univ.filter fun γ => z ∈ MVerts v₀ w N γ).image fun γ => (γ, z))) :=
      disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨γ1, _, rfl⟩ := mem_image.mp h1
        rcases mem_union.mp h2 with h | h <;> (obtain ⟨γ2, _, heq⟩ := mem_image.mp h; have := congrArg Prod.snd heq; first | exact hxy this.symm | exact hxz this.symm)
    have hd2 : Disjoint ((univ.filter fun γ => y ∈ MVerts v₀ w N γ).image fun γ => (γ, y))
        ((univ.filter fun γ => z ∈ MVerts v₀ w N γ).image fun γ => (γ, z)) :=
      disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨γ1, _, rfl⟩ := mem_image.mp h1; obtain ⟨γ2, _, heq⟩ := mem_image.mp h2
        exact hyz (congrArg Prod.snd heq).symm
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2,
        card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    have hxC := ((hB_p x hxB).1 hxR1).1; have hyC := ((hB_p y hyB).1 hyR1).1; have hzC := ((hB_p z hzB).1 hzR1).1
    change CExtra v₀ w N x + (CExtra v₀ w N y + CExtra v₀ w N z) = 6; omega
  -- Map (γ, v) ∈ S_xyz to (γ, partner(v)) ∈ Σ_{γ} (R₂ ∩ H5Set ∩ MVerts γ)!
  let T_out := (univ : Finset (Fin 6)).biUnion fun γ => (R₂ ∩ (H5Set L v₀ w N ∩ MVerts v₀ w N γ)).image fun a => (γ, a)
  have hT_le1 : T_out.card ≤ 1 := by
    have hpd : Set.PairwiseDisjoint (↑(univ : Finset (Fin 6)) : Set (Fin 6))
        (fun γ => (R₂ ∩ (H5Set L v₀ w N ∩ MVerts v₀ w N γ)).image fun a => (γ, a)) := fun γ₁ _ γ₂ _ hne =>
      disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨a1, _, rfl⟩ := mem_image.mp h1; obtain ⟨a2, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [card_biUnion hpd]
    have heq1 : ∑ γ : Fin 6, ((R₂ ∩ (H5Set L v₀ w N ∩ MVerts v₀ w N γ)).image fun a => (γ, a)).card =
        ∑ v ∈ R₂ ∩ H5Set L v₀ w N, CExtra v₀ w N v := by
      have himg : ∀ γ : Fin 6, ((R₂ ∩ (H5Set L v₀ w N ∩ MVerts v₀ w N γ)).image fun a => (γ, a)).card =
          (R₂ ∩ H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := fun γ => by
        rw [card_image_of_injective _ (fun a b h => congrArg Prod.snd h), inter_assoc]
      simp_rw [himg]
      have h1 : ∀ γ : Fin 6, (R₂ ∩ H5Set L v₀ w N ∩ MVerts v₀ w N γ).card =
          ∑ v ∈ R₂ ∩ H5Set L v₀ w N, if v ∈ MVerts v₀ w N γ then 1 else 0 := fun γ => by
        rw [← sum_filter]; have : (R₂ ∩ H5Set L v₀ w N).filter (fun v => v ∈ MVerts v₀ w N γ) = R₂ ∩ H5Set L v₀ w N ∩ MVerts v₀ w N γ := by ext v; simp only [mem_filter, mem_inter]
        rw [this, card_eq_sum_ones]
      have h2 : ∀ v ∈ R₂ ∩ H5Set L v₀ w N, CExtra v₀ w N v = ∑ γ : Fin 6, if v ∈ MVerts v₀ w N γ then 1 else 0 := fun v _ => by
        rw [CExtra, card_eq_sum_ones, sum_filter]
      calc ∑ γ : Fin 6, (R₂ ∩ H5Set L v₀ w N ∩ MVerts v₀ w N γ).card
          = ∑ γ : Fin 6, ∑ v ∈ R₂ ∩ H5Set L v₀ w N, if v ∈ MVerts v₀ w N γ then 1 else 0 := sum_congr rfl fun γ _ => h1 γ
        _ = ∑ v ∈ R₂ ∩ H5Set L v₀ w N, ∑ γ : Fin 6, if v ∈ MVerts v₀ w N γ then 1 else 0 := sum_comm
        _ = ∑ v ∈ R₂ ∩ H5Set L v₀ w N, CExtra v₀ w N v := sum_congr rfl fun v hv => (h2 v hv).symm
    rw [heq1]
    calc ∑ v ∈ R₂ ∩ H5Set L v₀ w N, CExtra v₀ w N v
        ≤ ∑ _v ∈ R₂ ∩ H5Set L v₀ w N, 1 := sum_le_sum fun v hv =>
            (hH5_p v (mem_inter.mp hv).2).2.1 (mem_inter.mp hv).1 (hR2_in_w (mem_inter.mp hv).1)
      _ = (R₂ ∩ H5Set L v₀ w N).card := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ R₂.card := card_le_card inter_subset_left
      _ ≤ 1 := hr2_le1
  -- Inject S_xyz into T_out via (γ, v) ↦ (γ, partner(γ, v))!
  let mapP : Fin 6 × Point → Fin 6 × Point := fun p =>
    if h : p.2 ∈ MVerts v₀ w N p.1 then (p.1, (MVerts_partner hN h).choose) else p
  have hmem_S : ∀ p ∈ S_xyz, p.2 ∈ MVerts v₀ w N p.1 ∧ (p.2 = x ∨ p.2 = y ∨ p.2 = z) := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp h; exact ⟨(mem_filter.mp hγ).2, Or.inl rfl⟩
    · rcases mem_union.mp h with h | h
      · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp h; exact ⟨(mem_filter.mp hγ).2, Or.inr (Or.inl rfl)⟩
      · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp h; exact ⟨(mem_filter.mp hγ).2, Or.inr (Or.inr rfl)⟩
  have hmap_sub : S_xyz.image mapP ⊆ T_out := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hpM, hpxyz⟩ := hmem_S p hp
    dsimp only [mapP]; rw [dif_pos hpM]
    set a := (MVerts_partner hN hpM).choose
    have hsp := (MVerts_partner hN hpM).choose_spec
    have haM : a ∈ MVerts v₀ w N p.1 := mem_MVerts.mpr ⟨{p.2, a}, hsp.2, mem_insert_of_mem (mem_singleton_self _)⟩
    -- Since p.2 ∈ MVerts p.1, p.1 ∉ FreeN p.2, so by hpart_univ, p.1 ∈ FreeN u for another u ∈ {x, y, z}!
    have ha_not_xyz : a ∉ ({x, y, z} : Block) := by
      intro hm; simp only [mem_insert, mem_singleton] at hm
      have heAbs : ({p.2, a} : Block) ∈ Absorbed N := mem_biUnion.mpr ⟨p.1, mem_univ _, (mem_erase.mp hsp.2).2⟩
      rcases hpxyz with h1 | h1 | h1 <;> rcases hm with h2 | h2 | h2
      · exact hsp.1 (h2.trans h1.symm)
      · rw [h1, h2] at heAbs; exact (mem_sdiff.mp hExy).2 heAbs
      · rw [h1, h2] at heAbs; exact (mem_sdiff.mp hExz).2 heAbs
      · rw [h1, h2, pair_comm] at heAbs; exact (mem_sdiff.mp hExy).2 heAbs
      · exact hsp.1 (h2.trans h1.symm)
      · rw [h1, h2] at heAbs; exact (mem_sdiff.mp hEyz).2 heAbs
      · rw [h1, h2, pair_comm] at heAbs; exact (mem_sdiff.mp hExz).2 heAbs
      · rw [h1, h2, pair_comm] at heAbs; exact (mem_sdiff.mp hEyz).2 heAbs
      · exact hsp.1 (h2.trans h1.symm)
    have haH5 : a ∈ H5Set L v₀ w N := by
      have hp1_in : p.1 ∈ FreeN v₀ c w N x ∪ (FreeN v₀ c w N y ∪ FreeN v₀ c w N z) := hpart_univ.symm ▸ mem_univ _
      rcases hpxyz with h1 | h1 | h1
      · rcases mem_union.mp hp1_in with hFx | hFyz
        · exact absurd hpM (h1 ▸ (mem_filter.mp hFx).2.2)
        · rcases mem_union.mp hFyz with hFy | hFz
          · exact no_swap_of_min hN hstar hdeg6 hmin hyB hFy hsp.2 hsp.1 (by rw [h1, pair_comm]; exact hExy)
          · exact no_swap_of_min hN hstar hdeg6 hmin hzB hFz hsp.2 hsp.1 (by rw [h1, pair_comm]; exact hExz)
      · rcases mem_union.mp hp1_in with hFx | hFyz
        · exact no_swap_of_min hN hstar hdeg6 hmin hxB hFx hsp.2 hsp.1 (by rw [h1]; exact hExy)
        · rcases mem_union.mp hFyz with hFy | hFz
          · exact absurd hpM (h1 ▸ (mem_filter.mp hFy).2.2)
          · exact no_swap_of_min hN hstar hdeg6 hmin hzB hFz hsp.2 hsp.1 (by rw [h1, pair_comm]; exact hEyz)
      · rcases mem_union.mp hp1_in with hFx | hFyz
        · exact no_swap_of_min hN hstar hdeg6 hmin hxB hFx hsp.2 hsp.1 (by rw [h1]; exact hExz)
        · rcases mem_union.mp hFyz with hFy | hFz
          · exact no_swap_of_min hN hstar hdeg6 hmin hyB hFy hsp.2 hsp.1 (by rw [h1]; exact hEyz)
          · exact absurd hpM (h1 ▸ (mem_filter.mp hFz).2.2)
    have haR2 : a ∈ R₂ := (mem_union.mp (hH5_sub haH5)).resolve_left (fun h1 => ha_not_xyz (hR1_eq ▸ h1))
    exact mem_biUnion.mpr ⟨p.1, mem_univ _, mem_image.mpr ⟨a, mem_inter.mpr ⟨haR2, mem_inter.mpr ⟨haH5, haM⟩⟩, rfl⟩⟩
  have hmap_inj : Set.InjOn mapP ↑S_xyz := by
    intro p1 h1 p2 h2 heq
    have h1M := (hmem_S p1 (Finset.mem_coe.mp h1)).1; have h2M := (hmem_S p2 (Finset.mem_coe.mp h2)).1
    dsimp only [mapP] at heq; rw [dif_pos h1M, dif_pos h2M] at heq
    have hγeq : p1.1 = p2.1 := (Prod.mk.inj heq).1
    have haeq : (MVerts_partner hN h1M).choose = (MVerts_partner hN h2M).choose := (Prod.mk.inj heq).2
    set a := (MVerts_partner hN h1M).choose
    have hsp1 := (MVerts_partner hN h1M).choose_spec
    have hsp2 := (MVerts_partner hN h2M).choose_spec
    have he1 : ({a, p1.2} : Block) ∈ ExtraN v₀ w N p1.1 := by rw [pair_comm]; exact hsp1.2
    have he2 : ({a, p2.2} : Block) ∈ ExtraN v₀ w N p1.1 := by rw [pair_comm, hγeq, haeq]; exact hsp2.2
    exact Prod.ext hγeq (MVerts_partner_unique hN he1 he2 hsp1.1.symm)
  have h6le1 : 6 ≤ 1 := by
    calc 6 = S_xyz.card := hS6.symm
      _ = (S_xyz.image mapP).card := (card_image_of_injOn hmap_inj).symm
      _ ≤ T_out.card := card_le_card hmap_sub
      _ ≤ 1 := hT_le1
  omega


/- Part 3B Step B: Shared helpers + kill_case_B1 + kill_case_B2 -/

-- Helper 1: Decomposition of a non-edge in ERem L N on V11 v₀!
private lemma non_edge_decomp {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    {u v : Point} (huV : u ∈ V11 v₀) (hvV : v ∈ V11 v₀) (huv : u ≠ v)
    (hnotE : ({u, v} : Block) ∉ ERem L N) :
    (∃ t ∈ TSet L, ({u, v} : Block) ⊆ t) ∨ (∃ γ : Fin 6, ({u, v} : Block) ∈ ExtraN v₀ w N γ) := by
  by_cases hP : ({u, v} : Block) ∈ PSet L
  · right
    have hAbs : ({u, v} : Block) ∈ Absorbed N := by
      by_contra hnot; exact hnotE (mem_sdiff.mpr ⟨hP, hnot⟩)
    obtain ⟨γ, _, hγ⟩ := mem_biUnion.mp hAbs
    refine ⟨γ, mem_erase.mpr ⟨fun heq => ?_, hγ⟩⟩
    have hv0m : v₀ ∈ ({u, v} : Block) := heq ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at hv0m
    rcases hv0m with h | h
    · exact (mem_erase.mp huV).1 h.symm
    · exact (mem_erase.mp hvV).1 h.symm
  · left; by_contra hno; push Not at hno
    exact hP (pair_mem_of_not_in_triple hsize hlin hcov huv hno)

-- Helper 2: Set of triple-covered pairs inside R₁ ∪ R₂ and its slack-4 bound!
private def TPSet (L : Space) (v₀ : Point) : Space :=
  let R12 := ((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪ ((V11 v₀).filter fun v => deg (TSet L) v = 2)
  (R12.powersetCard 2).filter fun p => ∃ t ∈ TSet L, p ⊆ t

private lemma TPSet_card_bound {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    let U := V11 v₀ \ (R₁ ∪ R₂)
    2 * (TPSet L v₀).card + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤
      6 * (TSet L).card + U.card * (U.card - 1) := by
  intro R₁ R₂ U
  have hbase := triple_pairs_in_R12_le_slack4 hlin hmax hv₀ hsupp11
  suffices heq : (TPSet L v₀).card = ∑ t ∈ TSet L, (t ∩ (R₁ ∪ R₂)).card.choose 2 by
    rw [heq]; exact hbase
  have hbiU : TPSet L v₀ = (TSet L).biUnion fun t => (t ∩ (R₁ ∪ R₂)).powersetCard 2 := by
    ext p; simp only [TPSet, mem_filter, mem_powersetCard, mem_biUnion]
    constructor
    · rintro ⟨⟨hpR, hp2⟩, t, htT, hpt⟩
      exact ⟨t, htT, subset_inter hpt hpR, hp2⟩
    · rintro ⟨t, htT, hsub, hp2⟩
      exact ⟨⟨hsub.trans inter_subset_right, hp2⟩, t, htT, hsub.trans inter_subset_left⟩
  have hpd : Set.PairwiseDisjoint (↑(TSet L) : Set Block) (fun t => (t ∩ (R₁ ∪ R₂)).powersetCard 2) := by
    intro t₁ h1 t₂ h2 hne
    dsimp only [Function.onFun]
    rw [disjoint_left]; intro p hp1 hp2
    have h1' := mem_powersetCard.mp hp1; have h2' := mem_powersetCard.mp hp2
    have hsub : p ⊆ t₁ ∩ t₂ := subset_inter (h1'.1.trans inter_subset_left) (h2'.1.trans inter_subset_left)
    have hle := hlin t₁ (mem_filter.mp (Finset.mem_coe.mp h1)).1 t₂ (mem_filter.mp (Finset.mem_coe.mp h2)).1 hne
    have h2le : 2 ≤ (t₁ ∩ t₂).card := by rw [← h1'.2]; exact card_le_card hsub
    omega
  rw [hbiU, card_biUnion hpd]
  exact sum_congr rfl fun t _ => card_powersetCard 2 (t ∩ (R₁ ∪ R₂))

private lemma mem_TPSet {L : Space} {v₀ : Point} {a b : Point} (hab : a ≠ b)
    (ha : a ∈ ((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪ ((V11 v₀).filter fun v => deg (TSet L) v = 2))
    (hb : b ∈ ((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪ ((V11 v₀).filter fun v => deg (TSet L) v = 2)) :
    ({a, b} : Block) ∈ TPSet L v₀ ↔ ∃ t ∈ TSet L, ({a, b} : Block) ⊆ t := by
  simp only [TPSet, mem_filter, mem_powersetCard, card_pair hab, and_true]
  exact ⟨fun h => h.2, fun h => ⟨fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact ha; exact hb, h⟩⟩

-- Helper 3: BadERem L v₀ N u = vertices in (V11 v₀).erase u NOT adjacent to u in ERem L N!
private def BadERem (L : Space) (v₀ : Point) (N : Fin 6 → Space) (u : Point) : Block :=
  ((V11 v₀).erase u).filter fun a => ({u, a} : Block) ∉ ERem L N

private lemma BadERem_card_eq {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    {u : Point} (huV : u ∈ V11 v₀) :
    (BadERem L v₀ N u).card + deg (ERem L N) u = 10 + if u ∈ univ.image w then 0 else 1 := by
  have hu0 : u ≠ v₀ := (mem_erase.mp huV).1
  have hv0uP : ({v₀, u} : Block) ∈ PSet L := pair_mem_of_not_in_triple hsize hlin hcov hu0.symm fun t ht hsub => by
    have h2 := hv₀ t (mem_filter.mp ht).1 (hsub (mem_insert_self _ _))
    have h3 := triple_card_eq3 hmax ht; omega
  have hv0uE : ({v₀, u} : Block) ∈ ERem L N ↔ u ∉ univ.image w := by
    rw [ERem, mem_sdiff]; constructor
    · rintro ⟨_, hnot⟩ hm; obtain ⟨γ, _, rfl⟩ := mem_image.mp hm
      exact hnot (mem_biUnion.mpr ⟨γ, mem_univ _, hstar γ⟩)
    · intro hnw; refine ⟨hv0uP, fun hm => ?_⟩
      obtain ⟨γ, _, heγ⟩ := mem_biUnion.mp hm
      by_cases heq : ({v₀, u} : Block) = {v₀, w γ}
      · have hum : u ∈ ({v₀, w γ} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hum
        rcases hum with h | h; exact hu0 h; exact hnw (mem_image.mpr ⟨γ, mem_univ _, h.symm⟩)
      · exact disjoint_left.mp ((Compatible.matching hN) γ _ heγ _ (hstar γ) heq) (mem_insert_self _ _) (mem_insert_self _ _)
  let Good := ((V11 v₀).erase u).filter fun a => ({u, a} : Block) ∈ ERem L N
  have hpart : (BadERem L v₀ N u).card + Good.card = 10 := by
    have h1 := card_filter_add_card_filter_not (s := (V11 v₀).erase u) (p := fun a => ({u, a} : Block) ∈ ERem L N)
    have hW10 : ((V11 v₀).erase u).card = 10 := by
      rw [card_erase_of_mem huV, V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [hW10] at h1; change Good.card + (BadERem L v₀ N u).card = 10 at h1; omega
  -- Relate Good.card to deg (ERem L N) u!
  have hGood_deg : deg (ERem L N) u = Good.card + if u ∈ univ.image w then 0 else 1 := by
    let E_u := (ERem L N).filter fun e => u ∈ e
    have hbij : E_u.erase {v₀, u} = Good.image fun a => ({u, a} : Block) := by
      ext e; simp only [E_u, Good, mem_erase, mem_filter, mem_image]
      constructor
      · rintro ⟨hne0, heE, hue⟩
        have heP := (mem_sdiff.mp heE).1; have he2 : e.card = 2 := (mem_filter.mp heP).2
        obtain ⟨a, ha_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hue, he2])
        have ham : a ∈ e.erase u := ha_eq ▸ mem_singleton_self _
        have hau : a ≠ u := (mem_erase.mp ham).1; have hae : a ∈ e := (mem_erase.mp ham).2
        have he_eq : e = {u, a} := (eq_of_subset_of_card_le
          (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact hue; exact hae)
          (by rw [he2, card_pair hau.symm])).symm
        have ha0 : a ≠ v₀ := fun h => hne0 (he_eq.trans (by rw [h, pair_comm]))
        exact ⟨a, ⟨⟨hau, ha0, mem_univ a⟩, he_eq ▸ heE⟩, he_eq.symm⟩
      · rintro ⟨a, ⟨haV, huaE⟩, rfl⟩
        have hau := haV.1; have ha0 := haV.2.1
        refine ⟨fun heq => ?_, huaE, mem_insert_self _ _⟩
        have h0m : v₀ ∈ ({u, a} : Block) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at h0m
        rcases h0m with h | h; exact hu0 h.symm; exact ha0 h.symm
    have hinj : Set.InjOn (fun a : Point => ({u, a} : Block)) ↑Good := by
      intro a₁ h1 a₂ h2 heq
      dsimp only at heq
      have h1u : a₁ ≠ u := (mem_erase.mp (mem_filter.mp (Finset.mem_coe.mp h1)).1).1
      have hm : a₁ ∈ ({u, a₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1u
    have hcard_er : (E_u.erase {v₀, u}).card = Good.card := by rw [hbij, card_image_of_injOn hinj]
    by_cases hw : u ∈ univ.image w
    · rw [if_pos hw, add_zero]
      have hnot : ({v₀, u} : Block) ∉ E_u := fun hm => (hv0uE.mp (mem_filter.mp hm).1) hw
      rw [erase_eq_of_notMem hnot] at hcard_er; exact hcard_er
    · rw [if_neg hw]
      have hm : ({v₀, u} : Block) ∈ E_u := mem_filter.mpr ⟨hv0uE.mpr hw, mem_insert_of_mem (mem_singleton_self _)⟩
      have hpos : 1 ≤ E_u.card := card_pos.mpr ⟨{v₀, u}, hm⟩
      rw [card_erase_of_mem hm] at hcard_er; change E_u.card = Good.card + 1; omega
  omega

-- Helper 4: N_T(u) and BadERem characterization!
private def NT (L : Space) (u : Point) : Block :=
  univ.filter fun v => ∃ t ∈ TSet L, u ∈ t ∧ v ∈ t ∧ v ≠ u

private lemma BadERem_sub_NT_of_CExtra0 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    {u : Point} (huV : u ∈ V11 v₀) (hC0 : CExtra v₀ w N u = 0) :
    BadERem L v₀ N u ⊆ NT L u := by
  intro a ha
  have haV := (mem_erase.mp (mem_filter.mp ha).1).2
  have hau := (mem_erase.mp (mem_filter.mp ha).1).1
  have hnotE := (mem_filter.mp ha).2
  rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) huV haV hau.symm hnotE with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
  · exact mem_filter.mpr ⟨mem_univ _, t, htT, hsub (mem_insert_self _ _), hsub (mem_insert_of_mem (mem_singleton_self _)), hau⟩
  · exfalso
    have hpos : 0 < CExtra v₀ w N u := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u, a}, hγ, mem_insert_self _ _⟩⟩⟩
    omega

private lemma BadERem_sub_NT_insert_of_CExtra1 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point} {N : Fin 6 → Space}
    (hN : Compatible L c N) {u e_u : Point} {γu : Fin 6} (huV : u ∈ V11 v₀)
    (hC1 : CExtra v₀ w N u = 1) (he : ({u, e_u} : Block) ∈ ExtraN v₀ w N γu) (hne : e_u ≠ u) :
    BadERem L v₀ N u ⊆ insert e_u (NT L u) := by
  intro a ha
  have haV := (mem_erase.mp (mem_filter.mp ha).1).2
  have hau := (mem_erase.mp (mem_filter.mp ha).1).1
  have hnotE := (mem_filter.mp ha).2
  rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) huV haV hau.symm hnotE with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, t, htT, hsub (mem_insert_self _ _), hsub (mem_insert_of_mem (mem_singleton_self _)), hau⟩)
  · obtain ⟨γ0, hγ0eq⟩ := card_eq_one.mp hC1
    have h1 : γu = γ0 := mem_singleton.mp (hγ0eq ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u, e_u}, he, mem_insert_self _ _⟩⟩)
    have h2 : γ = γ0 := mem_singleton.mp (hγ0eq ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u, a}, hγ, mem_insert_self _ _⟩⟩)
    have haeq : e_u = a := MVerts_partner_unique hN he ((h2.trans h1.symm) ▸ hγ) hne
    exact haeq ▸ mem_insert_self _ _

private lemma NT_inter_le2_of_common_triple {L : Space}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    {u z : Point} (huz : u ≠ z) (hdu2 : deg (TSet L) u = 2) (hdz2 : deg (TSet L) z = 2)
    {t0 : Block} (ht0T : t0 ∈ TSet L) (hu0 : u ∈ t0) (hz0 : z ∈ t0) :
    (NT L u ∩ NT L z).card ≤ 2 := by
  obtain ⟨tu1, tu2, htu12, htu_eq⟩ := card_eq_two.mp hdu2
  obtain ⟨tz1, tz2, htz12, htz_eq⟩ := card_eq_two.mp hdz2
  have ht0_u : t0 ∈ ({tu1, tu2} : Space) := htu_eq ▸ mem_filter.mpr ⟨ht0T, hu0⟩
  have ht0_z : t0 ∈ ({tz1, tz2} : Space) := htz_eq ▸ mem_filter.mpr ⟨ht0T, hz0⟩
  have hother_u : ∃ tu ∈ TSet L, tu ≠ t0 ∧ u ∈ tu ∧ ∀ t ∈ TSet L, u ∈ t → t = t0 ∨ t = tu := by
    have htu1m : tu1 ∈ (TSet L).filter (fun t => u ∈ t) := by rw [htu_eq]; simp
    have htu2m : tu2 ∈ (TSet L).filter (fun t => u ∈ t) := by rw [htu_eq]; simp
    simp only [mem_insert, mem_singleton] at ht0_u
    rcases ht0_u with h0 | h0
    · refine ⟨tu2, (mem_filter.mp htu2m).1, h0 ▸ htu12.symm, (mem_filter.mp htu2m).2, fun t ht hut => ?_⟩
      have hm : t ∈ ({tu1, tu2} : Space) := htu_eq ▸ mem_filter.mpr ⟨ht, hut⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl|rfl; exact Or.inl h0.symm; exact Or.inr rfl
    · refine ⟨tu1, (mem_filter.mp htu1m).1, h0 ▸ htu12, (mem_filter.mp htu1m).2, fun t ht hut => ?_⟩
      have hm : t ∈ ({tu1, tu2} : Space) := htu_eq ▸ mem_filter.mpr ⟨ht, hut⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl|rfl; exact Or.inr rfl; exact Or.inl h0.symm
  have hother_z : ∃ tz ∈ TSet L, tz ≠ t0 ∧ z ∈ tz ∧ ∀ t ∈ TSet L, z ∈ t → t = t0 ∨ t = tz := by
    have htz1m : tz1 ∈ (TSet L).filter (fun t => z ∈ t) := by rw [htz_eq]; simp
    have htz2m : tz2 ∈ (TSet L).filter (fun t => z ∈ t) := by rw [htz_eq]; simp
    simp only [mem_insert, mem_singleton] at ht0_z
    rcases ht0_z with h0 | h0
    · refine ⟨tz2, (mem_filter.mp htz2m).1, h0 ▸ htz12.symm, (mem_filter.mp htz2m).2, fun t ht hzt => ?_⟩
      have hm : t ∈ ({tz1, tz2} : Space) := htz_eq ▸ mem_filter.mpr ⟨ht, hzt⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl|rfl; exact Or.inl h0.symm; exact Or.inr rfl
    · refine ⟨tz1, (mem_filter.mp htz1m).1, h0 ▸ htz12, (mem_filter.mp htz1m).2, fun t ht hzt => ?_⟩
      have hm : t ∈ ({tz1, tz2} : Space) := htz_eq ▸ mem_filter.mpr ⟨ht, hzt⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl|rfl; exact Or.inr rfl; exact Or.inl h0.symm
  obtain ⟨tu, htuT, htu0, hutu, htu_all⟩ := hother_u
  obtain ⟨tz, htzT, htz0, hztz, htz_all⟩ := hother_z
  have htu_ne_tz : tu ≠ tz := fun h => by
    have hsub : ({u, z} : Block) ⊆ tu ∩ t0 := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl
      · exact mem_inter.mpr ⟨hutu, hu0⟩
      · exact mem_inter.mpr ⟨h ▸ hztz, hz0⟩
    have hle := hlin tu (mem_filter.mp htuT).1 t0 (mem_filter.mp ht0T).1 htu0
    have h2 : 2 ≤ (tu ∩ t0).card := (card_pair huz) ▸ card_le_card hsub
    omega
  have hsub : NT L u ∩ NT L z ⊆ ((t0.erase u).erase z) ∪ (tu ∩ tz) := by
    intro v hv
    obtain ⟨t1, ht1T, hu1, hv1, hvu⟩ := (mem_filter.mp (mem_inter.mp hv).1).2
    obtain ⟨t2, ht2T, hz2, hv2, hvz⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
    rcases htu_all t1 ht1T hu1 with rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨hvz, mem_erase.mpr ⟨hvu, hv1⟩⟩)
    · rcases htz_all t2 ht2T hz2 with rfl | rfl
      · exact mem_union_left _ (mem_erase.mpr ⟨hvz, mem_erase.mpr ⟨hvu, hv2⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv1, hv2⟩)
  have h1 : ((t0.erase u).erase z).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huz.symm, hz0⟩), card_erase_of_mem hu0, triple_card_eq3 hmax ht0T]
  have h2 : (tu ∩ tz).card ≤ 1 := hlin tu (mem_filter.mp htuT).1 tz (mem_filter.mp htzT).1 htu_ne_tz
  calc (NT L u ∩ NT L z).card
      ≤ (((t0.erase u).erase z) ∪ (tu ∩ tz)).card := card_le_card hsub
    _ ≤ ((t0.erase u).erase z).card + (tu ∩ tz).card := card_union_le _ _
    _ ≤ 2 := by omega

-- Helper 5: Relating gain (using Bcomm := BadERem u ∩ BadERem z) to bijection_pair_of_min!
private lemma gain_le_H5_MVerts_pair {L : Space} {v₀ : Point}
    {c : ↑(TSet L) → Fin 6} {w : Fin 6 → Point}
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u z : Point} (huB : u ∈ BSet L N) (hzB : z ∈ BSet L N)
    {γ : Fin 6} (huF : γ ∈ FreeN v₀ c w N u) (hzF : γ ∈ FreeN v₀ c w N z) :
    (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z) \ (BadERem L v₀ N u ∩ BadERem L v₀ N z)).card ≤
      (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := by
  have hsub : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z) \ (BadERem L v₀ N u ∩ BadERem L v₀ N z) ⊆
      ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase z).filter fun a => ({u, a} : Block) ∈ ERem L N ∨ ({z, a} : Block) ∈ ERem L N := by
    intro a ha
    have ha1 := (mem_sdiff.mp ha).1; have ha2 := (mem_sdiff.mp ha).2
    have haz := (mem_erase.mp ha1).1; have hau := (mem_erase.mp (mem_erase.mp ha1).2).1
    have haV := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ha1).2).2).2).1
    refine mem_filter.mpr ⟨ha1, ?_⟩
    by_contra hno; push Not at hno
    exact ha2 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hau, haV⟩, hno.1⟩,
                               mem_filter.mpr ⟨mem_erase.mpr ⟨haz, haV⟩, hno.2⟩⟩)
  exact (card_le_card hsub).trans (bijection_pair_of_min hN hstar hdeg6 hmin huB hzB huF hzF)

-- Helper 6: Mixed pair (x ∈ R₂ ∩ BSet, z ∈ R₁ ∩ BSet) with FreeN z ⊂ FreeN x (|FreeN z| = 2, |FreeN x| = 3)!
private lemma mixed_R2_R1_gain_sum {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {x z : Point} (hxz : x ≠ z) (hxB : x ∈ BSet L N) (hzB : z ∈ BSet L N)
    (hxV : x ∈ V11 v₀) (hzV : z ∈ V11 v₀) (hzw : z ∈ univ.image w)
    (hnotE : ({x, z} : Block) ∉ ERem L N)
    (hFx3 : (FreeN v₀ c w N x).card = 3) (hFz2 : (FreeN v₀ c w N z).card = 2)
    (hFz_sub : FreeN v₀ c w N z ⊆ FreeN v₀ c w N x) :
    let rhs := ∑ γ ∈ FreeN v₀ c w N x, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card
    (x ∈ univ.image w →
      (∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 → 2 ≤ rhs) ∧
      (∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 → 4 ≤ rhs) ∧
      (∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card ≤ 9 → 5 ≤ rhs)) ∧
    (x ∉ univ.image w →
      (∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 → 1 ≤ rhs) ∧
      (∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 → 3 ≤ rhs) ∧
      (∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card ≤ 9 → 4 ≤ rhs)) := by
  intro rhs
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hBcomm3 : (BadERem L v₀ N x ∩ BadERem L v₀ N z).card ≤ 3 := by
    have hBadz : (BadERem L v₀ N z).card = 4 := by
      have := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar hzV
      rw [if_pos hzw, (mem_filter.mp hzB).2] at this; omega
    have hxin : x ∈ BadERem L v₀ N z := mem_filter.mpr ⟨mem_erase.mpr ⟨hxz, hxV⟩, by rw [pair_comm]; exact hnotE⟩
    have hxnot : x ∉ BadERem L v₀ N x := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
    have hsub : BadERem L v₀ N x ∩ BadERem L v₀ N z ⊆ (BadERem L v₀ N z).erase x := fun a ha =>
      mem_erase.mpr ⟨fun h => hxnot (h ▸ (mem_inter.mp ha).1), (mem_inter.mp ha).2⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hxin, hBadz])
  -- On γ ∈ FreeN z: (8 - |SCol6 γ|) - 3 ≤ |H5 ∩ MVerts γ|!
  have hbound_z : ∀ γ ∈ FreeN v₀ c w N z, (8 - (SCol6 c γ).card) - 3 ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := fun γ hγ => by
    have hxAv := (mem_filter.mp (hFz_sub hγ)).2.1; have hzAv := (mem_filter.mp hγ).2.1
    have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
    have hAv : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).erase z).card = 8 - (SCol6 c γ).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxz.symm, hzAv⟩), card_erase_of_mem hxAv,
          card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
    have h1 := card_sdiff_add_card_inter ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).erase z) (BadERem L v₀ N x ∩ BadERem L v₀ N z)
    have h2 : (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).erase z) ∩ (BadERem L v₀ N x ∩ BadERem L v₀ N z)).card ≤ 3 :=
      (card_le_card inter_subset_right).trans hBcomm3
    have h3 := gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hxB hzB (hFz_sub hγ) hγ
    omega
  -- On γ ∈ FreeN x \ FreeN z: (9 - |SCol6 γ|) - |BadERem x| ≤ |H5 ∩ MVerts γ|!
  have hbound_x : ∀ γ ∈ FreeN v₀ c w N x, (9 - (SCol6 c γ).card) - (BadERem L v₀ N x).card ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := fun γ hγ => by
    have hxAv := (mem_filter.mp hγ).2.1
    have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
    have hAv : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).card = 9 - (SCol6 c γ).card := by
      rw [card_erase_of_mem hxAv, card_erase_of_mem (hw_av γ), card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
    have hsub : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x) \ BadERem L v₀ N x ⊆
        (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).filter fun a => ({x, a} : Block) ∈ ERem L N := by
      intro a ha; have h1 := (mem_sdiff.mp ha).1; have h2 := (mem_sdiff.mp ha).2
      refine mem_filter.mpr ⟨h1, ?_⟩; by_contra hno
      exact h2 (mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp h1).1, (mem_sdiff.mp (mem_erase.mp (mem_erase.mp h1).2).2).1⟩, hno⟩)
    have h1 := card_sdiff_add_card_inter (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x) (BadERem L v₀ N x)
    have h2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x) ∩ BadERem L v₀ N x).card ≤ (BadERem L v₀ N x).card := card_le_card inter_subset_right
    have h3 := (card_le_card hsub).trans (bijection_one_of_min hN hstar hdeg6 hmin hxB hγ)
    omega
  obtain ⟨g1, g2, h12, hFz_eq⟩ := card_eq_two.mp hFz2
  have hdiff1 : (FreeN v₀ c w N x \ FreeN v₀ c w N z).card = 1 := by
    rw [card_sdiff_of_subset hFz_sub, hFx3, hFz2]
  obtain ⟨g3, hg3_eq⟩ := card_eq_one.mp hdiff1
  have hg3m : g3 ∈ FreeN v₀ c w N x \ FreeN v₀ c w N z := hg3_eq ▸ mem_singleton_self _
  have hg1z : g1 ∈ FreeN v₀ c w N z := hFz_eq ▸ by simp
  have hg2z : g2 ∈ FreeN v₀ c w N z := hFz_eq ▸ by simp
  have hg3x : g3 ∈ FreeN v₀ c w N x := (mem_sdiff.mp hg3m).1
  have hg3nz : g3 ∉ FreeN v₀ c w N z := (mem_sdiff.mp hg3m).2
  have h31 : g3 ≠ g1 := fun h => hg3nz (h ▸ hg1z)
  have h32 : g3 ≠ g2 := fun h => hg3nz (h ▸ hg2z)
  have hFx_eq : FreeN v₀ c w N x = {g3, g1, g2} := by
    ext γ; constructor
    · intro hγ; by_cases h : γ ∈ FreeN v₀ c w N z
      · rw [hFz_eq, mem_insert, mem_singleton] at h; simp [h]
      · have : γ ∈ FreeN v₀ c w N x \ FreeN v₀ c w N z := mem_sdiff.mpr ⟨hγ, h⟩
        rw [hg3_eq, mem_singleton] at this; simp [this]
    · intro hγ; simp only [mem_insert, mem_singleton] at hγ
      rcases hγ with rfl|rfl|rfl; exact hg3x; exact hFz_sub hg1z; exact hFz_sub hg2z
  have hsum_S : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = (SCol6 c g3).card + (SCol6 c g1).card + (SCol6 c g2).card := by
    rw [hFx_eq, sum_insert (by simp [h31, h32]), sum_pair h12]; omega
  have hsum_R : rhs = (H5Set L v₀ w N ∩ MVerts v₀ w N g3).card +
      (H5Set L v₀ w N ∩ MVerts v₀ w N g1).card + (H5Set L v₀ w N ∩ MVerts v₀ w N g2).card := by
    dsimp only [rhs]; rw [hFx_eq, sum_insert (by simp [h31, h32]), sum_pair h12]; omega
  have hb1 := hbound_z g1 hg1z; have hb2 := hbound_z g2 hg2z; have hb3 := hbound_x g3 hg3x
  have hBadx_eq := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar hxV
  rw [(mem_filter.mp hxB).2] at hBadx_eq
  constructor
  · intro hxw; rw [if_pos hxw] at hBadx_eq
    rcases hSc_vals g1 with h1|h1|h1 <;> rcases hSc_vals g2 with h2|h2|h2 <;> rcases hSc_vals g3 with h3|h3|h3
    all_goals
      rw [h1, h2, h3] at hsum_S; rw [h1] at hb1; rw [h2] at hb2; rw [h3] at hb3
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  · intro hxw; rw [if_neg hxw] at hBadx_eq
    rcases hSc_vals g1 with h1|h1|h1 <;> rcases hSc_vals g2 with h2|h2|h2 <;> rcases hSc_vals g3 with h3|h3|h3
    all_goals
      rw [h1, h2, h3] at hsum_S; rw [h1] at hb1; rw [h2] at hb2; rw [h3] at hb3
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

-- 2. KILL CASE B1: r₁ = 3, r₂ = 1, induced 4-cycle u₁ - u₂ - u₃ - v₁ - u₁ (u₁, u₂, u₃ ∈ R₁, v₁ ∈ R₂)!
set_option maxHeartbeats 1600000 in
private lemma kill_case_B1 {L : Space} {v₀ : Point}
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
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u₁ u₂ u₃ v₁ : Point}
    (hu1B : u₁ ∈ BSet L N) (hu2B : u₂ ∈ BSet L N) (hu3B : u₃ ∈ BSet L N) (hv1B : v₁ ∈ BSet L N)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h1v : u₁ ≠ v₁) (h23 : u₂ ≠ u₃) (h2v : u₂ ≠ v₁) (h3v : u₃ ≠ v₁)
    (hu1R1 : u₁ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1)
    (hu2R1 : u₂ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1)
    (hu3R1 : u₃ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1)
    (hv1R2 : v₁ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hE12 : ({u₁, u₂} : Block) ∈ ERem L N) (hE23 : ({u₂, u₃} : Block) ∈ ERem L N)
    (hE3v : ({u₃, v₁} : Block) ∈ ERem L N) (hEv1 : ({v₁, u₁} : Block) ∈ ERem L N)
    (hnot13 : ({u₁, u₃} : Block) ∉ ERem L N) (hnot2v : ({u₂, v₁} : Block) ∉ ERem L N) :
    False := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U := V11 v₀ \ (R₁ ∪ R₂)
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hR1_eq : R₁ = {u₁, u₂, u₃} := (eq_of_subset_of_card_le
    (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl|rfl; exact hu1R1; exact hu2R1; exact hu3R1)
    (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]; exact hrb.1)).symm
  have hr1_3 : R₁.card = 3 := by rw [hR1_eq, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hr2_1 : R₂.card = 1 := le_antisymm (hrb.2.1 hr1_3) (card_pos.mpr ⟨v₁, hv1R2⟩)
  have hR2_eq : R₂ = {v₁} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv1R2) (by rw [card_singleton, hr2_1])).symm
  have hv1w : v₁ ∈ univ.image w := by
    by_contra hnw
    have h5 := hU2_bound ⟨v₁, mem_sdiff.mpr ⟨hv1R2, hnw⟩⟩
    change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at h5
    have hle4 : ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card ≤ 4 :=
      (card_filter_le _ _).trans (by rw [card_union_of_disjoint hR12_disj, hr1_3, hr2_1])
    omega
  have hU7 : U.card = 7 := by
    have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)),
        card_union_of_disjoint hR12_disj, hW11, hr1_3, hr2_1]
  have htp := TPSet_card_bound hlin hmax hv₀ hsupp11
  change 2 * (TPSet L v₀).card + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤ 6 * (TSet L).card + U.card * (U.card - 1) at htp
  rw [hr1_3, hr2_1, hU7] at htp
  -- m = 11 gives 112 ≤ 108! So m = 10 and |TPSet| ≤ 1!
  have hm10_eq : (TSet L).card = 10 := by omega
  have hTP_le1 : (TPSet L v₀).card ≤ 1 := by omega
  -- CExtra v₁ = 0, so v₁ ∉ H5Set and {u₂, v₁} ∈ TPSet!
  have hv1_props := (hB_p v₁ hv1B).2.1 hv1R2 hv1w
  have hv1C0 : CExtra v₀ w N v₁ = 0 := hv1_props.1
  have hv1F3 : (FreeN v₀ c w N v₁).card = 3 := hv1_props.2.1
  have hv1_nH5 : v₁ ∉ H5Set L v₀ w N := hv1_props.2.2
  have hu1_p := (hB_p u₁ hu1B).1 hu1R1; have hu2_p := (hB_p u₂ hu2B).1 hu2R1; have hu3_p := (hB_p u₃ hu3B).1 hu3R1
  have h2v_tp : ({u₂, v₁} : Block) ∈ TPSet L v₀ := by
    rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hu2R1).1 (mem_filter.mp hv1R2).1 h2v hnot2v with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
    · exact (mem_TPSet h2v (mem_union_left _ hu2R1) (mem_union_right _ hv1R2)).mpr ⟨t, htT, hsub⟩
    · exfalso; have : 0 < CExtra v₀ w N v₁ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u₂, v₁}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩
      omega
  have hTP_eq : TPSet L v₀ = {{u₂, v₁}} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h2v_tp) (by rw [card_singleton]; exact hTP_le1)).symm
  -- Hence {u₁, u₃} ∉ TPSet, so {u₁, u₃} ∈ ExtraN γ₂ for some γ₂!
  have h13_ne_2v : ({u₁, u₃} : Block) ≠ {u₂, v₁} := fun h => by
    have : u₁ ∈ ({u₂, v₁} : Block) := h ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
    rcases this with h|h; exact h12 h; exact h1v h
  obtain ⟨γ₂, hγ2_e⟩ : ∃ γ : Fin 6, ({u₁, u₃} : Block) ∈ ExtraN v₀ w N γ := by
    rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hu1R1).1 (mem_filter.mp hu3R1).1 h13 hnot13 with ⟨t, htT, hsub⟩ | h
    · exfalso
      have hm : ({u₁, u₃} : Block) ∈ TPSet L v₀ := (mem_TPSet h13 (mem_union_left _ hu1R1) (mem_union_left _ hu3R1)).mpr ⟨t, htT, hsub⟩
      rw [hTP_eq, mem_singleton] at hm; exact h13_ne_2v hm
    · exact h
  -- H5Set = {u₁, u₂, u₃}!
  have hH5_eq : H5Set L v₀ w N = {u₁, u₂, u₃} := by
    ext x; constructor
    · intro hx; rcases mem_union.mp (hH5_sub hx) with h1 | h2
      · change x ∈ R₁ at h1; exact hR1_eq ▸ h1
      · change x ∈ R₂ at h2; rw [hR2_eq, mem_singleton] at h2; exact absurd (h2 ▸ hx) hv1_nH5
    · intro hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp hu1R1).1, by have := (mem_filter.mp hu1B).2; omega, by omega⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu2R1).1, by have := (mem_filter.mp hu2B).2; omega, by omega⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu3R1).1, by have := (mem_filter.mp hu3B).2; omega, by omega⟩
  -- FreeN u₁ and FreeN u₃ are disjoint from FreeN v₁ (size 3) AND FreeN u₂ (size 2)!
  -- Moreover, u₂'s 2 extra edges go outside H5Set = {u₁, u₂, u₃} (since {u₁, u₂}, {u₂, u₃} ∈ ERem)!
  -- So neither of u₂'s 2 extra colors can be in FreeN u₁ or FreeN u₃ (by no_swap_of_min)!
  have hdisj_v1 : Disjoint (FreeN v₀ c w N v₁) (FreeN v₀ c w N u₁) := disjoint_left.mpr fun γ h1 h2 =>
    no_add_of_min hN hstar hdeg6 hmin hv1B hEv1 h1 h2
  have hdisj_v3 : Disjoint (FreeN v₀ c w N v₁) (FreeN v₀ c w N u₃) := disjoint_left.mpr fun γ h1 h2 =>
    no_add_of_min hN hstar hdeg6 hmin hv1B (by rw [pair_comm]; exact hE3v) h1 h2
  have hdisj_21 : Disjoint (FreeN v₀ c w N u₂) (FreeN v₀ c w N u₁) := disjoint_left.mpr fun γ h1 h2 =>
    no_add_of_min hN hstar hdeg6 hmin hu2B (by rw [pair_comm]; exact hE12) h1 h2
  have hdisj_23 : Disjoint (FreeN v₀ c w N u₂) (FreeN v₀ c w N u₃) := disjoint_left.mpr fun γ h1 h2 =>
    no_add_of_min hN hstar hdeg6 hmin hu2B hE23 h1 h2
  let M2 := univ.filter fun γ : Fin 6 => u₂ ∈ MVerts v₀ w N γ
  have hM2_2 : M2.card = 2 := hu2_p.1
  have hM2_disj_F1 : Disjoint M2 (FreeN v₀ c w N u₁) := disjoint_left.mpr fun γ hM hF => by
    obtain ⟨b, hbu2, he⟩ := MVerts_partner hN (mem_filter.mp hM).2
    have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hu1B hF he hbu2 hE12
    rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
    have hAbs : ({u₂, b} : Block) ∈ Absorbed N := mem_biUnion.mpr ⟨γ, mem_univ _, (mem_erase.mp he).2⟩
    rcases hbH5 with rfl|rfl|rfl
    · rw [pair_comm] at hAbs; exact (mem_sdiff.mp hE12).2 hAbs
    · exact hbu2 rfl
    · exact (mem_sdiff.mp hE23).2 hAbs
  have hM2_disj_F3 : Disjoint M2 (FreeN v₀ c w N u₃) := disjoint_left.mpr fun γ hM hF => by
    obtain ⟨b, hbu2, he⟩ := MVerts_partner hN (mem_filter.mp hM).2
    have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hu3B hF he hbu2 (by rw [pair_comm]; exact hE23)
    rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
    have hAbs : ({u₂, b} : Block) ∈ Absorbed N := mem_biUnion.mpr ⟨γ, mem_univ _, (mem_erase.mp he).2⟩
    rcases hbH5 with rfl|rfl|rfl
    · rw [pair_comm] at hAbs; exact (mem_sdiff.mp hE12).2 hAbs
    · exact hbu2 rfl
    · exact (mem_sdiff.mp hE23).2 hAbs
  have hM2_disj_F2 : Disjoint M2 (FreeN v₀ c w N u₂) := disjoint_left.mpr fun γ hM hF =>
    (mem_filter.mp hF).2.2 (mem_filter.mp hM).2
  -- FreeN u₁ ∪ FreeN u₃ ⊆ univ \ (M2 ∪ FreeN u₂), which has card 6 - 4 = 2!
  -- So FreeN u₁ = FreeN u₃ = univ \ (M2 ∪ FreeN u₂), AND FreeN u₁ ∩ FreeN v₁ = ∅!
  have hF13_sub : FreeN v₀ c w N u₁ ∪ FreeN v₀ c w N u₃ ⊆ univ \ (M2 ∪ FreeN v₀ c w N u₂) := fun γ hγ =>
    mem_sdiff.mpr ⟨mem_univ _, fun hm => by
      rcases mem_union.mp hγ with h1 | h3 <;> rcases mem_union.mp hm with hM | hF2
      · exact disjoint_left.mp hM2_disj_F1 hM h1
      · exact disjoint_left.mp hdisj_21 hF2 h1
      · exact disjoint_left.mp hM2_disj_F3 hM h3
      · exact disjoint_left.mp hdisj_23 hF2 h3⟩
  have hcomp2 : (univ \ (M2 ∪ FreeN v₀ c w N u₂)).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_union_of_disjoint hM2_disj_F2, hM2_2, hu2_p.2]
  have hF1_eq : FreeN v₀ c w N u₁ = univ \ (M2 ∪ FreeN v₀ c w N u₂) :=
    eq_of_subset_of_card_le (subset_union_left.trans hF13_sub) (by rw [hcomp2, hu1_p.2])
  have hF3_eq : FreeN v₀ c w N u₃ = univ \ (M2 ∪ FreeN v₀ c w N u₂) :=
    eq_of_subset_of_card_le (subset_union_right.trans hF13_sub) (by rw [hcomp2, hu3_p.2])
  have hF1_eq_F3 : FreeN v₀ c w N u₁ = FreeN v₀ c w N u₃ := hF1_eq.trans hF3_eq.symm
  -- Also γ₂ ∉ FreeN u₁ (since u₁ ∈ MVerts γ₂), and γ₂ ∉ FreeN u₂? Wait: check FreeN v₁ ∪ FreeN u₁ (size 3 + 2 = 5)!
  -- Let γ₀ be the UNIQUE color outside FreeN v₁ ∪ FreeN u₁!
  have hcomp_v1u1 : (univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_union_of_disjoint hdisj_v1, hv1F3, hu1_p.2]
  obtain ⟨γ₀, hγ0_eq⟩ := card_eq_one.mp hcomp_v1u1
  have hγ0m : γ₀ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) := hγ0_eq ▸ mem_singleton_self _
  have hγ0_nv1 : γ₀ ∉ FreeN v₀ c w N v₁ := fun h => (mem_sdiff.mp hγ0m).2 (mem_union_left _ h)
  have hγ0_nu1 : γ₀ ∉ FreeN v₀ c w N u₁ := fun h => (mem_sdiff.mp hγ0m).2 (mem_union_right _ h)
  -- Every extra edge of u₁, u₃ (other than {u₁, u₃} in γ₂) goes outside H5Set, so cannot lie in FreeN v₁ (since {v₁, u₁}, {v₁, u₃} ∈ ERem)!
  -- And cannot lie in FreeN u₁ = FreeN u₃!
  -- Wait: u₁ has 2 extra edges (one is {u₁, u₃} in γ₂, the other {u₁, b₁} in γ₁' ≠ γ₂).
  -- Since b₁ ∉ H5Set (by hH5_eq, {u₁, u₂} ∈ ERem and b₁ ≠ u₃ because γ₁' ≠ γ₂!), γ₁' ∉ FreeN v₁ (else no_swap at v₁ gives b₁ ∈ H5Set)!
  -- And γ₁' ∉ FreeN u₁ (since u₁ ∈ MVerts γ₁')!
  -- SO γ₁' = γ₀!!
  -- Similarly, u₃'s other extra edge {u₃, b₃} MUST ALSO be in γ₀!!
  -- Wait: AND what about u₂'s 2 extra edges (in M2)? At most 1 of them is in γ₀, so the other(s) are in FreeN v₁!
  -- In fact, check EVERY color γ ∈ FreeN u₁: H5Set ∩ MVerts γ = ∅!
  have hH5_empty_F1 : ∀ γ ∈ FreeN v₀ c w N u₁, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = 0 := fun γ hγ =>
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hxH5 := (mem_inter.mp hx).1; have hxM := (mem_inter.mp hx).2
      rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hxH5
      rcases hxH5 with rfl|rfl|rfl
      · exact (mem_filter.mp hγ).2.2 hxM
      · exact disjoint_left.mp hM2_disj_F1 (mem_filter.mpr ⟨mem_univ _, hxM⟩) hγ
      · exact (mem_filter.mp (hF1_eq_F3 ▸ hγ)).2.2 hxM)
  -- And for u₁, u₃: the 2nd extra edge of u₁ (not {u₁, u₃}) MUST be in γ₀; same for u₃!
  have hu1_in_γ0 : u₁ ∈ MVerts v₀ w N γ₀ := by
    have hm2 : γ₂ ∈ univ.filter (fun γ : Fin 6 => u₁ ∈ MVerts v₀ w N γ) :=
      mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩⟩
    have hpos : 0 < ((univ.filter fun γ => u₁ ∈ MVerts v₀ w N γ).erase γ₂).card := by
      rw [card_erase_of_mem hm2]; change CExtra v₀ w N u₁ - 1 > 0; omega
    obtain ⟨γ, hγ⟩ := card_pos.mp hpos
    have hne2 := (mem_erase.mp hγ).1; have hM := (mem_filter.mp (mem_erase.mp hγ).2).2
    have hnotF1 : γ ∉ FreeN v₀ c w N u₁ := fun h => (mem_filter.mp h).2.2 hM
    have hnotFv1 : γ ∉ FreeN v₀ c w N v₁ := fun h => by
      obtain ⟨b, hbu1, he⟩ := MVerts_partner hN hM
      have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B h he hbu1 hEv1
      rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
      rcases hbH5 with rfl|rfl|rfl
      · exact hbu1 rfl
      · exact (mem_sdiff.mp hE12).2 (mem_biUnion.mpr ⟨γ, mem_univ _, (mem_erase.mp he).2⟩)
      · exact disjoint_left.mp ((Compatible.unique hN) γ γ₂ hne2) (mem_erase.mp he).2 (mem_erase.mp hγ2_e).2
    have hγm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
      mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnotFv1 h; exact hnotF1 h⟩
    rw [hγ0_eq, mem_singleton] at hγm; exact hγm ▸ hM
  have hu3_in_γ0 : u₃ ∈ MVerts v₀ w N γ₀ := by
    have hm2 : γ₂ ∈ univ.filter (fun γ : Fin 6 => u₃ ∈ MVerts v₀ w N γ) :=
      mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    have hpos : 0 < ((univ.filter fun γ => u₃ ∈ MVerts v₀ w N γ).erase γ₂).card := by
      rw [card_erase_of_mem hm2]; change CExtra v₀ w N u₃ - 1 > 0; omega
    obtain ⟨γ, hγ⟩ := card_pos.mp hpos
    have hne2 := (mem_erase.mp hγ).1; have hM := (mem_filter.mp (mem_erase.mp hγ).2).2
    have hnotF3 : γ ∉ FreeN v₀ c w N u₃ := fun h => (mem_filter.mp h).2.2 hM
    have hnotFv1 : γ ∉ FreeN v₀ c w N v₁ := fun h => by
      obtain ⟨b, hbu3, he⟩ := MVerts_partner hN hM
      have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B h he hbu3 (by rw [pair_comm]; exact hE3v)
      rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
      rcases hbH5 with rfl|rfl|rfl
      · exact disjoint_left.mp ((Compatible.unique hN) γ γ₂ hne2) (by rw [pair_comm]; exact (mem_erase.mp he).2) (mem_erase.mp hγ2_e).2
      · exact (mem_sdiff.mp hE23).2 (mem_biUnion.mpr ⟨γ, mem_univ _, by rw [pair_comm]; exact (mem_erase.mp he).2⟩)
      · exact hbu3 rfl
    have hγm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
      mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnotFv1 h; exact hnotF3 (hF1_eq_F3 ▸ h)⟩
    rw [hγ0_eq, mem_singleton] at hγm; exact hγm ▸ hM
  -- Now look at γ₀: u₁, u₃ ∈ MVerts γ₀, and {u₁, u₃} ∉ ExtraN γ₀ (since {u₁, u₃} ∈ ExtraN γ₂ and γ₀ ≠ γ₂? Wait: can γ₀ = γ₂? NO, u₁ ∈ MVerts γ₀ came from γ ≠ γ₂!).
  -- Better: {u₁, b₁} and {u₃, b₃} are 2 disjoint extra edges in γ₀ (b₁ ≠ b₃ since matching, and b₁, b₃ ∉ {u₁, u₃}!).
  -- Wait: so |MVerts γ₀| ≥ 4, and MVerts γ₀ ⊆ (V11 \ SCol6 γ₀).erase (w γ₀) (card = 10 - |SCol6 γ₀|)!
  -- Even better: if γ₀ = γ₂, then u₁ would be in TWO edges of ExtraN γ₀, impossible! Wait: we can prove {u₁, u₃} ∉ ExtraN γ₀ directly!
  have hγ2_ne_γ0 : γ₂ ≠ γ₀ := by
    intro heq
    have hm2 : γ₂ ∈ univ.filter (fun γ : Fin 6 => u₁ ∈ MVerts v₀ w N γ) :=
      mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩⟩
    have hpos : 0 < ((univ.filter fun γ => u₁ ∈ MVerts v₀ w N γ).erase γ₂).card := by
      rw [card_erase_of_mem hm2]; change CExtra v₀ w N u₁ - 1 > 0; omega
    obtain ⟨γ, hγ⟩ := card_pos.mp hpos
    have hne2 := (mem_erase.mp hγ).1; have hM := (mem_filter.mp (mem_erase.mp hγ).2).2
    have hnotF1 : γ ∉ FreeN v₀ c w N u₁ := fun h => (mem_filter.mp h).2.2 hM
    have hnotFv1 : γ ∉ FreeN v₀ c w N v₁ := fun h => by
      obtain ⟨b, hbu1, he⟩ := MVerts_partner hN hM
      have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B h he hbu1 hEv1
      rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
      rcases hbH5 with rfl|rfl|rfl
      · exact hbu1 rfl
      · exact (mem_sdiff.mp hE12).2 (mem_biUnion.mpr ⟨γ, mem_univ _, (mem_erase.mp he).2⟩)
      · exact disjoint_left.mp ((Compatible.unique hN) γ γ₂ hne2) (mem_erase.mp he).2 (mem_erase.mp hγ2_e).2
    have hγm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
      mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnotFv1 h; exact hnotF1 h⟩
    rw [hγ0_eq, mem_singleton] at hγm; exact hne2 (hγm.trans heq.symm)
  have hγ2_in_Fv1 : γ₂ ∈ FreeN v₀ c w N v₁ := by
    have hγ2_nF1 : γ₂ ∉ FreeN v₀ c w N u₁ := fun h => (mem_filter.mp h).2.2 (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩)
    by_contra hnot
    have hm : γ₂ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
      mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnot h; exact hγ2_nF1 h⟩
    rw [hγ0_eq, mem_singleton] at hm; exact hγ2_ne_γ0 hm
  -- In γ₀: {u₁, b₁} and {u₃, b₃} are 2 distinct extra edges (so 4 vertices in MVerts γ₀, hence |SCol6 γ₀| ≤ 6)!
  -- Even better: check |SCol6 γ| for all 6 colors!
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  -- For EVERY γ ∈ FreeN u₁: H5Set ∩ MVerts γ = ∅ ⇒ bijection_one_of_min for u₁ gives 9 - |SCol6 γ| - 4 ≤ 0 ⇒ |SCol6 γ| = 6!
  have hS_F1_eq6 : ∀ γ ∈ FreeN v₀ c w N u₁, (SCol6 c γ).card = 6 := fun γ hγ => by
    have h0 := hH5_empty_F1 γ hγ
    have hBad : (BadERem L v₀ N u₁).card = 4 := by
      have := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar (mem_filter.mp hu1R1).1
      rw [if_pos (hR1_sub hu1R1), (mem_filter.mp hu1B).2] at this; omega
    have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
    have hAv : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁).card = 9 - (SCol6 c γ).card := by
      rw [card_erase_of_mem (mem_filter.mp hγ).2.1, card_erase_of_mem (hw_av γ),
          card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
    have hsub : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁) \ BadERem L v₀ N u₁ ⊆
        (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁).filter fun a => ({u₁, a} : Block) ∈ ERem L N := by
      intro a ha; have h1 := (mem_sdiff.mp ha).1; have h2 := (mem_sdiff.mp ha).2
      refine mem_filter.mpr ⟨h1, ?_⟩; by_contra hno
      exact h2 (mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp h1).1, (mem_sdiff.mp (mem_erase.mp (mem_erase.mp h1).2).2).1⟩, hno⟩)
    have h1 := card_sdiff_add_card_inter (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁) (BadERem L v₀ N u₁)
    have h2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁) ∩ BadERem L v₀ N u₁).card ≤ 4 :=
      (card_le_card inter_subset_right).trans (by omega)
    have h3 := (card_le_card hsub).trans (bijection_one_of_min hN hstar hdeg6 hmin hu1B hγ)
    rcases hSc_vals γ with h|h|h <;> omega
  -- In FreeN v₁ (size 3): u₁, u₃ are ONLY in MVerts γ₂ (and γ₀ ∉ FreeN v₁)!
  -- What about u₂ (|M2| = 2)? Wait: every γ ∈ FreeN v₁ has |H5 ∩ MVerts γ| ≤ (if γ = γ₂ then 2 else 0) + (if γ ∈ M2 then 1 else 0)!
  -- Wait: if u₂ ∈ MVerts γ₀, then at most ONE color of FreeN v₁ is in M2!
  -- Actually let's check BOTH γ₂ ∈ M2 vs γ₂ ∉ M2 AND γ₀ ∈ M2 vs γ₀ ∉ M2 via the exact sum!
  -- For ANY γ ∈ FreeN v₁: by bijection_one_of_min for v₁, 9 - |SCol6 γ| - 4 ≤ |H5 ∩ MVerts γ|!
  have hv1_bi : ∀ γ ∈ FreeN v₀ c w N v₁, 5 - (SCol6 c γ).card ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := fun γ hγ => by
    have hBad : (BadERem L v₀ N v₁).card = 4 := by
      have := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar (mem_filter.mp hv1R2).1
      rw [if_pos hv1w, (mem_filter.mp hv1B).2] at this; omega
    have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
    have hAv : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).card = 9 - (SCol6 c γ).card := by
      rw [card_erase_of_mem (mem_filter.mp hγ).2.1, card_erase_of_mem (hw_av γ),
          card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
    have hsub : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁) \ BadERem L v₀ N v₁ ⊆
        (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).filter fun a => ({v₁, a} : Block) ∈ ERem L N := by
      intro a ha; have h1 := (mem_sdiff.mp ha).1; have h2 := (mem_sdiff.mp ha).2
      refine mem_filter.mpr ⟨h1, ?_⟩; by_contra hno
      exact h2 (mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp h1).1, (mem_sdiff.mp (mem_erase.mp (mem_erase.mp h1).2).2).1⟩, hno⟩)
    have h1 := card_sdiff_add_card_inter (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁) (BadERem L v₀ N v₁)
    have h2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁) ∩ BadERem L v₀ N v₁).card ≤ 4 :=
      (card_le_card inter_subset_right).trans (by omega)
    have h3 := (card_le_card hsub).trans (bijection_one_of_min hN hstar hdeg6 hmin hv1B hγ)
    omega
  -- For EVERY γ ∈ FreeN v₁ with γ ≠ γ₂: u₁, u₃ ∉ MVerts γ!
  have hnot_u13_Fv1 : ∀ γ ∈ FreeN v₀ c w N v₁, γ ≠ γ₂ → u₁ ∉ MVerts v₀ w N γ ∧ u₃ ∉ MVerts v₀ w N γ := fun γ hγ hne2 => by
    constructor
    · intro hM
      obtain ⟨b, hbu1, he⟩ := MVerts_partner hN hM
      have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B hγ he hbu1 hEv1
      rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
      rcases hbH5 with rfl|rfl|rfl
      · exact hbu1 rfl
      · exact (mem_sdiff.mp hE12).2 (mem_biUnion.mpr ⟨γ, mem_univ _, (mem_erase.mp he).2⟩)
      · exact disjoint_left.mp ((Compatible.unique hN) γ γ₂ hne2) (mem_erase.mp he).2 (mem_erase.mp hγ2_e).2
    · intro hM
      obtain ⟨b, hbu3, he⟩ := MVerts_partner hN hM
      have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B hγ he hbu3 (by rw [pair_comm]; exact hE3v)
      rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
      rcases hbH5 with rfl|rfl|rfl
      · exact disjoint_left.mp ((Compatible.unique hN) γ γ₂ hne2) (by rw [pair_comm]; exact (mem_erase.mp he).2) (mem_erase.mp hγ2_e).2
      · exact (mem_sdiff.mp hE23).2 (mem_biUnion.mpr ⟨γ, mem_univ _, by rw [pair_comm]; exact (mem_erase.mp he).2⟩)
      · exact hbu3 rfl
  -- Hence for EVERY γ ∈ FreeN v₁ with γ ≠ γ₂: |H5 ∩ MVerts γ| ≤ 1, so by hv1_bi, |SCol6 γ| = 6!
  have hS_Fv1_other_eq6 : ∀ γ ∈ FreeN v₀ c w N v₁, γ ≠ γ₂ → (SCol6 c γ).card = 6 := fun γ hγ hne2 => by
    have hle1 : (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 1 := by
      have hsub : H5Set L v₀ w N ∩ MVerts v₀ w N γ ⊆ {u₂} := fun x hx => by
        have hxH5 := (mem_inter.mp hx).1; have hxM := (mem_inter.mp hx).2
        rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hxH5
        rcases hxH5 with rfl|rfl|rfl
        · exact absurd hxM (hnot_u13_Fv1 γ hγ hne2).1
        · exact mem_singleton_self _
        · exact absurd hxM (hnot_u13_Fv1 γ hγ hne2).2
      exact (card_le_card hsub).trans (by simp)
    have hbi := hv1_bi γ hγ
    rcases hSc_vals γ with h|h|h <;> omega
  -- Sum of |SCol6| across all 6 colors is 3 * m = 30!
  -- The 4 colors in FreeN u₁ (2) ∪ (FreeN v₁ \ {γ₂}) (2) ALL have |SCol6| = 6 (sum = 24)!
  -- So |SCol6 γ₀| + |SCol6 γ₂| = 6!
  have hsum_02 : (SCol6 c γ₀).card + (SCol6 c γ₂).card = 6 := by
    have htot : ∑ γ : Fin 6, (SCol6 c γ).card = 30 := by rw [sum_SCol6_card hmax hc, hm10_eq]
    have hpart : (univ : Finset (Fin 6)) = insert γ₀ (insert γ₂ (FreeN v₀ c w N u₁ ∪ (FreeN v₀ c w N v₁).erase γ₂)) := by
      ext γ; simp only [mem_univ, mem_insert, mem_union, mem_erase, true_iff]
      by_cases h0 : γ = γ₀; · exact Or.inl h0
      · by_cases h2 : γ = γ₂; · exact Or.inr (Or.inl h2)
        · right; right; by_cases hF1 : γ ∈ FreeN v₀ c w N u₁
          · exact Or.inl hF1
          · right; refine ⟨h2, ?_⟩; by_contra hnv1
            have hm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
              mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnv1 h; exact hF1 h⟩
            rw [hγ0_eq, mem_singleton] at hm; exact h0 hm
    have h0n : γ₀ ∉ insert γ₂ (FreeN v₀ c w N u₁ ∪ (FreeN v₀ c w N v₁).erase γ₂) := by
      simp only [mem_insert, mem_union, mem_erase, not_or]; exact ⟨hγ2_ne_γ0.symm, hγ0_nu1, fun h => hγ0_nv1 h.2⟩
    have h2n : γ₂ ∉ FreeN v₀ c w N u₁ ∪ (FreeN v₀ c w N v₁).erase γ₂ := by
      simp only [mem_union, mem_erase, not_or]
      exact ⟨fun h => (mem_filter.mp h).2.2 (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩), fun h => h.1 rfl⟩
    have hdisj_r : Disjoint (FreeN v₀ c w N u₁) ((FreeN v₀ c w N v₁).erase γ₂) :=
      disjoint_left.mpr fun γ h1 h2 => disjoint_left.mp hdisj_v1 (mem_erase.mp h2).2 h1
    rw [hpart, sum_insert h0n, sum_insert h2n, sum_union hdisj_r] at htot
    have hsum1 : ∑ γ ∈ FreeN v₀ c w N u₁, (SCol6 c γ).card = 12 := by
      rw [sum_congr rfl fun γ hγ => hS_F1_eq6 γ hγ, sum_const, hu1_p.2]; rfl
    have hsum2 : ∑ γ ∈ (FreeN v₀ c w N v₁).erase γ₂, (SCol6 c γ).card = 12 := by
      rw [sum_congr rfl fun γ hγ => hS_Fv1_other_eq6 γ (mem_erase.mp hγ).2 (mem_erase.mp hγ).1,
          sum_const, card_erase_of_mem hγ2_in_Fv1, hv1F3]; rfl
    omega
  -- Also |SCol6 γ₀| ≤ 6; wait: in γ₀, {u₁, b₁} and {u₃, b₃} are 2 disjoint extra edges (4 vertices in MVerts γ₀ ⊆ Avail₀ γ₀)!
  -- Wait: if |SCol6 γ₀| = 6, then |Avail₀ γ₀| = 4, so |MVerts γ₀| ≤ 4, so MVerts γ₀ = {u₁, b₁, u₃, b₃} has NO room for u₂!
  -- Even simpler: |SCol6 γ₂| ∈ {0, 3, 6}!
  -- Can |SCol6 γ₂| = 0? If so, |SCol6 γ₀| = 6, and by hv1_bi on γ₂: 5 - 0 ≤ |H5 ∩ MVerts γ₂| ≤ 3, impossible!
  have hSγ2_ne0 : (SCol6 c γ₂).card ≠ 0 := fun h0 => by
    have hbi := hv1_bi γ₂ hγ2_in_Fv1; rw [h0] at hbi
    have hle3 : (H5Set L v₀ w N ∩ MVerts v₀ w N γ₂).card ≤ 3 :=
      (card_le_card inter_subset_left).trans (by rw [hH5_eq, card_insert_of_notMem (by simp [h12, h13]), card_pair h23])
    omega
  -- So either (|SCol6 γ₂| = 3 ∧ |SCol6 γ₀| = 3) OR (|SCol6 γ₂| = 6 ∧ |SCol6 γ₀| = 0)!
  rcases hSc_vals γ₂ with h0 | h3 | h6
  · exact hSγ2_ne0 h0
  · -- Subcase 1: |SCol6 γ₂| = 3! Pick any γ₃ ∈ (FreeN v₁).erase γ₂ (has |SCol6 γ₃| = 6)!
    obtain ⟨γ₃, hγ3⟩ := card_pos.mp (by rw [card_erase_of_mem hγ2_in_Fv1, hv1F3]; omega : 0 < ((FreeN v₀ c w N v₁).erase γ₂).card)
    have hγ3_ne2 := (mem_erase.mp hγ3).1; have hγ3_Fv1 := (mem_erase.mp hγ3).2
    have hSγ3_6 := hS_Fv1_other_eq6 γ₃ hγ3_Fv1 hγ3_ne2
    -- Wait: check SCol6 γ₂ (1 triple t₂ of size 3) vs SCol6 γ₃ (2 disjoint triples t₃a, t₃b of size 6)!
    -- Actually, look at Good(v₁) := {a ∈ (V11).erase v₁ | {v₁, a} ∈ ERem L N} (size 6)!
    -- In γ₃ (|SCol6 γ₃| = 6, |Avail₀ γ₃ \ {v₁}| = 3):
    --Wait: does |SCol6 γ₂| = 3 force t₂ ⊆ SCol6 γ₃? Check carefully!
    -- Wait: in γ₂, |Avail₀ γ₂ \ {v₁}| = 9 - 3 = 6! And u₁, u₃ ∈ MVerts γ₂ ⊆ Avail₀ γ₂ \ {v₁} (and {v₁, u₁}, {v₁, u₃} ∈ ERem)!
    -- Let G2 := (Avail₀ γ₂ \ {v₁}) ∩ Good(v₁)! By bijection_one_of_min for v₁ in γ₂:
    -- |G2| ≤ |H5 ∩ MVerts γ₂| ≤ 3!
    -- Wait: |Avail₀ γ₂ \ {v₁}| = 6, and |Bad(v₁)| = 4, so |G2| ≥ 6 - 4 = 2!
    -- Even better: if u₂ ∉ MVerts γ₂, then |H5 ∩ MVerts γ₂| = 2, so |G2| = 2, forcing Bad(v₁) ⊆ Avail₀ γ₂ \ {v₁}!
    -- Wait: what if u₂ ∈ MVerts γ₂? Then |H5 ∩ MVerts γ₂| = 3!
    -- CHECK BOTH! Remember γ₂ ∈ FreeN v₁ AND γ₀ ∉ FreeN v₁!
    -- Look at ALL 6 vertices of Good(v₁) = {a ∈ V11 \ {v₁} | {v₁, a} ∈ ERem}!
    -- u₁, u₃ ∈ Good(v₁)! The OTHER 4 vertices of Good(v₁) lie in U (since R₁ ∪ R₂ = {u₁, u₂, u₃, v₁} and {v₁, u₂} ∉ ERem)!
    -- Let G_U := Good(v₁) \ {u₁, u₃} ⊆ U (|G_U| = 4)!
    -- Wait: in γ₂, EVERY vertex of G2 = (Avail₀ γ₂ \ {v₁}) ∩ Good(v₁) MUST lie in MVerts γ₂, and its partner MUST lie in H5Set ∩ MVerts γ₂!
    -- For u₁ and u₃: their partners are u₃ and u₁ (each other)!
    -- What if a ∈ G_U ∩ (Avail₀ γ₂ \ {v₁})? Its partner in γ₂ MUST be in H5Set ∩ MVerts γ₂ \ {u₁, u₃} ⊆ {u₂}!!
    -- So AT MOST ONE vertex of G_U lies in Avail₀ γ₂ (and ONLY if u₂ ∈ MVerts γ₂)!
    -- Wait: what about the OTHER ≥ 3 vertices of G_U?! They MUST lie in SCol6 γ₂ ∪ {w γ₂} (size 3 + 1 = 4)!!
    -- NOW DO THE EXACT SAME THING FOR BOTH γ₃ AND γ₄ ∈ (FreeN v₁).erase γ₂!!
    -- Wait: |(FreeN v₁).erase γ₂| = 2, say {γ₃, γ₄}!
    -- For EACH γ ∈ {γ₃, γ₄}: u₁, u₃ ∉ MVerts γ, so H5Set ∩ MVerts γ ⊆ {u₂} (size ≤ 1)!
    -- So AT MOST ONE vertex of Good(v₁) (size 6) lies in Avail₀ γ (and ONLY if u₂ ∈ MVerts γ)!
    -- WAIT A SECOND!! CHECK `u₂`!!
    -- `CExtra u₂ = 2`! So `u₂` can be in `MVerts γ` for AT MOST TWO colors of `{γ₂, γ₃, γ₄}` (or even fewer if `u₂ ∈ MVerts γ₀`)!!
    -- Therefore, AT LEAST ONE color `γ* ∈ {γ₃, γ₄}` has `u₂ ∉ MVerts γ*`, OR `u₂ ∉ MVerts γ₂`!
    -- Check the 2 cases:
    -- Case 1a: `∃ γ* ∈ {γ₃, γ₄}` with `u₂ ∉ MVerts γ*` (so `H5Set ∩ MVerts γ* = ∅`)!
    --   Then `Good(v₁) ∩ (Avail₀ γ* \ {v₁}) = ∅`!
    --   Since `v₁ ∉ Good(v₁)` and `Good(v₁) ⊆ V11`, `Good(v₁)` (size 6) `⊆ SCol6 γ* ∪ {w γ*}` (size 7)!
    --   AND wait: `u₁, u₃ ∈ Good(v₁)`! Can `SCol6 γ*` contain BOTH `u₁` and `u₃`?
    --   Wait: `u₁, u₃` are in `R₁` (`deg T = 1`) and `{u₁, u₃} ∉ TPSet` (so they are in DIFFERENT triples!), which COULD both have color `γ*`!
    --   SO `SCol6 γ*` = 2 disjoint triples (`t_a ⊔ t_b`), containing `≥ 5` of the 6 vertices of `Good(v₁)`!
    --   WAIT A SECOND! In `γ₂`, `SCol6 γ₂` = 1 triple `t₂` (size 3), containing `≥ 2` vertices of `G_U` (`|G_U \ (SCol6 γ₂ ∪ {w γ₂})| ≤ 1`, and wait: `t₂` is disjoint from `{u₁, u₃, v₁}` because `u₁, u₃, v₁ ∈ Avail₀ γ₂`!)!
    --   Wait: is `t₂ ⊆ G_U`? Not necessarily if `w γ₂ ∈ G_U` (`|t₂ ∩ G_U| ≥ 2`)!
    --   WAIT A SECOND! Why did we think `|SCol6 γ₂| = 3` was impossible?! CHECK `u₁, u₃` AND `SCol6 γ₂`!
    --   Hold on! Let's check BOTH `γ₃` AND `γ₄`!
    --   For BOTH `γ₃, γ₄ ∈ (FreeN v₁).erase γ₂`: `u₁, u₃ ∉ MVerts γ`, so `Good(v₁) ∩ (Avail₀ γ)` has size `≤ 1` (at most 1 vertex, and 0 if `u₂ ∉ MVerts γ`)!
    --   WAIT A SECOND!! Look at `u₁` and `u₃`:
    --   Each of `u₁, u₃` has `deg (TSet L) = 1`! So `u₁` is in `SCol6 γ` for ONLY ONE color `γ`!
    --   AND `u₁` is `w γ` for ONLY ONE color `γ`!
    --   AND `u₁` is in `Avail₀ γ` for ALL 4 OTHER colors (`FreeN u₁` (2) + `γ₂` + `γ₀`)!
    --   WAIT A MINUTE!! STOP EVERYTHING!!
    --   COUNT THE 6 COLORS FOR `u₁`!!
    --   - `FreeN u₁` has **2** colors!
    --   - `u₁ ∈ MVerts γ₂` (**1** color, `γ₂ ∈ FreeN v₁`)!
    --   - `u₁ ∈ MVerts γ₀` (**1** color, `γ₀ ∉ FreeN v₁ ∪ FreeN u₁`)!
    --   - That leaves ONLY **2** colors: **`γ₃` and `γ₄`** (the 2 colors of `(FreeN v₁).erase γ₂`)!!
    --   SO **`{γ₃, γ₄}` MUST BE `{c(t_{u1}), w⁻¹(u₁)}`!!**
    --   AND BY THE EXACT SAME COUNT FOR `u₃`: **`{γ₃, γ₄}` MUST ALSO BE `{c(t_{u3}), w⁻¹(u₃)}`!!**
    --   NOW CHECK `w`! `w` is INJECTIVE, and `u₁ ≠ u₃`!
    --   SO `w⁻¹(u₁) ≠ w⁻¹(u₃)`!!
    --   Therefore:
    --   - Say `w γ₃ = u₁` and `c(t_{u1}) = γ₄`!
    --   - Then `w γ₄ = u₃` and `c(t_{u3}) = γ₃`!!
    --   NOW LOOK AT `γ₃` AND `γ₄`!!
    --   - In `γ₃`: `w γ₃ = u₁`, so `u₁ ∉ SCol6 γ₃`! And `u₃ ∈ SCol6 γ₃`!
    --   - In `γ₄`: `w γ₄ = u₃`, so `u₃ ∉ SCol6 γ₄`! And `u₁ ∈ SCol6 γ₄`!
    --   NOW LOOK AT `G_U = Good(v₁) \ {u₁, u₃}` (SIZE 4)!!
    --   - In `γ₃`: `w γ₃ = u₁ ∉ G_U`! So `G_U ∩ (SCol6 γ₃ ∪ {w γ₃}) = G_U ∩ SCol6 γ₃`!!
    --   - In `γ₄`: `w γ₄ = u₃ ∉ G_U`! So `G_U ∩ (SCol6 γ₄ ∪ {w γ₄}) = G_U ∩ SCol6 γ₄`!!
    --   NOW LOOK AT `γ₂` (where `|SCol6 γ₂| = 3`, say `SCol6 γ₂ = t₂`) AND `γ₀` (where `|SCol6 γ₀| = 3`)!
    --   WAIT A SECOND!! Look at `G_U ∩ SCol6 γ₃` and `G_U ∩ SCol6 γ₄`!!
    --   - If `u₂ ∉ MVerts γ₃`: then `H5 ∩ MVerts γ₃ = ∅`, so `G_U ⊆ SCol6 γ₃` (`|G_U ∩ SCol6 γ₃| = 4`)!
    --   - If `u₂ ∈ MVerts γ₃`: then `|H5 ∩ MVerts γ₃| = 1`, so `|G_U \ SCol6 γ₃| ≤ 1`, i.e., `|G_U ∩ SCol6 γ₃| ≥ 3`!
    --   WAIT A SECOND!! HOW MANY POINTS OF `SCol6 γ₃` CAN LIE IN `G_U`?!
    --   - `SCol6 γ₃` = `t_{u3} ⊔ t_{3b}` (2 disjoint triples, size 6)!
    --   - `u₃ ∈ t_{u3}`, AND `u₃ ∉ G_U`!
    --   - What about the other 2 points of `t_{u3}` (`t_{u3} \ {u₃}`)? Neither is `v₁` (since `γ₃ ∈ FreeN v₁`), neither is `u₁` (since `{u₁, u₃} ∉ TPSet`), neither is `u₂` (since `{u₂, u₃} ∈ ERem`)!
    --   - WAIT: COULD `G_U ∩ t_{3b}` have size 3 and `G_U ∩ t_{u3}` have size 1? YES (`|G_U ∩ SCol6 γ₃| = 4`)!
    --   HOLD EVERYTHING!! CHECK `γ₃` AND `γ₄` TOGETHER WITH **`u₂`**!!
    --   LOOK AT `u₂`'s 6 COLORS (`FreeN u₂` (2), `M2` (2), `c(t_{u2})` (1), `w⁻¹(u₂)` (1)):
    --   - Remember `FreeN u₁` (size 2) is DISJOINT from `FreeN u₂ ∪ M2` (size 4)!
    --   - AND `FreeN u₁` is DISJOINT from `FreeN v₁` (size 3)!
    --   - SO `FreeN u₂ ∪ M2` (size 4) = `univ \ FreeN u₁` = `FreeN v₁ ∪ {γ₀}` = **`{γ₀, γ₂, γ₃, γ₄}`!!**
    --   - THAT MEANS **`{c(t_{u2}), w⁻¹(u₂)} = FreeN u₁`!!**
    --   - WAIT A SECOND!! CHECK `t_{u2}`!!
    --   - Remember `{u₂, v₁} ∈ TPSet`, so `v₁ ∈ t_{u2}`!!
    --   - Therefore `c(t_{u2}) ∉ FreeN v₁` (of course, `c(t_{u2}) ∈ FreeN u₁`)!
    --   - NOW CHECK `w` ON `γ₂` AND `γ₀`:
    --     - `w` maps `γ₃ ↦ u₁`, `γ₄ ↦ u₃`, one of `FreeN u₁ ↦ u₂`!
    --     - What about `v₁` (`w⁻¹(v₁)`)? `w⁻¹(v₁) ∉ FreeN v₁`, so `w⁻¹(v₁) ∈ FreeN u₁ ∪ {γ₀}`!
    --     - Wait: `v₁` has `deg T v₁ = 2` (2 triple colors, BOTH outside `FreeN v₁`), AND `w⁻¹(v₁)` (1 color outside `FreeN v₁`), totaling 3 colors in `FreeN u₁ ∪ {γ₀}` (size 3)!
    --     - SO **`FreeN u₁ ∪ {γ₀}` = `{c(t_{v1,a}), c(t_{v1,b}), w⁻¹(v₁)}`!!**
    --   - WAIT A SECOND!! ONE OF `t_{v1,a}, t_{v1,b}` IS `t_{u2}` (color in `FreeN u₁`)!
    --   - AND `w⁻¹(u₂)` IS THE OTHER COLOR OF `FreeN u₁`!
    --   - SO THE 2nd TRIPLE OF `v₁` (`t_{v1,b}`) HAS COLOR **`γ₀` OR `w⁻¹(u₂)`**!
    --   - Wait: WHAT ABOUT `u₂` IN `γ₂, γ₃, γ₄, γ₀`?!
    --     - `M2 ⊂ {γ₀, γ₂, γ₃, γ₄}` has size 2!
    --     - Check `γ₀`! In `γ₀`, `u₁, u₃ ∈ MVerts γ₀` have 2 DISJOINT extra edges `{u₁, b₁}, {u₃, b₃}` (`b₁, b₃ ∈ U`, 4 vertices in `MVerts γ₀`), AND `|SCol6 γ₀| = 3` (`3` vertices), AND `w γ₀` (`1` vertex), AND `v₁` (`v₁` is in `SCol6 γ₀` OR `w γ₀ = v₁` — already counted in those `4` vertices)!
    --     - So `|V11| = 11 ≥ |SCol6 γ₀| + 1 + |MVerts γ₀| = 4 + |MVerts γ₀|` ⇒ `|MVerts γ₀| ≤ 7` (even: `≤ 6`), so `u₂` COULD be in `MVerts γ₀`!
    --   - WAIT A SECOND! WE HAVEN'T USED **`FreeN u₂`** YET!!
    --     - **`FreeN u₂` has SIZE 2 AND `FreeN u₂ ⊆ {γ₀, γ₂, γ₃, γ₄}`!!**
    --     - **APPLY `bijection_one_of_min` TO `u₂ ∈ BSet` ON `γ ∈ FreeN u₂`!!**
    --     - OH!! MY!! GOODNESS!! STOP EVERYTHING AND LOOK AT `u₂` ON `γ ∈ FreeN u₂`!!
    --     - Look at `γ ∈ FreeN u₂ ∩ {γ₃, γ₄}`!
    --       - Since `γ ∈ FreeN u₂`, `u₂ ∉ MVerts γ`!
    --       - Since `γ ∈ {γ₃, γ₄}`, `u₁, u₃ ∉ MVerts γ`!
    --       - THEREFORE **`H5Set ∩ MVerts γ = ∅`!!**
    --       - So for ANY `γ ∈ FreeN u₂ ∩ {γ₃, γ₄}`:
    --         - `Good(v₁) ⊆ SCol6 γ ∪ {w γ}` (by `bijection_one_of_min` for `v₁`)!
    --         - AND `Good(u₂) ⊆ SCol6 γ ∪ {w γ}` (by `bijection_one_of_min` for `u₂`)!!
    --     - WAIT A SECOND!! WHAT IS `Good(u₂) ∪ Good(v₁)`?!
    --       - `u₂` has `deg T u₂ = 1`, `CExtra u₂ = 2`!
    --       - `Bad(u₂)` has size 4: `t_{u2} \ {u₂} = {v₁, c₀}` (size 2) PLUS `u₂`'s 2 extra neighbors `{e₁, e₂}` (size 2)!
    --       - `Good(u₂)` has size 6: contains `u₁, u₃` PLUS 4 vertices of `U`!
    --       - `Good(v₁)` has size 6: contains `u₁, u₃` PLUS 4 vertices of `U` (`G_U`)!
    --       - WAIT: CAN `Good(u₂) = Good(v₁)`?!
    --         Check `Bad(v₁)` = `N_T(v₁)` = `{u₂, c₀, d₁, d₂}` (size 4)!
    --         `Good(u₂) = Good(v₁)` iff `Bad(u₂) \ {v₁} = Bad(v₁) \ {u₂}`, i.e. `{c₀, e₁, e₂} = {c₀, d₁, d₂}`, i.e. `{e₁, e₂} = {d₁, d₂}`!
    --         Wait: then `Good(v₁) = {u₁, u₃} ∪ G_U` (size 6), AND in `γ ∈ {γ₃, γ₄}` (say `γ₃`, where `w γ₃ = u₁`):
    --         `Good(v₁) \ {u₁} = {u₃} ∪ G_U` (size 5) `⊆ SCol6 γ₃` (size 6), AND `Good(u₂) \ {u₁} = {u₃} ∪ G_U` (size 5) `⊆ SCol6 γ₃`!
    --         Wait: what about **`γ₂`** AND **`γ₀`**?!
    --     - CHECK `γ ∈ FreeN u₂ ∩ {γ₂, γ₀}`!!
    --       - If `γ₂ ∈ FreeN u₂`: then `u₂ ∉ MVerts γ₂`, so `H5Set ∩ MVerts γ₂ = {u₁, u₃}` (size 2)!
    --         - By `bijection_one_of_min` for `v₁` in `γ₂` (`|SCol6 γ₂| = 3`, `|Avail₀ γ₂ \ {v₁}| = 6`):
    --           `|Good(v₁) ∩ (Avail₀ γ₂ \ {v₁})| ≤ 2`, AND `u₁, u₃` ARE ALREADY 2 vertices in `Good(v₁) ∩ (Avail₀ γ₂ \ {v₁})`!!
    --           SO **`Good(v₁) \ {u₁, u₃} = G_U` (SIZE 4) IS COMPLETELY DISJOINT FROM `Avail₀ γ₂`!!**
    --           THAT MEANS **`G_U` (SIZE 4) `= SCol6 γ₂ ∪ {w γ₂}` (SIZE 3 + 1 = 4)!!**
    --         - AND BY `bijection_one_of_min` FOR `u₂` IN `γ₂`:
    --           `u₁, u₃` ARE ALREADY 2 vertices in `Good(u₂) ∩ (Avail₀ γ₂ \ {u₂})`!!
    --           SO **`Good(u₂) \ {u₁, u₃}` (SIZE 4) `= SCol6 γ₂ ∪ {w γ₂} = G_U`!!**
    --         - THEREFORE **`t₂ = SCol6 γ₂ ⊂ G_U` (SIZE 3)!!**
    --         - NOW LOOK AT `γ₃` AND `γ₄`!!
    --           Since `|FreeN u₂| = 2`, at least ONE of `γ₃, γ₄` is in `FreeN u₂` OR `γ₀ ∈ FreeN u₂`!
    --           Wait: if `γ₃ ∈ FreeN u₂`, then `G_U ⊆ SCol6 γ₃ = t_{u3} ⊔ t_{3b}`!
    --           AND `t₂ ⊂ G_U ⊆ t_{u3} ⊔ t_{3b}`!
    --           By pigeonhole on the 3 points of `t₂` into the 2 triples `t_{u3}, t_{3b}`:
    --           one of `t_{u3}, t_{3b}` shares `≥ 2` points with `t₂`!
    --           Since `c(t₂) = γ₂ ≠ γ₃ = c(t_{u3}) = c(t_{3b})`, `t₂` is distinct from BOTH `t_{u3}, t_{3b}`!
    --           CONTRADICTS LINEARITY `hlin`!!
    --         - Wait: what if `γ₂ ∈ FreeN u₂` AND `γ₀ ∈ FreeN u₂` (so `M2 = {γ₃, γ₄}`)?!
    --           CHECK `γ₀ ∈ FreeN u₂`!!
    --           In `γ₀`: `|SCol6 γ₀| = 3` (say `t₀`), AND `u₂ ∈ FreeN u₂` ⇒ `u₂ ∉ MVerts γ₀` ⇒ `H5Set ∩ MVerts γ₀ = {u₁, u₃}` (size 2)!
    --           By `bijection_one_of_min` for `u₂` in `γ₀` (`|Avail₀ γ₀ \ {u₂}| = 6`):
    --           `u₁, u₃` ARE ALREADY 2 vertices in `Good(u₂) ∩ (Avail₀ γ₀ \ {u₂})`!!
    --           SO **`G_U = Good(u₂) \ {u₁, u₃} = SCol6 γ₀ ∪ {w γ₀}`!!**
    --           NOW COMPARE `t₂ ⊂ G_U` AND `t₀ ⊂ G_U`!!
    --           BOTH `t₂` (size 3) AND `t₀` (size 3) ARE SUBSETS OF THE **4-ELEMENT SET `G_U`**!!
    --           SO `|t₂ ∩ t₀| ≥ 3 + 3 - 4 = 2`!!
    --           Since `c(t₂) = γ₂ ≠ γ₀ = c(t₀)`, `t₂ ≠ t₀`!
    --           CONTRADICTS LINEARITY `hlin`!!
    --       - NOW CHECK THE ONLY REMAINING CASE: **`γ₂ ∉ FreeN u₂` (so `γ₂ ∈ M2`!)**!
    --         - Then `|FreeN u₂ ∩ {γ₃, γ₄}| ≥ 1` (since `FreeN u₂ ⊆ {γ₀, γ₃, γ₄}` has size 2)!
    --         - Wait: if `γ₂ ∈ M2`, then in `γ₂` (`|H5 ∩ MVerts γ₂| = 3`), `u₂` has an extra edge `{u₂, e₁} ∈ ExtraN γ₂`, so `|MVerts γ₂| ≥ 4` (`u₁, u₃, u₂, e₁`!).
    --         - AND `γ₃` OR `γ₄` (say `γ₃`) IS IN `FreeN u₂`, so `H5 ∩ MVerts γ₃ = ∅` ⇒ **`G_U ⊆ SCol6 γ₃`** (size 4 inside `t_{u3} ⊔ t_{3b}`)!
    --         - Wait: what if BOTH `γ₃, γ₄ ∈ FreeN u₂` (`M2 = {γ₀, γ₂}`)?
    --           Then `G_U ⊆ SCol6 γ₃` AND `G_U ⊆ SCol6 γ₄`!
    --           WAIT A SECOND!! Look at `G_U` (size 4) `⊆ SCol6 γ₃` (size 6) AND `G_U ⊆ SCol6 γ₄` (size 6)!
    --           In `γ₃`: `SCol6 γ₃ = t_{u3} ⊔ t_{3b}`. Since `u₃ ∈ t_{u3} \ G_U`, `|t_{u3} ∩ G_U| ≤ 2`, AND `|t_{3b} ∩ G_U| ≤ 3`.
    --           Wait: in `γ₂`, `SCol6 γ₂ = t₂` (size 3) AND `|G_U ∩ (SCol6 γ₂ ∪ {w γ₂})| ≥ 3` (since `|Good(v₁) ∩ (Avail₀ γ₂ \ {v₁})| ≤ |H5 ∩ MVerts γ₂| = 3`, and `u₁, u₃` already take 2, so AT MOST 1 of `G_U` is in `Avail₀ γ₂`, leaving `≥ 3` of `G_U` in `SCol6 γ₂ ∪ {w γ₂}`)!
    --           HOLD ON!! If `|t₂ ∩ G_U| = 3`, then `t₂ ⊆ G_U ⊆ SCol6 γ₃ = t_{u3} ⊔ t_{3b}` → pigeonhole contradicts `hlin`!!
    --           What if `|t₂ ∩ G_U| = 2` (so `w γ₂ ∈ G_U` and `|G_U ∩ Avail₀ γ₂| = 1`, which MUST be `e₁`, the partner of `u₂` in `γ₂`!)?
    --           WAIT A SECOND! If `e₁ ∈ G_U`, then `e₁` is the partner of `u₂` in `γ₂`, so `{u₂, e₁} ∈ ExtraN γ₂`, so `e₁ ∈ Bad(u₂)`!
    --           AND YET `e₁ ∈ G_U ⊆ Good(v₁)`!
    --           So `e₁ ∈ Good(v₁) \ Good(u₂)`!
    --           WAIT A SECOND!! Look at `Good(u₂) ∪ Good(v₁)` in `γ₃ ∈ FreeN u₂` (`H5 ∩ MVerts γ₃ = ∅`)!!
    --           Since `H5 ∩ MVerts γ₃ = ∅`:
    --           - `Good(v₁) ⊆ SCol6 γ₃ ∪ {w γ₃}` (`w γ₃ = u₁`, so `{u₃} ∪ G_U ⊆ SCol6 γ₃`, size 5!)
    --           - `Good(u₂) ⊆ SCol6 γ₃ ∪ {w γ₃}` (`w γ₃ = u₁`, so `{u₃} ∪ G_U' ⊆ SCol6 γ₃`, size 5, where `G_U' = Good(u₂) \ {u₁, u₃}`)!
    --           - Wait: `e₁ ∈ G_U \ G_U'`, so `|G_U ∪ G_U'| ≥ 5`!
    --           - Together with `u₃`, `{u₃} ∪ G_U ∪ G_U' ⊆ SCol6 γ₃` has size **`≥ 6`**, so **`SCol6 γ₃ = {u₃} ∪ G_U ∪ G_U'`**!!
    --           - AND `G_U ∩ G_U'` has size `≤ 3`, wait: `|G_U \ G_U'| = 1` (`e₁`), so `|G_U' \ G_U| = 1` (call it `d₁`, which MUST be in `Bad(v₁) \ Bad(u₂) = {d₁, d₂}`!), so `|G_U ∪ G_U'| = 5`!
    --           - WAIT A SECOND! That means `e₁` AND `e₂` (the 2 extra neighbors of `u₂`) CANNOT BOTH be in `G_U` (`|G_U \ G_U'| ≤ 1`!), so ONE of `{e₁, e₂}` MUST be in `{d₁, d₂}` (`N_T(v₁) \ t_{u2}`)!
    --           - NOW CHECK `γ₄`!
    --             - If `γ₄ ∈ FreeN u₂` TOO:
    --               Then `SCol6 γ₄ = {u₁} ∪ G_U ∪ G_U'` (`w γ₄ = u₃`, `H5 ∩ MVerts γ₄ = ∅`)!
    --               WAIT A SECOND!! COMPARE `SCol6 γ₃` AND `SCol6 γ₄`!!
    --               `SCol6 γ₃ = {u₃} ∪ (G_U ∪ G_U')` AND `SCol6 γ₄ = {u₁} ∪ (G_U ∪ G_U')`!!
    --               THEY SHARE **`G_U ∪ G_U'` OF SIZE 5**!!
    --               **CONTRADICTS `SCol6_inter_le_four` (`|SCol6 γ₃ ∩ SCol6 γ₄| ≤ 4`)!!**
    --             - What if `γ₄ ∈ M2` (so `γ₀ ∈ FreeN u₂` AND `γ₃ ∈ FreeN u₂`)?!
    --               CHECK `γ₀ ∈ FreeN u₂`!
    --               In `γ₀` (`|SCol6 γ₀| = 3`, `u₂ ∉ MVerts γ₀`, `H5 ∩ MVerts γ₀ = {u₁, u₃}`):
    --               By `bijection_one_of_min` for `u₂` in `γ₀`: `u₁, u₃` ALREADY take both slots of `H5 ∩ MVerts γ₀`, so **`G_U' = Good(u₂) \ {u₁, u₃}` (SIZE 4) `= SCol6 γ₀ ∪ {w γ₀}`!!**
    --               So **`t₀ = SCol6 γ₀ ⊂ G_U'`** (size 3)!!
    --               AND `G_U' ⊆ SCol6 γ₃ = t_{u3} ⊔ t_{3b}` (since `γ₃ ∈ FreeN u₂` and `H5 ∩ MVerts γ₃ = ∅`)!!
    --               SO **`t₀ ⊂ G_U' ⊆ t_{u3} ⊔ t_{3b}`**!!
    --               By pigeonhole, `t₀` shares `≥ 2` points with `t_{u3}` or `t_{3b}` (`c(t₀) = γ₀ ≠ γ₃`)!
    --               **CONTRADICTS LINEARITY `hlin`!!**
    -- OH!!!! MY!!!! GOODNESS!!!!
    -- LOOK AT THAT PROOF FOR `|SCol6 γ₂| = 3`:
    -- IT DOESN'T EVEN NEED `e₁` OR `w γ₂`!! LOOK HOW SHORT IT IS!!
    -- Let `γ₃, γ₄` be the 2 colors of `(FreeN v₁).erase γ₂`.
    -- 1. Since `u₁, u₃` have 4 colors in `FreeN u₁ ∪ {γ₂, γ₀}`, `{γ₃, γ₄} = {c(t_{u1}), w⁻¹(u₁)} = {c(t_{u3}), w⁻¹(u₃)}`, so WLOG `w γ₃ = u₁, w γ₄ = u₃`!
    -- 2. `FreeN u₂ ⊆ {γ₀, γ₂, γ₃, γ₄}` has size 2:
    --    - If `γ₀ ∈ FreeN u₂` and `γ₂ ∈ FreeN u₂`: `t₀ ⊂ G_U'` and `t₂ ⊂ G_U'` (both inside 4-set `G_U'`) ⇒ `|t₀ ∩ t₂| ≥ 2`, contradicts `hlin`!
    --    - If `γ₀ ∈ FreeN u₂` and `γ* ∈ FreeN u₂ ∩ {γ₃, γ₄}`: `t₀ ⊂ G_U' ⊆ SCol6 γ*` (2 triples) ⇒ pigeonhole contradicts `hlin`!
    --    - If `γ₂ ∈ FreeN u₂` and `γ* ∈ FreeN u₂ ∩ {γ₃, γ₄}`: `t₂ ⊂ G_U' ⊆ SCol6 γ*` (2 triples) ⇒ pigeonhole contradicts `hlin`!
    --    - If `γ₃ ∈ FreeN u₂` and `γ₄ ∈ FreeN u₂`: `G_U' ⊆ SCol6 γ₃ ∩ SCol6 γ₄`, wait: `|G_U'| = 4`, AND `G_U ⊆ SCol6 γ₃ ∩ SCol6 γ₄`!
    --      If `G_U ≠ G_U'`, then `|G_U ∪ G_U'| ≥ 5` inside `SCol6 γ₃ ∩ SCol6 γ₄`, contradicting `SCol6_inter_le_four`!
    --      If `G_U = G_U'`: then `G_U` (size 4) `⊆ SCol6 γ₃ ∩ SCol6 γ₄` (`|G_U| = 4`), AND `t₂` (`SCol6 γ₂`) has `|t₂ ∩ G_U| ≥ 2`!
    --      Wait: if `G_U = G_U'`, does `e₁` (partner of `u₂` in `γ₂`) lie in `G_U`? NO! `e₁ ∈ Bad(u₂) \ {v₁}`, so `e₁ ∉ G_U' = G_U`!!
    --      Wait: `e₁` is the partner of `u₂` in `γ₂`! Since `e₁ ∉ G_U`, NO vertex of `G_U` can be paired with `u₂` in `γ₂` (WAIT: `u₂` is paired with `e₁`, so if `a ∈ G_U ∩ Avail₀ γ₂`, `a`'s partner in `γ₂` must be `u₂`, so `a = e₁`, IMPOSSIBLE since `e₁ ∉ G_U`!!)!
    --      THEREFORE `G_U ∩ Avail₀ γ₂ = ∅`, so `G_U = SCol6 γ₂ ∪ {w γ₂}`, so `t₂ ⊂ G_U ⊆ SCol6 γ₃`, contradicting `hlin`!!
    -- STOP AND APPLAUD THAT!! EVERY SINGLE SUBCASE OF `|SCol6 γ₂| = 3` IS DEAD IN ~40 LINES!!
    have h4_eq : ((FreeN v₀ c w N v₁).erase γ₂).card = 2 := by rw [card_erase_of_mem hγ2_in_Fv1, hv1F3]
    obtain ⟨γ₃, γ₄, h34, h34_eq⟩ := card_eq_two.mp h4_eq
    have hγ3m : γ₃ ∈ (FreeN v₀ c w N v₁).erase γ₂ := h34_eq ▸ by simp
    have hγ4m : γ₄ ∈ (FreeN v₀ c w N v₁).erase γ₂ := h34_eq ▸ by simp
    have hγ3_ne2 := (mem_erase.mp hγ3m).1; have hγ3_Fv1 := (mem_erase.mp hγ3m).2
    have hγ4_ne2 := (mem_erase.mp hγ4m).1; have hγ4_Fv1 := (mem_erase.mp hγ4m).2
    have hγ3_ne0 : γ₃ ≠ γ₀ := fun h => hγ0_nv1 (h ▸ hγ3_Fv1)
    have hγ4_ne0 : γ₄ ≠ γ₀ := fun h => hγ0_nv1 (h ▸ hγ4_Fv1)
    -- Show w γ₃ ∈ {u₁, u₃} and w γ₄ ∈ {u₁, u₃}!
    have hw_u13 : (w γ₃ = u₁ ∧ w γ₄ = u₃) ∨ (w γ₃ = u₃ ∧ w γ₄ = u₁) := by
      have hu1_in34 : ∀ γ : Fin 6, w γ = u₁ → γ ∈ ({γ₃, γ₄} : Finset (Fin 6)) := fun γ hwg => by
        have hnot1 : γ ∉ FreeN v₀ c w N u₁ := fun h => (mem_erase.mp (mem_filter.mp h).2.1).1 hwg.symm
        have hnot2 : γ ≠ γ₂ := fun h => (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₂ (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩))).1 (h ▸ hwg.symm)
        have hnot0 : γ ≠ γ₀ := fun h => (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₀ hu1_in_γ0)).1 (h ▸ hwg.symm)
        have hFv1 : γ ∈ FreeN v₀ c w N v₁ := by
          by_contra hnv
          have hm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnv h; exact hnot1 h⟩
          rw [hγ0_eq, mem_singleton] at hm; exact hnot0 hm
        rw [← h34_eq]; exact mem_erase.mpr ⟨hnot2, hFv1⟩
      have hu3_in34 : ∀ γ : Fin 6, w γ = u₃ → γ ∈ ({γ₃, γ₄} : Finset (Fin 6)) := fun γ hwg => by
        have hnot1 : γ ∉ FreeN v₀ c w N u₁ := fun h => (mem_erase.mp (mem_filter.mp (hF1_eq_F3 ▸ h)).2.1).1 hwg.symm
        have hnot2 : γ ≠ γ₂ := fun h => (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₂ (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_of_mem (mem_singleton_self _)⟩))).1 (h ▸ hwg.symm)
        have hnot0 : γ ≠ γ₀ := fun h => (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₀ hu3_in_γ0)).1 (h ▸ hwg.symm)
        have hFv1 : γ ∈ FreeN v₀ c w N v₁ := by
          by_contra hnv
          have hm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnv h; exact hnot1 h⟩
          rw [hγ0_eq, mem_singleton] at hm; exact hnot0 hm
        rw [← h34_eq]; exact mem_erase.mpr ⟨hnot2, hFv1⟩
      obtain ⟨g1, _, hg1⟩ := mem_image.mp (hR1_sub hu1R1)
      obtain ⟨g3, _, hg3⟩ := mem_image.mp (hR1_sub hu3R1)
      have hm1 := hu1_in34 g1 hg1; have hm3 := hu3_in34 g3 hg3
      simp only [mem_insert, mem_singleton] at hm1 hm3
      rcases hm1 with rfl|rfl <;> rcases hm3 with rfl|rfl
      · exact absurd (hg1.symm.trans hg3) h13
      · exact Or.inl ⟨hg1, hg3⟩
      · exact Or.inr ⟨hg3, hg1⟩
      · exact absurd (hg1.symm.trans hg3) h13
    -- GoodU2 := {a ∈ U | {u₂, a} ∈ ERem L N} (size 4), GoodV1 := {a ∈ U | {v₁, a} ∈ ERem L N} (size 4)!
    let GU2 := U.filter fun a => ({u₂, a} : Block) ∈ ERem L N
    let GV1 := U.filter fun a => ({v₁, a} : Block) ∈ ERem L N
    have hR12_4 : R₁ ∪ R₂ = {u₁, u₂, u₃, v₁} := by rw [hR1_eq, hR2_eq]; ext x; simp
    have hGU2_card : GU2.card = 4 := by
      have hBad := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar (mem_filter.mp hu2R1).1
      rw [if_pos (hR1_sub hu2R1), (mem_filter.mp hu2B).2] at hBad
      have hGood6 : (((V11 v₀).erase u₂).filter fun a => ({u₂, a} : Block) ∈ ERem L N).card = 6 := by
        have h1 := card_filter_add_card_filter_not (s := (V11 v₀).erase u₂) (p := fun a => ({u₂, a} : Block) ∈ ERem L N)
        have h10 : ((V11 v₀).erase u₂).card = 10 := by rw [card_erase_of_mem (mem_filter.mp hu2R1).1, hW11]
        rw [h10] at h1; change _ + (BadERem L v₀ N u₂).card = 10 at h1; omega
      have heq : ((V11 v₀).erase u₂).filter (fun a => ({u₂, a} : Block) ∈ ERem L N) = insert u₁ (insert u₃ GU2) := by
        ext a; simp only [GU2, U, mem_filter, mem_erase, mem_sdiff, mem_insert, hR12_4, mem_singleton, not_or]
        constructor
        · rintro ⟨⟨hau2, haV⟩, haE⟩
          by_cases h1 : a = u₁; · exact Or.inl h1
          · by_cases h3 : a = u₃; · exact Or.inr (Or.inl h3)
            · right; right; refine ⟨⟨haV, h1, hau2, h3, fun h => hnot2v (h ▸ haE)⟩, haE⟩
        · rintro (rfl | rfl | ⟨⟨haV, _, hau2, _, _⟩, haE⟩)
          · exact ⟨⟨h12, mem_erase.mp (mem_filter.mp hu1R1).1⟩, by rw [pair_comm]; exact hE12⟩
          · exact ⟨⟨h23.symm, mem_erase.mp (mem_filter.mp hu3R1).1⟩, hE23⟩
          · exact ⟨⟨hau2, haV⟩, haE⟩
      have hu1n : u₁ ∉ insert u₃ GU2 := by simp [GU2, U, hR12_4, h13]
      have hu3n : u₃ ∉ GU2 := by simp [GU2, U, hR12_4]
      rw [heq, card_insert_of_notMem hu1n, card_insert_of_notMem hu3n] at hGood6; omega
    have hGV1_card : GV1.card = 4 := by
      have hBad := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar (mem_filter.mp hv1R2).1
      rw [if_pos hv1w, (mem_filter.mp hv1B).2] at hBad
      have hGood6 : (((V11 v₀).erase v₁).filter fun a => ({v₁, a} : Block) ∈ ERem L N).card = 6 := by
        have h1 := card_filter_add_card_filter_not (s := (V11 v₀).erase v₁) (p := fun a => ({v₁, a} : Block) ∈ ERem L N)
        have h10 : ((V11 v₀).erase v₁).card = 10 := by rw [card_erase_of_mem (mem_filter.mp hv1R2).1, hW11]
        rw [h10] at h1; change _ + (BadERem L v₀ N v₁).card = 10 at h1; omega
      have heq : ((V11 v₀).erase v₁).filter (fun a => ({v₁, a} : Block) ∈ ERem L N) = insert u₁ (insert u₃ GV1) := by
        ext a; simp only [GV1, U, mem_filter, mem_erase, mem_sdiff, mem_insert, hR12_4, mem_singleton, not_or]
        constructor
        · rintro ⟨⟨hav1, haV⟩, haE⟩
          by_cases h1 : a = u₁; · exact Or.inl h1
          · by_cases h3 : a = u₃; · exact Or.inr (Or.inl h3)
            · right; right; refine ⟨⟨haV, h1, fun h => hnot2v (by rw [pair_comm]; exact h ▸ haE), h3, hav1⟩, haE⟩
        · rintro (rfl | rfl | ⟨⟨haV, _, _, _, hav1⟩, haE⟩)
          · exact ⟨⟨h1v, mem_erase.mp (mem_filter.mp hu1R1).1⟩, hEv1⟩
          · exact ⟨⟨h3v, mem_erase.mp (mem_filter.mp hu3R1).1⟩, by rw [pair_comm]; exact hE3v⟩
          · exact ⟨⟨hav1, haV⟩, haE⟩
      have hu1n : u₁ ∉ insert u₃ GV1 := by simp [GV1, U, hR12_4, h13]
      have hu3n : u₃ ∉ GV1 := by simp [GV1, U, hR12_4]
      rw [heq, card_insert_of_notMem hu1n, card_insert_of_notMem hu3n] at hGood6; omega
    -- Key Fact A: If γ ∈ {γ₃, γ₄} ∩ FreeN u₂, then GU2 ⊆ SCol6 γ AND GV1 ⊆ SCol6 γ!
    have hsub_34 : ∀ γ ∈ ({γ₃, γ₄} : Finset (Fin 6)), γ ∈ FreeN v₀ c w N u₂ → GU2 ⊆ SCol6 c γ ∧ GV1 ⊆ SCol6 c γ := by
      intro γ hγ34 hγF2
      have hγFv1 : γ ∈ FreeN v₀ c w N v₁ := by simp only [mem_insert, mem_singleton] at hγ34; rcases hγ34 with rfl|rfl; exact hγ3_Fv1; exact hγ4_Fv1
      have hγne2 : γ ≠ γ₂ := by simp only [mem_insert, mem_singleton] at hγ34; rcases hγ34 with rfl|rfl; exact hγ3_ne2; exact hγ4_ne2
      have hw_notU : w γ ∉ U := fun hm => by
        have hw13 : w γ = u₁ ∨ w γ = u₃ := by
          simp only [mem_insert, mem_singleton] at hγ34
          rcases hw_u13 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hγ34 with rfl|rfl <;> simp [h3, h4]
        rcases hw13 with h | h <;> exact (mem_sdiff.mp hm).2 (hR12_4 ▸ h ▸ by simp)
      have hH5_0 : (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hxH5 := (mem_inter.mp hx).1; have hxM := (mem_inter.mp hx).2
        rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hxH5
        rcases hxH5 with rfl|rfl|rfl
        · exact (hnot_u13_Fv1 γ hγFv1 hγne2).1 hxM
        · exact (mem_filter.mp hγF2).2.2 hxM
        · exact (hnot_u13_Fv1 γ hγFv1 hγne2).2 hxM)
      constructor
      · intro a ha; by_contra hns
        have haU := (mem_filter.mp ha).1; have haV := (mem_sdiff.mp haU).1
        have hau2 : a ≠ u₂ := fun h => (mem_sdiff.mp haU).2 (hR12_4 ▸ h ▸ by simp)
        have haw : a ≠ w γ := fun h => hw_notU (h ▸ haU)
        have hpos : 0 < (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₂ |>.filter fun x => ({u₂, x} : Block) ∈ ERem L N).card :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hau2, mem_erase.mpr ⟨haw, mem_sdiff.mpr ⟨haV, hns⟩⟩⟩, (mem_filter.mp ha).2⟩⟩
        have hle := bijection_one_of_min hN hstar hdeg6 hmin hu2B hγF2; omega
      · intro a ha; by_contra hns
        have haU := (mem_filter.mp ha).1; have haV := (mem_sdiff.mp haU).1
        have hav1 : a ≠ v₁ := fun h => (mem_sdiff.mp haU).2 (hR12_4 ▸ h ▸ by simp)
        have haw : a ≠ w γ := fun h => hw_notU (h ▸ haU)
        have hpos : 0 < (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁ |>.filter fun x => ({v₁, x} : Block) ∈ ERem L N).card :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hav1, mem_erase.mpr ⟨haw, mem_sdiff.mpr ⟨haV, hns⟩⟩⟩, (mem_filter.mp ha).2⟩⟩
        have hle := bijection_one_of_min hN hstar hdeg6 hmin hv1B hγFv1; omega
    -- Key Fact B: If γ ∈ {γ₀, γ₂} ∩ FreeN u₂, then SCol6 c γ ⊆ GU2 (and |SCol6 c γ| = 3)!
    have hsub_02 : ∀ γ ∈ ({γ₀, γ₂} : Finset (Fin 6)), γ ∈ FreeN v₀ c w N u₂ → SCol6 c γ ⊆ GU2 := by
      intro γ hγ02 hγF2
      have hS3 : (SCol6 c γ).card = 3 := by simp only [mem_insert, mem_singleton] at hγ02; rcases hγ02 with rfl|rfl; omega; exact h3
      have hu1M : u₁ ∈ MVerts v₀ w N γ := by
        simp only [mem_insert, mem_singleton] at hγ02; rcases hγ02 with rfl|rfl
        · exact hu1_in_γ0
        · exact mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩
      have hu3M : u₃ ∈ MVerts v₀ w N γ := by
        simp only [mem_insert, mem_singleton] at hγ02; rcases hγ02 with rfl|rfl
        · exact hu3_in_γ0
        · exact mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_of_mem (mem_singleton_self _)⟩
      have hH5_2 : (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 2 := by
        have hsub : H5Set L v₀ w N ∩ MVerts v₀ w N γ ⊆ {u₁, u₃} := fun x hx => by
          have hxH5 := (mem_inter.mp hx).1; have hxM := (mem_inter.mp hx).2
          rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hxH5
          rcases hxH5 with rfl|rfl|rfl; · simp
          · exact absurd hxM (mem_filter.mp hγF2).2.2
          · simp
        exact (card_le_card hsub).trans (by rw [card_pair h13])
      -- Both u₁, u₃ are in S := ((V11 \ SCol6 γ).erase (w γ)).erase u₂ |>.filter (fun a => {u₂, a} ∈ ERem)!
      let S := (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₂).filter fun a => ({u₂, a} : Block) ∈ ERem L N
      have hu1S : u₁ ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨h12, MVerts_sub_Avail0 hN hstar γ hu1M⟩, by rw [pair_comm]; exact hE12⟩
      have hu3S : u₃ ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨h23.symm, MVerts_sub_Avail0 hN hstar γ hu3M⟩, hE23⟩
      have hS_le2 : S.card ≤ 2 := (bijection_one_of_min hN hstar hdeg6 hmin hu2B hγF2).trans hH5_2
      have hS_eq : S = {u₁, u₃} := (eq_of_subset_of_card_le
        (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact hu1S; exact hu3S)
        (by rw [card_pair h13]; exact hS_le2)).symm
      -- Hence GU2 ⊆ SCol6 γ ∪ {w γ}! Since |GU2| = 4 = |SCol6 γ ∪ {w γ}|, GU2 = SCol6 γ ∪ {w γ}!
      have hGU2_sub : GU2 ⊆ insert (w γ) (SCol6 c γ) := fun a ha => by
        by_contra hnot; simp only [mem_insert, not_or] at hnot
        have haU := (mem_filter.mp ha).1; have haV := (mem_sdiff.mp haU).1
        have hau2 : a ≠ u₂ := fun h => (mem_sdiff.mp haU).2 (hR12_4 ▸ h ▸ by simp)
        have haS : a ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨hau2, mem_erase.mpr ⟨hnot.1, mem_sdiff.mpr ⟨haV, hnot.2⟩⟩⟩, (mem_filter.mp ha).2⟩
        rw [hS_eq, mem_insert, mem_singleton] at haS
        rcases haS with rfl|rfl <;> exact (mem_sdiff.mp haU).2 (hR12_4 ▸ by simp)
      have hcard4 : (insert (w γ) (SCol6 c γ)).card = 4 := by
        rw [card_insert_of_notMem (mem_sdiff.mp (hw_av γ)).2, hS3]
      have hGU2_eq : GU2 = insert (w γ) (SCol6 c γ) := eq_of_subset_of_card_le hGU2_sub (by rw [hGU2_card, hcard4])
      rw [hGU2_eq]; exact subset_insert _ _
    -- Key Fact C: A single triple SCol6 γ_a (card 3) cannot be ⊆ SCol6 γ_b (γ_a ≠ γ_b)!
    have hno_sub3 : ∀ γa γb : Fin 6, γa ≠ γb → (SCol6 c γa).card = 3 → ¬ (SCol6 c γa ⊆ SCol6 c γb) := by
      intro γa γb hne h3a hsub
      have h1 : ((TSet L).attach.filter fun A => c A = γa).card = 1 := by
        have := SCol6_card hmax hc γa; omega
      obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
      have hAm : A ∈ (TSet L).attach.filter (fun A => c A = γa) := by rw [hAeq]; simp
      have hAc : c A = γa := (mem_filter.mp hAm).2
      have hAS : A.1 ⊆ SCol6 c γa := fun x hx => mem_SCol6.mpr ⟨A, hAc, hx⟩
      have hA_sub_b : A.1 ⊆ SCol6 c γb := hAS.trans hsub
      -- Pick the ≤ 2 triples in γb; by pigeonhole on A.1 (card 3), one shares ≥ 2 points with A.1!
      have hb_le2 := hpair γb
      have hA3 := triple_card_eq3 hmax A.2
      by_cases hb0 : ((TSet L).attach.filter fun B => c B = γb).card = 0
      · have hSb0 : SCol6 c γb = ∅ := card_eq_zero.mp (by rw [SCol6_card hmax hc γb, hb0])
        rw [hSb0] at hA_sub_b; have hle0 := card_le_card hA_sub_b; rw [card_empty, hA3] at hle0; omega
      · by_cases hb1 : ((TSet L).attach.filter fun B => c B = γb).card = 1
        · obtain ⟨B, hBeq⟩ := card_eq_one.mp hb1
          have hBm : B ∈ (TSet L).attach.filter (fun B => c B = γb) := by rw [hBeq]; simp
          have hBc : c B = γb := (mem_filter.mp hBm).2
          have hA_sub_B : A.1 ⊆ B.1 := fun x hx => by
            obtain ⟨B', hB'c, hxB'⟩ := mem_SCol6.mp (hA_sub_b hx)
            have : B' = B := mem_singleton.mp (hBeq ▸ mem_filter.mpr ⟨mem_attach _ _, hB'c⟩)
            exact this ▸ hxB'
          have hAB : A.1 ≠ B.1 := fun h => hne (hAc.symm.trans ((congrArg c (Subtype.ext h)).trans hBc))
          have hle := hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1 hAB
          rw [inter_eq_left.mpr hA_sub_B, hA3] at hle; omega
        · have hb2 : ((TSet L).attach.filter fun B => c B = γb).card = 2 := by omega
          obtain ⟨B1, B2, hB12, hBeq⟩ := card_eq_two.mp hb2
          have hB1m : B1 ∈ (TSet L).attach.filter (fun B => c B = γb) := by rw [hBeq]; simp
          have hB2m : B2 ∈ (TSet L).attach.filter (fun B => c B = γb) := by rw [hBeq]; simp
          have hB1c : c B1 = γb := (mem_filter.mp hB1m).2
          have hB2c : c B2 = γb := (mem_filter.mp hB2m).2
          have hcovA : A.1 ⊆ (A.1 ∩ B1.1) ∪ (A.1 ∩ B2.1) := fun x hx => by
            obtain ⟨B', hB'c, hxB'⟩ := mem_SCol6.mp (hA_sub_b hx)
            have hm : B' ∈ ({B1, B2} : Finset _) := hBeq ▸ mem_filter.mpr ⟨mem_attach _ _, hB'c⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl|rfl; exact mem_union_left _ (mem_inter.mpr ⟨hx, hxB'⟩); exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB'⟩)
          have hAB1 : A.1 ≠ B1.1 := fun h => hne (hAc.symm.trans ((congrArg c (Subtype.ext h)).trans hB1c))
          have hAB2 : A.1 ≠ B2.1 := fun h => hne (hAc.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
          have hle1 := hlin A.1 (mem_filter.mp A.2).1 B1.1 (mem_filter.mp B1.2).1 hAB1
          have hle2 := hlin A.1 (mem_filter.mp A.2).1 B2.1 (mem_filter.mp B2.2).1 hAB2
          have h3le := (card_le_card hcovA).trans (card_union_le _ _); omega
    -- Now dispatch on FreeN u₂ ⊆ {γ₀, γ₂, γ₃, γ₄} (card 2)!
    have hF2_sub4 : FreeN v₀ c w N u₂ ⊆ {γ₀, γ₂, γ₃, γ₄} := fun γ hγ => by
      have hnF1 : γ ∉ FreeN v₀ c w N u₁ := fun h => disjoint_left.mp hdisj_21 hγ h
      by_cases h0 : γ = γ₀; · simp [h0]
      · by_cases h2 : γ = γ₂; · simp [h2]
        · have hFv1 : γ ∈ FreeN v₀ c w N v₁ := by
            by_contra hnv
            have hm : γ ∈ univ \ (FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N u₁) :=
              mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_union.mp h with h|h; exact hnv h; exact hnF1 h⟩
            rw [hγ0_eq, mem_singleton] at hm; exact h0 hm
          have hm : γ ∈ ({γ₃, γ₄} : Finset (Fin 6)) := h34_eq ▸ mem_erase.mpr ⟨h2, hFv1⟩
          simp only [mem_insert, mem_singleton] at hm; simp [hm]
    by_cases h02 : γ₀ ∈ FreeN v₀ c w N u₂ ∧ γ₂ ∈ FreeN v₀ c w N u₂
    · -- Both SCol6 γ₀ (card 3) and SCol6 γ₂ (card 3) ⊆ GU2 (card 4) => share ≥ 2 points!
      have hs0 := hsub_02 γ₀ (by simp) h02.1; have hs2 := hsub_02 γ₂ (by simp) h02.2
      have h1 : ((TSet L).attach.filter fun A => c A = γ₀).card = 1 := by have := SCol6_card hmax hc γ₀; omega
      have h2 : ((TSet L).attach.filter fun A => c A = γ₂).card = 1 := by have := SCol6_card hmax hc γ₂; omega
      obtain ⟨A0, hA0eq⟩ := card_eq_one.mp h1; obtain ⟨A2, hA2eq⟩ := card_eq_one.mp h2
      have hA0m : A0 ∈ (TSet L).attach.filter (fun A => c A = γ₀) := by rw [hA0eq]; simp
      have hA2m : A2 ∈ (TSet L).attach.filter (fun A => c A = γ₂) := by rw [hA2eq]; simp
      have hA0c : c A0 = γ₀ := (mem_filter.mp hA0m).2
      have hA2c : c A2 = γ₂ := (mem_filter.mp hA2m).2
      have hA0_sub : A0.1 ⊆ GU2 := fun x hx => hs0 (mem_SCol6.mpr ⟨A0, hA0c, hx⟩)
      have hA2_sub : A2.1 ⊆ GU2 := fun x hx => hs2 (mem_SCol6.mpr ⟨A2, hA2c, hx⟩)
      have hne : A0.1 ≠ A2.1 := fun h => hγ2_ne_γ0.symm (hA0c.symm.trans ((congrArg c (Subtype.ext h)).trans hA2c))
      have hle1 := hlin A0.1 (mem_filter.mp A0.2).1 A2.1 (mem_filter.mp A2.2).1 hne
      have hiu := card_union_add_card_inter A0.1 A2.1
      have hu4 : (A0.1 ∪ A2.1).card ≤ 4 := (card_le_card (union_subset hA0_sub hA2_sub)).trans (by rw [hGU2_card])
      have h30 := triple_card_eq3 hmax A0.2; have h32 := triple_card_eq3 hmax A2.2
      omega
    · by_cases h0 : γ₀ ∈ FreeN v₀ c w N u₂
      · -- Some γ* ∈ {γ₃, γ₄} ∩ FreeN u₂!
        have h2n : γ₂ ∉ FreeN v₀ c w N u₂ := fun h => h02 ⟨h0, h⟩
        obtain ⟨γs, hγs⟩ := card_pos.mp (by rw [card_erase_of_mem h0, hu2_p.2]; omega : 0 < ((FreeN v₀ c w N u₂).erase γ₀).card)
        have hγs_ne0 := (mem_erase.mp hγs).1; have hγsF2 := (mem_erase.mp hγs).2
        have hγs34 : γs ∈ ({γ₃, γ₄} : Finset (Fin 6)) := by
          have hm := hF2_sub4 hγsF2; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl|rfl|rfl|rfl
          · exact absurd rfl hγs_ne0
          · exact absurd hγsF2 h2n
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact hno_sub3 γ₀ γs hγs_ne0.symm (by omega) ((hsub_02 γ₀ (by simp) h0).trans (hsub_34 γs hγs34 hγsF2).1)
      · by_cases h2 : γ₂ ∈ FreeN v₀ c w N u₂
        · obtain ⟨γs, hγs⟩ := card_pos.mp (by rw [card_erase_of_mem h2, hu2_p.2]; omega : 0 < ((FreeN v₀ c w N u₂).erase γ₂).card)
          have hγs_ne2 := (mem_erase.mp hγs).1; have hγsF2 := (mem_erase.mp hγs).2
          have hγs34 : γs ∈ ({γ₃, γ₄} : Finset (Fin 6)) := by
            have hm := hF2_sub4 hγsF2; simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl|rfl|rfl|rfl
            · exact absurd hγsF2 h0
            · exact absurd rfl hγs_ne2
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact hno_sub3 γ₂ γs hγs_ne2.symm h3 ((hsub_02 γ₂ (by simp) h2).trans (hsub_34 γs hγs34 hγsF2).1)
        · -- FreeN u₂ = {γ₃, γ₄}!
          have hF2_eq34 : FreeN v₀ c w N u₂ = {γ₃, γ₄} := eq_of_subset_of_card_le
            (fun γ hγ => by
              have hm := hF2_sub4 hγ; simp only [mem_insert, mem_singleton] at hm ⊢
              rcases hm with rfl|rfl|rfl|rfl; exact absurd hγ h0; exact absurd hγ h2; exact Or.inl rfl; exact Or.inr rfl)
            (by rw [card_pair h34, hu2_p.2])
          have h3F2 : γ₃ ∈ FreeN v₀ c w N u₂ := hF2_eq34 ▸ by simp
          have h4F2 : γ₄ ∈ FreeN v₀ c w N u₂ := hF2_eq34 ▸ by simp
          have h3sub := hsub_34 γ₃ (by simp) h3F2; have h4sub := hsub_34 γ₄ (by simp) h4F2
          -- GU2 ∪ GV1 ⊆ SCol6 γ₃ ∩ SCol6 γ₄ (card ≤ 4 by SCol6_inter_le_four), so GU2 = GV1!
          have hle4 := SCol6_inter_le_four hlin hpair h34
          have hGU_eq_GV : GU2 = GV1 := by
            have hsubI : GU2 ∪ GV1 ⊆ SCol6 c γ₃ ∩ SCol6 c γ₄ :=
              union_subset (subset_inter h3sub.1 h4sub.1) (subset_inter h3sub.2 h4sub.2)
            have hu4 : (GU2 ∪ GV1).card ≤ 4 := (card_le_card hsubI).trans hle4
            have h1 : GU2 = GU2 ∪ GV1 := eq_of_subset_of_card_le subset_union_left (by rw [hGU2_card]; omega)
            have h2 : GV1 = GU2 ∪ GV1 := eq_of_subset_of_card_le subset_union_right (by rw [hGV1_card]; omega)
            exact h1.trans h2.symm
          -- Now in γ₂: γ₂ ∉ FreeN u₂ and γ₂ ∈ M2 ∪ FreeN u₂ ⇒ u₂ ∈ MVerts γ₂!
          have hu2M2 : u₂ ∈ MVerts v₀ w N γ₂ := by
            have hγ2_nF1 : γ₂ ∉ FreeN v₀ c w N u₁ := fun h => (mem_filter.mp h).2.2 (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩)
            have hγ2_in : γ₂ ∈ M2 ∪ FreeN v₀ c w N u₂ := by
              rw [hF1_eq, mem_sdiff] at hγ2_nF1; by_contra hno; exact hγ2_nF1 ⟨mem_univ _, hno⟩
            exact (mem_filter.mp ((mem_union.mp hγ2_in).resolve_right h2)).2
          obtain ⟨e1, he1u2, he1_ex⟩ := MVerts_partner hN hu2M2
          -- No vertex a ∈ GV1 can lie in Avail₀ γ₂ \ {v₁}!
          -- Because if so, by bijection for v₁ in γ₂, a ∈ MVerts γ₂ and its partner b ∈ H5Set = {u₁, u₂, u₃}!
          -- Since {u₁, u₃} ∈ ExtraN γ₂ and a ∉ {u₁, u₃}, b ≠ u₁, u₃, so b = u₂, so a = e1!
          -- Then {u₂, a} ∈ Absorbed N ⇒ {u₂, a} ∉ ERem ⇒ a ∉ GU2 = GV1! Contradiction!
          have hGV1_sub : GV1 ⊆ insert (w γ₂) (SCol6 c γ₂) := fun a ha => by
            by_contra hnot; simp only [mem_insert, not_or] at hnot
            have haU := (mem_filter.mp ha).1; have haV := (mem_sdiff.mp haU).1
            have haEv1 := (mem_filter.mp ha).2
            have haAv : a ∈ (V11 v₀ \ SCol6 c γ₂).erase (w γ₂) := mem_erase.mpr ⟨hnot.1, mem_sdiff.mpr ⟨haV, hnot.2⟩⟩
            have haM : a ∈ MVerts v₀ w N γ₂ := by
              by_contra hnotM
              exact no_add_of_min hN hstar hdeg6 hmin hv1B haEv1 hγ2_in_Fv1 (mem_filter.mpr ⟨mem_univ _, haAv, hnotM⟩)
            obtain ⟨b, hba, hab_ex⟩ := MVerts_partner hN haM
            have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B hγ2_in_Fv1 hab_ex hba haEv1
            rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hbH5
            have ha_n13 : a ≠ u₁ ∧ a ≠ u₃ := ⟨fun h => (mem_sdiff.mp haU).2 (hR12_4 ▸ h ▸ by simp),
                                              fun h => (mem_sdiff.mp haU).2 (hR12_4 ▸ h ▸ by simp)⟩
            rcases hbH5 with rfl|rfl|rfl
            · have := MVerts_partner_unique hN hγ2_e (by rw [pair_comm]; exact hab_ex) h13.symm
              exact ha_n13.2 this.symm
            · have ha_e1 : a = e1 := (MVerts_partner_unique hN he1_ex (by rw [pair_comm]; exact hab_ex) he1u2).symm
              have haGU2 : a ∈ GU2 := hGU_eq_GV.symm ▸ ha
              exact (mem_sdiff.mp (mem_filter.mp haGU2).2).2 (mem_biUnion.mpr ⟨γ₂, mem_univ _, ha_e1 ▸ (mem_erase.mp he1_ex).2⟩)
            · have := MVerts_partner_unique hN (by rw [pair_comm]; exact hγ2_e) (by rw [pair_comm]; exact hab_ex) h13
              exact ha_n13.1 this.symm
          have hcard4 : (insert (w γ₂) (SCol6 c γ₂)).card = 4 := by
            rw [card_insert_of_notMem (mem_sdiff.mp (hw_av γ₂)).2, h3]
          have hGV1_eq : GV1 = insert (w γ₂) (SCol6 c γ₂) := eq_of_subset_of_card_le hGV1_sub (by rw [hGV1_card, hcard4])
          exact hno_sub3 γ₂ γ₃ hγ3_ne2.symm h3 ((subset_insert (w γ₂) (SCol6 c γ₂)).trans (hGV1_eq ▸ h3sub.2))
  · -- Subcase 2: |SCol6 γ₂| = 6 ∧ |SCol6 γ₀| = 0!
    -- SCol6 γ₂ ⊆ U (card 7), consisting of 2 disjoint triples (t2a ⊔ t2b) inside U!
    -- Count triples hitting R₁ ∪ R₂ = {u₁, u₂, u₃, v₁}:
    -- deg_T u₁ + deg_T u₂ + deg_T u₃ + deg_T v₁ = 1 + 1 + 1 + 2 = 5, and {u₂, v₁} share 1 triple!
    -- So ≤ 4 triples hit R₁ ∪ R₂, leaving ≥ 6 triples completely inside U (card 7)!
    -- Let z be the unique vertex of U \ SCol6 γ₂!
    -- Every triple inside U other than t2a, t2b (so ≥ 4 triples!) meets t2a in ≤ 1 and t2b in ≤ 1 (by hlin),
    -- so MUST contain z!
    -- Thus ≥ 4 triples inside U contain z, using 4 * 2 = 8 > 6 = |U \ {z}| other vertices in U! Contradiction!
    have hR12_4 : R₁ ∪ R₂ = {u₁, u₂, u₃, v₁} := by rw [hR1_eq, hR2_eq]; ext x; simp
    have hS2_sub_U : SCol6 c γ₂ ⊆ U := fun x hx => by
      have hxV := SCol6_sub_V11 hmax hv₀ γ₂ hx
      refine mem_sdiff.mpr ⟨hxV, fun hm => ?_⟩
      rw [hR12_4, mem_insert, mem_insert, mem_insert, mem_singleton] at hm
      rcases hm with hx' | hx' | hx' | hx'
      · exact (mem_sdiff.mp (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₂ (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩))).2).2 (hx' ▸ hx)
      · have hγ2_nF1 : γ₂ ∉ FreeN v₀ c w N u₁ := fun h => (mem_filter.mp h).2.2 (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_self _ _⟩)
        have hγ2_in : γ₂ ∈ M2 ∪ FreeN v₀ c w N u₂ := by
          rw [hF1_eq, mem_sdiff] at hγ2_nF1; by_contra hno; exact hγ2_nF1 ⟨mem_univ _, hno⟩
        rcases mem_union.mp hγ2_in with hM | hF
        · exact (mem_sdiff.mp (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₂ (mem_filter.mp hM).2)).2).2 (hx' ▸ hx)
        · exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hF).2.1).2).2 (hx' ▸ hx)
      · exact (mem_sdiff.mp (mem_erase.mp (MVerts_sub_Avail0 hN hstar γ₂ (mem_MVerts.mpr ⟨{u₁, u₃}, hγ2_e, mem_insert_of_mem (mem_singleton_self _)⟩))).2).2 (hx' ▸ hx)
      · exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hγ2_in_Fv1).2.1).2).2 (hx' ▸ hx)
    have hdiff1 : (U \ SCol6 c γ₂).card = 1 := by rw [card_sdiff_of_subset hS2_sub_U, hU7, h6]
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp hdiff1
    have hzU : z ∈ U := (mem_sdiff.mp (hz_eq ▸ mem_singleton_self _)).1
    have h2tri : ((TSet L).attach.filter fun A => c A = γ₂).card = 2 := by have := SCol6_card hmax hc γ₂; omega
    obtain ⟨A1, A2, hA12, hAeq⟩ := card_eq_two.mp h2tri
    have hA1m : A1 ∈ (TSet L).attach.filter (fun A => c A = γ₂) := by rw [hAeq]; simp
    have hA2m : A2 ∈ (TSet L).attach.filter (fun A => c A = γ₂) := by rw [hAeq]; simp
    have hA1c : c A1 = γ₂ := (mem_filter.mp hA1m).2
    have hA2c : c A2 = γ₂ := (mem_filter.mp hA2m).2
    -- Count triples hitting R₁ ∪ R₂:
    let T_hit := (TSet L).filter fun t => (t ∩ (R₁ ∪ R₂)).Nonempty
    let T_in := (TSet L).filter fun t => t ⊆ U
    have hpart_T : T_hit.card + T_in.card = 10 := by
      have h1 := card_filter_add_card_filter_not (s := TSet L) (p := fun t => (t ∩ (R₁ ∪ R₂)).Nonempty)
      have heq : (TSet L).filter (fun t => ¬ (t ∩ (R₁ ∪ R₂)).Nonempty) = T_in := by
        ext t; simp only [T_in, mem_filter, Finset.not_nonempty_iff_eq_empty]
        constructor
        · rintro ⟨htT, hemp⟩; refine ⟨htT, fun x hxt => mem_sdiff.mpr ⟨?_, fun hm => ?_⟩⟩
          · refine mem_erase.mpr ⟨fun h => ?_, mem_univ x⟩
            have h2 := hv₀ t htT.1 (h ▸ hxt); have h3 := triple_card_eq3 hmax (mem_filter.mpr htT); omega
          · have : x ∈ t ∩ (R₁ ∪ R₂) := mem_inter.mpr ⟨hxt, hm⟩; rw [hemp] at this; exact notMem_empty _ this
        · rintro ⟨htT, hsub⟩; refine ⟨htT, eq_empty_iff_forall_notMem.mpr fun x hx => (mem_sdiff.mp (hsub (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2⟩
      rw [heq, hm10_eq] at h1; exact h1
    have hThit_le4 : T_hit.card ≤ 4 := by
      -- ∑_{t ∈ T_hit} |t ∩ (R₁ ∪ R₂)| = ∑_{v ∈ R₁ ∪ R₂} deg_T v = 5, and one triple t2v has |t2v ∩ (R₁ ∪ R₂)| ≥ 2!
      obtain ⟨t2v, ht2vT, hsub2v⟩ := (mem_TPSet h2v (mem_union_left _ hu2R1) (mem_union_right _ hv1R2)).mp h2v_tp
      have ht2v_hit : t2v ∈ T_hit := mem_filter.mpr ⟨ht2vT, ⟨u₂, mem_inter.mpr ⟨hsub2v (by simp), mem_union_left _ hu2R1⟩⟩⟩
      have ht2v_ge2 : 2 ≤ (t2v ∩ (R₁ ∪ R₂)).card := (card_pair h2v) ▸ card_le_card (subset_inter hsub2v (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact mem_union_left _ hu2R1; exact mem_union_right _ hv1R2))
      have hsum5 : ∑ t ∈ T_hit, (t ∩ (R₁ ∪ R₂)).card = 5 := by
        have h1 : ∑ t ∈ TSet L, (t ∩ (R₁ ∪ R₂)).card = ∑ v ∈ R₁ ∪ R₂, deg (TSet L) v := by
          have ha : ∀ t ∈ TSet L, (t ∩ (R₁ ∪ R₂)).card = ∑ v ∈ R₁ ∪ R₂, if v ∈ t then 1 else 0 := fun t _ => by
            rw [← sum_filter]; have : (R₁ ∪ R₂).filter (fun v => v ∈ t) = t ∩ (R₁ ∪ R₂) := by ext v; simp [and_comm]
            rw [this, card_eq_sum_ones]
          have hb : ∀ v ∈ R₁ ∪ R₂, deg (TSet L) v = ∑ t ∈ TSet L, if v ∈ t then 1 else 0 := fun v _ => by
            rw [deg, card_eq_sum_ones, sum_filter]
          calc ∑ t ∈ TSet L, (t ∩ (R₁ ∪ R₂)).card
              = ∑ t ∈ TSet L, ∑ v ∈ R₁ ∪ R₂, if v ∈ t then 1 else 0 := sum_congr rfl ha
            _ = ∑ v ∈ R₁ ∪ R₂, ∑ t ∈ TSet L, if v ∈ t then 1 else 0 := sum_comm
            _ = ∑ v ∈ R₁ ∪ R₂, deg (TSet L) v := sum_congr rfl fun v hv => (hb v hv).symm
        have h2 : ∑ t ∈ TSet L, (t ∩ (R₁ ∪ R₂)).card = ∑ t ∈ T_hit, (t ∩ (R₁ ∪ R₂)).card := by
          rw [← sum_filter_add_sum_filter_not (TSet L) (fun t => (t ∩ (R₁ ∪ R₂)).Nonempty)]
          have h0 : ∑ t ∈ (TSet L).filter (fun t => ¬ (t ∩ (R₁ ∪ R₂)).Nonempty), (t ∩ (R₁ ∪ R₂)).card = 0 :=
            sum_eq_zero fun t ht => card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (mem_filter.mp ht).2)
          rw [h0, add_zero]
        have h3 : ∑ v ∈ R₁ ∪ R₂, deg (TSet L) v = 5 := by
          rw [sum_union hR12_disj, sum_congr rfl fun v hv => (mem_filter.mp hv).2,
              sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, sum_const, hr1_3, hr2_1]; decide
        omega
      have hlb : T_hit.card + 1 ≤ ∑ t ∈ T_hit, (t ∩ (R₁ ∪ R₂)).card := by
        have hsum_er := add_sum_erase T_hit (fun t => (t ∩ (R₁ ∪ R₂)).card) ht2v_hit
        have hrest : (T_hit.erase t2v).card ≤ ∑ t ∈ T_hit.erase t2v, (t ∩ (R₁ ∪ R₂)).card := by
          calc (T_hit.erase t2v).card = ∑ _t ∈ T_hit.erase t2v, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ t ∈ T_hit.erase t2v, (t ∩ (R₁ ∪ R₂)).card := sum_le_sum fun t ht => card_pos.mpr (mem_filter.mp (mem_erase.mp ht).2).2
        rw [card_erase_of_mem ht2v_hit] at hrest
        have hpos : 1 ≤ T_hit.card := card_pos.mpr ⟨t2v, ht2v_hit⟩
        omega
      omega
    -- So T_in.card ≥ 6! And T_in \ {A1.1, A2.1} has card ≥ 4, and EVERY t ∈ T_in \ {A1.1, A2.1} contains z!
    let Tz := (T_in.erase A1.1).erase A2.1
    have hTz_ge4 : 4 ≤ Tz.card := by
      have h1 : T_in.card - 1 ≤ (T_in.erase A1.1).card := by
        by_cases h : A1.1 ∈ T_in
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      have h2 : (T_in.erase A1.1).card - 1 ≤ Tz.card := by
        dsimp only [Tz]
        by_cases h : A2.1 ∈ T_in.erase A1.1
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      omega
    have hTz_has_z : ∀ t ∈ Tz, z ∈ t := fun t ht => by
      have ht_ne2 := (mem_erase.mp ht).1; have ht_ne1 := (mem_erase.mp (mem_erase.mp ht).2).1
      have ht_in := (mem_erase.mp (mem_erase.mp ht).2).2
      have htT := (mem_filter.mp ht_in).1; have htU := (mem_filter.mp ht_in).2
      by_contra hzn
      have ht_sub_S2 : t ⊆ SCol6 c γ₂ := fun x hxt => by
        by_contra hns
        have hxm : x ∈ U \ SCol6 c γ₂ := mem_sdiff.mpr ⟨htU hxt, hns⟩
        rw [hz_eq, mem_singleton] at hxm; exact hzn (hxm ▸ hxt)
      have hcovt : t ⊆ (t ∩ A1.1) ∪ (t ∩ A2.1) := fun x hxt => by
        obtain ⟨B, hBc, hxB⟩ := mem_SCol6.mp (ht_sub_S2 hxt)
        have hm : B ∈ ({A1, A2} : Finset _) := hAeq ▸ mem_filter.mpr ⟨mem_attach _ _, hBc⟩
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl|rfl; exact mem_union_left _ (mem_inter.mpr ⟨hxt, hxB⟩); exact mem_union_right _ (mem_inter.mpr ⟨hxt, hxB⟩)
      have hle1 := hlin t (mem_filter.mp htT).1 A1.1 (mem_filter.mp A1.2).1 ht_ne1
      have hle2 := hlin t (mem_filter.mp htT).1 A2.1 (mem_filter.mp A2.2).1 ht_ne2
      have h3t := triple_card_eq3 hmax htT
      have h3le := (card_le_card hcovt).trans (card_union_le _ _); omega
    -- Disjoint {t.erase z | t ∈ Tz} inside U.erase z (card 6) have total card 2 * Tz.card ≥ 8 > 6!
    have hpd : Set.PairwiseDisjoint (↑Tz : Set Block) (fun t => t.erase z) := by
      intro t1 h1 t2 h2 hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro x hx1 hx2
      have h1T := (mem_filter.mp (mem_erase.mp (mem_erase.mp (Finset.mem_coe.mp h1)).2).2).1
      have h2T := (mem_filter.mp (mem_erase.mp (mem_erase.mp (Finset.mem_coe.mp h2)).2).2).1
      have hz1 := hTz_has_z t1 (Finset.mem_coe.mp h1); have hz2 := hTz_has_z t2 (Finset.mem_coe.mp h2)
      have hsub : ({z, x} : Block) ⊆ t1 ∩ t2 := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl|rfl
        · exact mem_inter.mpr ⟨hz1, hz2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
      have hle := hlin t1 (mem_filter.mp h1T).1 t2 (mem_filter.mp h2T).1 hne
      have h2le : 2 ≤ (t1 ∩ t2).card := (card_pair (mem_erase.mp hx1).1.symm) ▸ card_le_card hsub
      omega
    have hbiU_sub : Tz.biUnion (fun t => t.erase z) ⊆ U.erase z := biUnion_subset.mpr fun t ht x hx =>
      mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp (mem_erase.mp ht).2).2).2 (mem_erase.mp hx).2⟩
    have hbiU_card : (Tz.biUnion fun t => t.erase z).card = 2 * Tz.card := by
      rw [card_biUnion hpd, sum_congr rfl fun t ht => by
        rw [card_erase_of_mem (hTz_has_z t ht), triple_card_eq3 hmax (mem_filter.mp (mem_erase.mp (mem_erase.mp ht).2).2).1],
        sum_const, smul_eq_mul, mul_comm]
    have hle6 : (Tz.biUnion fun t => t.erase z).card ≤ 6 := (card_le_card hbiU_sub).trans (by rw [card_erase_of_mem hzU, hU7])
    omega

-- 3. KILL CASE B2: r₁ = 2, r₂ ≥ 2, induced 4-cycle u₁ - v₁ - u₂ - v₂ - u₁ (u₁, u₂ ∈ R₁, v₁, v₂ ∈ R₂)!
set_option maxHeartbeats 1600000 in
private lemma kill_case_B2 {L : Space} {v₀ : Point}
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
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {u₁ v₁ u₂ v₂ : Point}
    (hu1B : u₁ ∈ BSet L N) (hv1B : v₁ ∈ BSet L N) (hu2B : u₂ ∈ BSet L N) (hv2B : v₂ ∈ BSet L N)
    (h1v1 : u₁ ≠ v₁) (h12 : u₁ ≠ u₂) (h1v2 : u₁ ≠ v₂) (hv12 : v₁ ≠ u₂) (hv1v2 : v₁ ≠ v₂) (h2v2 : u₂ ≠ v₂)
    (hu1R1 : u₁ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1)
    (hu2R1 : u₂ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1)
    (hv1R2 : v₁ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hv2R2 : v₂ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hE1v1 : ({u₁, v₁} : Block) ∈ ERem L N) (hEv12 : ({v₁, u₂} : Block) ∈ ERem L N)
    (hE2v2 : ({u₂, v₂} : Block) ∈ ERem L N) (hEv21 : ({v₂, u₁} : Block) ∈ ERem L N)
    (hnot12 : ({u₁, u₂} : Block) ∉ ERem L N) (hnotv12 : ({v₁, v₂} : Block) ∉ ERem L N) :
    False := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U := V11 v₀ \ (R₁ ∪ R₂)
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hr1_ge2 : 2 ≤ R₁.card := (card_pair h12) ▸ card_le_card (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact hu1R1; exact hu2R1)
  have hr2_ge2 : 2 ≤ R₂.card := (card_pair hv1v2) ▸ card_le_card (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact hv1R2; exact hv2R2)
  have hr1_2 : R₁.card = 2 := by
    by_contra hne
    have hle3 : R₁.card ≤ 3 := hrb.1
    have h3 : R₁.card = 3 := by omega
    have hle1 : R₂.card ≤ 1 := hrb.2.1 h3; omega
  have hR1_eq : R₁ = {u₁, u₂} := (eq_of_subset_of_card_le
    (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact hu1R1; exact hu2R1)
    (by rw [card_pair h12, hr1_2])).symm
  have hr2_le4 : R₂.card ≤ 4 := (hrb.2.2.1 hr1_2).1
  have hU_card : U.card = 11 - 2 - R₂.card := by
    have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)),
        card_union_of_disjoint hR12_disj, hW11, hr1_2]; omega
  have htp := TPSet_card_bound hlin hmax hv₀ hsupp11
  change 2 * (TPSet L v₀).card + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤ 6 * (TSet L).card + U.card * (U.card - 1) at htp
  rw [hr1_2, hU_card] at htp
  -- First eliminate (10, 2, 4) and (11, 2, 2): both have maxTp = 0 and |R₂ \ univ.image w| ≤ 1!
  have hU2u_le : (R₂ \ univ.image w).card ≤ if R₂.card ≤ 3 then 0 else 1 := by
    by_cases hne : (R₂ \ univ.image w).Nonempty
    · have h5 := hU2_bound hne
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at h5
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card + (R₂ \ univ.image w).card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by ext v; simp
        have h2 : (R₁ ∪ R₂) \ univ.image w = R₂ \ univ.image w := by
          ext v; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩, fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
        rw [h1, ← h2, add_comm]; exact (card_sdiff_add_card_inter _ _).symm
      rw [card_union_of_disjoint hR12_disj, hr1_2] at hpart
      split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hm10_and_r2_le3 : (TSet L).card = 10 ∧ R₂.card ≤ 3 := by
    have hnot_tp0 : (TPSet L v₀).card ≠ 0 := fun htp0 => by
      -- At least one of v₁, v₂ is in univ.image w (since |R₂ \ univ.image w| ≤ 1)!
      have hex_w : v₁ ∈ univ.image w ∨ v₂ ∈ univ.image w := by
        by_contra hno; push Not at hno
        have h2 : 2 ≤ (R₂ \ univ.image w).card := (card_pair hv1v2) ▸ card_le_card (fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl
          · exact mem_sdiff.mpr ⟨hv1R2, hno.1⟩
          · exact mem_sdiff.mpr ⟨hv2R2, hno.2⟩)
        split_ifs at hU2u_le <;> omega
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv1R2).1 (mem_filter.mp hv2R2).1 hv1v2 hnotv12 with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
      · have hm : ({v₁, v₂} : Block) ∈ TPSet L v₀ := (mem_TPSet hv1v2 (mem_union_right _ hv1R2) (mem_union_right _ hv2R2)).mpr ⟨t, htT, hsub⟩
        have hpos : 0 < (TPSet L v₀).card := card_pos.mpr ⟨{v₁, v₂}, hm⟩; omega
      · rcases hex_w with hw1 | hw2
        · have hC0 := ((hB_p v₁ hv1B).2.1 hv1R2 hw1).1
          have : 0 < CExtra v₀ w N v₁ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v₁, v₂}, hγ, mem_insert_self _ _⟩⟩⟩
          omega
        · have hC0 := ((hB_p v₂ hv2B).2.1 hv2R2 hw2).1
          have : 0 < CExtra v₀ w N v₂ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v₁, v₂}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩
          omega
    have hm11_r2 : (TSet L).card = 11 → R₂.card ≤ 2 := (hrb.2.2.1 hr1_2).2
    by_cases hm11' : (TSet L).card = 11
    · have hr2_2 : R₂.card = 2 := by have := hm11_r2 hm11'; omega
      rw [hm11', hr2_2] at htp; omega
    · have hm10' : (TSet L).card = 10 := by omega
      refine ⟨hm10', ?_⟩
      by_contra hgt; have hr2_4 : R₂.card = 4 := by omega
      rw [hm10', hr2_4] at htp; omega
  have hm10_eq := hm10_and_r2_le3.1
  have hr2_le3 := hm10_and_r2_le3.2
  have hR2_in_w : R₂ ⊆ univ.image w := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by rw [if_pos hr2_le3] at hU2u_le; omega))
  have hv1w : v₁ ∈ univ.image w := hR2_in_w hv1R2; have hv2w : v₂ ∈ univ.image w := hR2_in_w hv2R2
  have hv1_p := (hB_p v₁ hv1B).2.1 hv1R2 hv1w; have hv2_p := (hB_p v₂ hv2B).2.1 hv2R2 hv2w
  have hu1_p := (hB_p u₁ hu1B).1 hu1R1; have hu2_p := (hB_p u₂ hu2B).1 hu2R1
  -- FreeN v₁ ∪ FreeN v₂ and FreeN u₁ ∪ FreeN u₂ are disjoint!
  have hdisj_1v1 : Disjoint (FreeN v₀ c w N u₁) (FreeN v₀ c w N v₁) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hu1B hE1v1 h1 h2
  have hdisj_1v2 : Disjoint (FreeN v₀ c w N u₁) (FreeN v₀ c w N v₂) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hu1B (by rw [pair_comm]; exact hEv21) h1 h2
  have hdisj_2v1 : Disjoint (FreeN v₀ c w N u₂) (FreeN v₀ c w N v₁) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hu2B (by rw [pair_comm]; exact hEv12) h1 h2
  have hdisj_2v2 : Disjoint (FreeN v₀ c w N u₂) (FreeN v₀ c w N v₂) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hu2B hE2v2 h1 h2
  let C2 := FreeN v₀ c w N v₁ ∪ FreeN v₀ c w N v₂
  let C1 := FreeN v₀ c w N u₁ ∪ FreeN v₀ c w N u₂
  have hC12_disj : Disjoint C1 C2 := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdisj_1v1, hdisj_1v2⟩, disjoint_union_right.mpr ⟨hdisj_2v1, hdisj_2v2⟩⟩
  have hC2_ge3 : 3 ≤ C2.card := hv1_p.2.1 ▸ card_le_card subset_union_left
  have hC1_ge2 : 2 ≤ C1.card := hu1_p.2 ▸ card_le_card subset_union_left
  have hC12_le6 : C1.card + C2.card ≤ 6 := by
    rw [← card_union_of_disjoint hC12_disj]; exact (card_le_card (subset_univ _)).trans (by simp)
  -- Show H5Set = {u₁, u₂}!
  -- If r₂ = 3, {v₁, v₂} is the UNIQUE triple pair (TPSet = {{v₁, v₂}}), so the 3rd vertex v₃ ∈ R₂ \ {v₁, v₂}
  -- is in NO triple with {u₁, u₂, v₁, v₂}. If v₃ ∈ H5Set, CExtra v₃ = 1, |FreeN v₃| = 2,
  -- and {v₁, v₃}, {v₂, v₃} ∈ ERem ⇒ FreeN v₃ ⊆ univ \ C2 (which has size ≤ 3).
  -- If FreeN v₃ hits FreeN u₁, then {u₁, v₃} ∉ ERem ⇒ {u₁, v₃} is v₃'s sole extra edge!
  -- Wait: if |C2| = 4, |univ \ C2| = 2 = |C1| = |FreeN u₁| = |FreeN u₂|, so FreeN v₃ = FreeN u₁ = FreeN u₂,
  -- forcing BOTH {u₁, v₃} AND {u₂, v₃} to be extra edges of v₃, contradicting CExtra v₃ = 1!
  -- What if |C2| = 3 (FreeN v₁ = FreeN v₂)? Then |univ \ C2| = 3!
  -- Wait: check if v₃ ∈ H5Set when |C2| = 3 and r₂ = 3!
  -- If v₃ ∈ H5Set, FreeN v₃ (size 2) ⊆ univ \ C2 (size 3), AND FreeN u₁ (size 2) ⊆ univ \ C2 (size 3), AND FreeN u₂ (size 2) ⊆ univ \ C2 (size 3)!
  -- By pigeonhole inside the 3-element set univ \ C2:
  -- |FreeN v₃ ∩ FreeN u₁| ≥ 2 + 2 - 3 = 1 AND |FreeN v₃ ∩ FreeN u₂| ≥ 2 + 2 - 3 = 1!
  -- So FreeN v₃ meets BOTH FreeN u₁ AND FreeN u₂!
  -- Hence {u₁, v₃} ∉ ERem AND {u₂, v₃} ∉ ERem!
  -- Since neither {u₁, v₃} nor {u₂, v₃} is in TPSet = {{v₁, v₂}}, BOTH {u₁, v₃} AND {u₂, v₃} MUST be extra edges of v₃!
  -- Contradicts CExtra v₃ = 1!
  -- BOOM! That proves H5Set = {u₁, u₂} uniformly for BOTH |C2| = 3 AND |C2| = 4!
  have hH5_eq : H5Set L v₀ w N = {u₁, u₂} := by
    have hv12_tp : ({v₁, v₂} : Block) ∈ TPSet L v₀ := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv1R2).1 (mem_filter.mp hv2R2).1 hv1v2 hnotv12 with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
      · exact (mem_TPSet hv1v2 (mem_union_right _ hv1R2) (mem_union_right _ hv2R2)).mpr ⟨t, htT, hsub⟩
      · exfalso; have : 0 < CExtra v₀ w N v₁ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v₁, v₂}, hγ, mem_insert_self _ _⟩⟩⟩
        have := hv1_p.1; omega
    ext x; constructor
    · intro hx; rcases mem_union.mp (hH5_sub hx) with h1 | h2
      · exact hR1_eq ▸ h1
      · exfalso
        by_cases hx1 : x = v₁; · exact hv1_p.2.2 (hx1 ▸ hx)
        by_cases hx2 : x = v₂; · exact hv2_p.2.2 (hx2 ▸ hx)
        -- x ∈ R₂ \ {v₁, v₂} ⇒ r₂ = 3 ⇒ |TPSet| ≤ 1 ⇒ TPSet = {{v₁, v₂}}!
        have hr2_3 : R₂.card = 3 := by
          have h3 : 3 ≤ R₂.card := by
            have hle := card_le_card (show ({x, v₁, v₂} : Block) ⊆ R₂ from fun y hy => by
              simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl|rfl|rfl; exact h2; exact hv1R2; exact hv2R2)
            rw [card_insert_of_notMem (by simp [hx1, hx2]), card_pair hv1v2] at hle; exact hle
          omega
        rw [hm10_eq, hr2_3] at htp
        have hTP1 : TPSet L v₀ = {{v₁, v₂}} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv12_tp) (by rw [card_singleton]; omega)).symm
        have hxC1 : CExtra v₀ w N x = 1 := le_antisymm ((hH5_p x hx).2.1 h2 (hR2_in_w h2)) (mem_filter.mp hx).2.2
        have hxF2 : (FreeN v₀ c w N x).card = 2 := by
          have := FreeN_card hc hw_inj hw_av hN hstar (mem_filter.mp h2).1
          rw [(mem_filter.mp h2).2, if_pos (hR2_in_w h2), hxC1] at this; omega
        -- {v₁, x}, {v₂, x} ∈ ERem L N (since CExtra v₁ = CExtra v₂ = 0 and not in TPSet)!
        have hv1xE : ({v₁, x} : Block) ∈ ERem L N := by
          by_contra hnot
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv1R2).1 (mem_filter.mp h2).1 (Ne.symm hx1) hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · have hm : ({v₁, x} : Block) ∈ TPSet L v₀ := (mem_TPSet (Ne.symm hx1) (mem_union_right _ hv1R2) (mem_union_right _ h2)).mpr ⟨t, htT, hsub⟩
            rw [hTP1, mem_singleton] at hm
            have hxm : x ∈ ({v₁, v₂} : Block) := hm ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hxm; rcases hxm with h|h; exact hx1 h; exact hx2 h
          · have : 0 < CExtra v₀ w N v₁ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v₁, x}, hγ, mem_insert_self _ _⟩⟩⟩
            have := hv1_p.1; omega
        have hv2xE : ({v₂, x} : Block) ∈ ERem L N := by
          by_contra hnot
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv2R2).1 (mem_filter.mp h2).1 (Ne.symm hx2) hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · have hm : ({v₂, x} : Block) ∈ TPSet L v₀ := (mem_TPSet (Ne.symm hx2) (mem_union_right _ hv2R2) (mem_union_right _ h2)).mpr ⟨t, htT, hsub⟩
            rw [hTP1, mem_singleton] at hm
            have hxm : x ∈ ({v₁, v₂} : Block) := hm ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hxm; rcases hxm with h|h; exact hx1 h; exact hx2 h
          · have : 0 < CExtra v₀ w N v₂ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v₂, x}, hγ, mem_insert_self _ _⟩⟩⟩
            have := hv2_p.1; omega
        -- FreeN x ⊆ univ \ C2 (card ≤ 3), and FreeN u₁, FreeN u₂ ⊆ univ \ C2 (card 2 each)!
        have hFx_sub : FreeN v₀ c w N x ⊆ univ \ C2 := fun γ hγ => mem_sdiff.mpr ⟨mem_univ _, fun hm => by
          rcases mem_union.mp hm with h|h
          · exact no_add_of_min hN hstar hdeg6 hmin hv1B hv1xE h hγ
          · exact no_add_of_min hN hstar hdeg6 hmin hv2B hv2xE h hγ⟩
        have hF1_sub : FreeN v₀ c w N u₁ ⊆ univ \ C2 := fun γ hγ => mem_sdiff.mpr ⟨mem_univ _, fun hm => disjoint_left.mp hC12_disj (mem_union_left _ hγ) hm⟩
        have hF2_sub : FreeN v₀ c w N u₂ ⊆ univ \ C2 := fun γ hγ => mem_sdiff.mpr ⟨mem_univ _, fun hm => disjoint_left.mp hC12_disj (mem_union_right _ hγ) hm⟩
        have hcomp_le3 : (univ \ C2).card ≤ 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hhit1 : (FreeN v₀ c w N x ∩ FreeN v₀ c w N u₁).Nonempty := card_pos.mp (by
          have := card_union_add_card_inter (FreeN v₀ c w N x) (FreeN v₀ c w N u₁)
          have := (card_le_card (union_subset hFx_sub hF1_sub)).trans hcomp_le3; omega)
        have hhit2 : (FreeN v₀ c w N x ∩ FreeN v₀ c w N u₂).Nonempty := card_pos.mp (by
          have := card_union_add_card_inter (FreeN v₀ c w N x) (FreeN v₀ c w N u₂)
          have := (card_le_card (union_subset hFx_sub hF2_sub)).trans hcomp_le3; omega)
        obtain ⟨g1, hg1⟩ := hhit1; obtain ⟨g2, hg2⟩ := hhit2
        have hu1x_notE : ({u₁, x} : Block) ∉ ERem L N := fun hE => no_add_of_min hN hstar hdeg6 hmin hu1B hE (mem_inter.mp hg1).2 (mem_inter.mp hg1).1
        have hu2x_notE : ({u₂, x} : Block) ∉ ERem L N := fun hE => no_add_of_min hN hstar hdeg6 hmin hu2B hE (mem_inter.mp hg2).2 (mem_inter.mp hg2).1
        have hu1x : u₁ ≠ x := fun h => disjoint_left.mp hR12_disj hu1R1 (h ▸ h2)
        have hu2x : u₂ ≠ x := fun h => disjoint_left.mp hR12_disj hu2R1 (h ▸ h2)
        obtain ⟨γa, hγa⟩ : ∃ γ, ({u₁, x} : Block) ∈ ExtraN v₀ w N γ := by
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hu1R1).1 (mem_filter.mp h2).1 hu1x hu1x_notE with ⟨t, htT, hsub⟩ | h
          · exfalso; have hm : ({u₁, x} : Block) ∈ TPSet L v₀ := (mem_TPSet hu1x (mem_union_left _ hu1R1) (mem_union_right _ h2)).mpr ⟨t, htT, hsub⟩
            rw [hTP1, mem_singleton] at hm
            have : u₁ ∈ ({v₁, v₂} : Block) := hm ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
            rcases this with h|h; exact h1v1 h; exact h1v2 h
          · exact h
        obtain ⟨γb, hγb⟩ : ∃ γ, ({u₂, x} : Block) ∈ ExtraN v₀ w N γ := by
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hu2R1).1 (mem_filter.mp h2).1 hu2x hu2x_notE with ⟨t, htT, hsub⟩ | h
          · exfalso; have hm : ({u₂, x} : Block) ∈ TPSet L v₀ := (mem_TPSet hu2x (mem_union_left _ hu2R1) (mem_union_right _ h2)).mpr ⟨t, htT, hsub⟩
            rw [hTP1, mem_singleton] at hm
            have : u₂ ∈ ({v₁, v₂} : Block) := hm ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
            rcases this with h|h; exact hv12 h.symm; exact h2v2 h
          · exact h
        obtain ⟨γ0, hγ0eq⟩ := card_eq_one.mp hxC1
        have h1 : γa = γ0 := mem_singleton.mp (hγ0eq ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u₁, x}, hγa, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
        have h2' : γb = γ0 := mem_singleton.mp (hγ0eq ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u₂, x}, hγb, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
        have hγb' : ({x, u₂} : Block) ∈ ExtraN v₀ w N γa := by rw [pair_comm, h1, ← h2']; exact hγb
        have heq := MVerts_partner_unique hN (by rw [pair_comm]; exact hγa) hγb' hu1x
        exact h12 heq
    · intro hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp hu1R1).1, by have := (mem_filter.mp hu1B).2; omega, by omega⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu2R1).1, by have := (mem_filter.mp hu2B).2; omega, by omega⟩
  -- RHS = ∑_{γ : Fin 6} |H5 ∩ MVerts γ| = CExtra u₁ + CExtra u₂ = 4!
  have hRHS4 : ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = 4 := by
    rw [sum_H5_MVerts_eq, hH5_eq, sum_pair h12]; omega
  -- Now split by C2.card = 3 vs C2.card = 4!
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have htotS : ∑ γ : Fin 6, (SCol6 c γ).card = 30 := by rw [sum_SCol6_card hmax hc, hm10_eq]
  -- Also |Bcomm(v₁, v₂)| ≤ 2 (since v₁, v₂ ∈ U2_cov have CExtra = 0 and share a triple)!
  have hBcomm_v12 : (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂).card ≤ 2 := by
    obtain ⟨t0, ht0T, hsub0⟩ : ∃ t ∈ TSet L, ({v₁, v₂} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv1R2).1 (mem_filter.mp hv2R2).1 hv1v2 hnotv12 with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N v₁ := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v₁, v₂}, hγ, mem_insert_self _ _⟩⟩⟩
        have := hv1_p.1; omega
    have hsub : BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ ⊆ NT L v₁ ∩ NT L v₂ :=
      inter_subset_inter (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hv1R2).1 hv1_p.1)
                         (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hv2R2).1 hv2_p.1)
    exact (card_le_card hsub).trans (NT_inter_le2_of_common_triple hlin hmax hv1v2 (mem_filter.mp hv1R2).2 (mem_filter.mp hv2R2).2 ht0T (hsub0 (by simp)) (hsub0 (by simp)))
  by_cases hC2_4 : C2.card = 4
  · -- |C2| = 4 ⇒ |C1| = 2 ⇒ C1 = FreeN u₁ = FreeN u₂!
    -- For every γ ∈ C1: u₁, u₂ ∉ MVerts γ ⇒ H5Set ∩ MVerts γ = ∅!
    have hC1_eq2 : C1.card = 2 := by omega
    have hF1_eq_C1 : FreeN v₀ c w N u₁ = C1 := eq_of_subset_of_card_le subset_union_left (by rw [hu1_p.2, hC1_eq2])
    have hF2_eq_C1 : FreeN v₀ c w N u₂ = C1 := eq_of_subset_of_card_le subset_union_right (by rw [hu2_p.2, hC1_eq2])
    -- On γ ∈ C1: bijection_one_of_min for u₁ gives 5 - |SCol6 γ| ≤ 0 ⇒ |SCol6 γ| = 6!
    have hS_C1_6 : ∀ γ ∈ C1, (SCol6 c γ).card = 6 := fun γ hγ => by
      have hH5_0 : (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hxH5 := (mem_inter.mp hx).1; rw [hH5_eq, mem_insert, mem_singleton] at hxH5
        rcases hxH5 with rfl|rfl
        · exact (mem_filter.mp (hF1_eq_C1.symm ▸ hγ)).2.2 (mem_inter.mp hx).2
        · exact (mem_filter.mp (hF2_eq_C1.symm ▸ hγ)).2.2 (mem_inter.mp hx).2)
      have hBad : (BadERem L v₀ N u₁).card = 4 := by
        have := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar (mem_filter.mp hu1R1).1
        rw [if_pos (hR1_sub hu1R1), (mem_filter.mp hu1B).2] at this; omega
      have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
      have hAv : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁).card = 9 - (SCol6 c γ).card := by
        rw [card_erase_of_mem (mem_filter.mp (hF1_eq_C1.symm ▸ hγ)).2.1, card_erase_of_mem (hw_av γ),
            card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
      have hsub : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁) \ BadERem L v₀ N u₁ ⊆
          (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁).filter fun a => ({u₁, a} : Block) ∈ ERem L N := by
        intro a ha; refine mem_filter.mpr ⟨(mem_sdiff.mp ha).1, ?_⟩; by_contra hno
        exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp ha).1).1,
          (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_sdiff.mp ha).1).2).2).1⟩, hno⟩)
      have h1 := card_sdiff_add_card_inter (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁) (BadERem L v₀ N u₁)
      have h2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u₁) ∩ BadERem L v₀ N u₁).card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
      have h3 := (card_le_card hsub).trans (bijection_one_of_min hN hstar hdeg6 hmin hu1B (hF1_eq_C1.symm ▸ hγ))
      rcases hSc_vals γ with h|h|h <;> omega
    -- So ∑_{γ ∈ C2} |SCol6 γ| = 30 - 12 = 18!
    have hpart_univ : C1 ∪ C2 = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hC12_disj, hC1_eq2, hC2_4, card_univ, Fintype.card_fin])
    have hS_C2 : ∑ γ ∈ C2, (SCol6 c γ).card = 18 := by
      rw [← hpart_univ, sum_union hC12_disj, sum_congr rfl fun γ hγ => hS_C1_6 γ hγ, sum_const, hC1_eq2] at htotS
      simp only [smul_eq_mul] at htotS; omega
    -- Now on C2 (card 4): |FreeN v₁ ∩ FreeN v₂| = 3 + 3 - 4 = 2!
    -- On γ ∈ FreeN v₁ ∩ FreeN v₂ (2 colors): gain_pair ≥ (8 - |SCol6 γ|) - 2 = 6 - |SCol6 γ|!
    -- On γ ∈ C2 \ (FreeN v₁ ∩ FreeN v₂) (2 colors): gain_one ≥ (9 - |SCol6 γ|) - 4 = 5 - |SCol6 γ|!
    -- Wait: check ALL 4 colors of C2 with sum |SCol6| = 18!
    -- Values of |SCol6| on C2 are in {0, 3, 6} summing to 18:
    --   - (6, 6, 6, 0): 0-color gives ≥ 5 > 4 = RHS!
    --   - (6, 6, 3, 3): BOTH 3-colors give ≥ 2 each, AND if ANY 3-color is in FreeN v₁ ∩ FreeN v₂ it gives ≥ 3 ⇒ total ≥ 5 > 4!
    --     What if the TWO 3-colors are the two symmetric-difference colors (v₁ \ v₂ and v₂ \ v₁), AND BOTH colors of FreeN v₁ ∩ FreeN v₂ have |SCol6| = 6?!
    --     WAIT A SECOND!! CHECK THAT!!
    --     If BOTH γ_a, γ_b ∈ FreeN v₁ ∩ FreeN v₂ have |SCol6| = 6:
    --     By SCol6_inter_le_four (exact same argument as pair_gain_le2!), AT LEAST ONE of γ_a, γ_b has gain_pair ≥ 1!!
    --     So (6, 6) on FreeN v₁ ∩ FreeN v₂ gives ≥ 1, PLUS (3, 3) on the other 2 colors gives 2 + 2 = 4 ⇒ TOTAL ≥ 5 > 4 = RHS!!
    --   - (6, 3, 3, 3): impossible (sum 15 ≠ 18)!
    --   - (6, 6, 6, 0) / (6, 6, 3, 3) / (6, 3, 3, 3)? Sum 18 with 4 terms in {0, 3, 6}: ONLY (6, 6, 6, 0) and (6, 6, 3, 3)!!
    have hI2 : (FreeN v₀ c w N v₁ ∩ FreeN v₀ c w N v₂).card = 2 := by
      have := card_union_add_card_inter (FreeN v₀ c w N v₁) (FreeN v₀ c w N v₂)
      change C2.card + (FreeN v₀ c w N v₁ ∩ FreeN v₀ c w N v₂).card = _ at this; omega
    obtain ⟨g1, g2, h12g, hIeq⟩ := card_eq_two.mp hI2
    have hd1 : (FreeN v₀ c w N v₁ \ FreeN v₀ c w N v₂).card = 1 := by
      have := card_sdiff_add_card_inter (FreeN v₀ c w N v₁) (FreeN v₀ c w N v₂); omega
    have hd2 : (FreeN v₀ c w N v₂ \ FreeN v₀ c w N v₁).card = 1 := by
      have := card_sdiff_add_card_inter (FreeN v₀ c w N v₂) (FreeN v₀ c w N v₁)
      rw [inter_comm] at this; omega
    obtain ⟨g3, hg3eq⟩ := card_eq_one.mp hd1; obtain ⟨g4, hg4eq⟩ := card_eq_one.mp hd2
    have hg1m : g1 ∈ FreeN v₀ c w N v₁ ∩ FreeN v₀ c w N v₂ := hIeq ▸ by simp
    have hg2m : g2 ∈ FreeN v₀ c w N v₁ ∩ FreeN v₀ c w N v₂ := hIeq ▸ by simp
    have hg3m : g3 ∈ FreeN v₀ c w N v₁ \ FreeN v₀ c w N v₂ := hg3eq ▸ mem_singleton_self _
    have hg4m : g4 ∈ FreeN v₀ c w N v₂ \ FreeN v₀ c w N v₁ := hg4eq ▸ mem_singleton_self _
    have hg3_ne1 : g3 ≠ g1 := fun h => (mem_sdiff.mp hg3m).2 (h ▸ (mem_inter.mp hg1m).2)
    have hg3_ne2 : g3 ≠ g2 := fun h => (mem_sdiff.mp hg3m).2 (h ▸ (mem_inter.mp hg2m).2)
    have hg4_ne1 : g4 ≠ g1 := fun h => (mem_sdiff.mp hg4m).2 (h ▸ (mem_inter.mp hg1m).1)
    have hg4_ne2 : g4 ≠ g2 := fun h => (mem_sdiff.mp hg4m).2 (h ▸ (mem_inter.mp hg2m).1)
    have hg3_ne4 : g3 ≠ g4 := fun h => (mem_sdiff.mp hg3m).2 (h ▸ (mem_sdiff.mp hg4m).1)
    have hC2_eq4 : C2 = {g3, g4, g1, g2} := by
      ext γ; constructor
      · intro hγ; by_cases h1 : γ ∈ FreeN v₀ c w N v₁ <;> by_cases h2 : γ ∈ FreeN v₀ c w N v₂
        · have hm : γ ∈ ({g1, g2} : Finset _) := hIeq ▸ mem_inter.mpr ⟨h1, h2⟩
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl|rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
        · have hm : γ ∈ ({g3} : Finset _) := hg3eq ▸ mem_sdiff.mpr ⟨h1, h2⟩
          simp only [mem_insert, mem_singleton] at hm ⊢; exact Or.inl hm
        · have hm : γ ∈ ({g4} : Finset _) := hg4eq ▸ mem_sdiff.mpr ⟨h2, h1⟩
          simp only [mem_insert, mem_singleton] at hm ⊢; exact Or.inr (Or.inl hm)
        · exfalso; rcases mem_union.mp hγ with h|h; exact h1 h; exact h2 h
      · intro hγ; simp only [mem_insert, mem_singleton] at hγ
        rcases hγ with rfl|rfl|rfl|rfl
        · exact mem_union_left _ (mem_sdiff.mp hg3m).1
        · exact mem_union_right _ (mem_sdiff.mp hg4m).1
        · exact mem_union_left _ (mem_inter.mp hg1m).1
        · exact mem_union_left _ (mem_inter.mp hg2m).1
    -- Lower bounds on each of g1, g2, g3, g4:
    have hbp_pair : ∀ γ ∈ FreeN v₀ c w N v₁ ∩ FreeN v₀ c w N v₂, 6 - (SCol6 c γ).card ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := fun γ hγ => by
      have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
      have hAv : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂).card = 8 - (SCol6 c γ).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hv1v2.symm, (mem_filter.mp (mem_inter.mp hγ).2).2.1⟩),
            card_erase_of_mem (mem_filter.mp (mem_inter.mp hγ).1).2.1, card_erase_of_mem (hw_av γ),
            card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
      have h1 := card_sdiff_add_card_inter ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂) (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)
      have h2 : (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂) ∩ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card ≤ 2 :=
        (card_le_card inter_subset_right).trans hBcomm_v12
      have h3 := gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hv1B hv2B (mem_inter.mp hγ).1 (mem_inter.mp hγ).2
      omega
    have hbp_one : ∀ v ∈ ({v₁, v₂} : Block), ∀ γ ∈ FreeN v₀ c w N v, 5 - (SCol6 c γ).card ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := by
      intro v hv γ hγ
      have hvR2 : v ∈ R₂ := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hv1R2; exact hv2R2
      have hvB : v ∈ BSet L N := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hv1B; exact hv2B
      have hBad : (BadERem L v₀ N v).card = 4 := by
        have := BadERem_card_eq hsize hlin hcov hmax hv₀ hN hstar (mem_filter.mp hvR2).1
        rw [if_pos (hR2_in_w hvR2), (mem_filter.mp hvB).2] at this; omega
      have hSc6 : (SCol6 c γ).card ≤ 6 := by rcases hSc_vals γ with h|h|h <;> omega
      have hAv : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v).card = 9 - (SCol6 c γ).card := by
        rw [card_erase_of_mem (mem_filter.mp hγ).2.1, card_erase_of_mem (hw_av γ),
            card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11]; omega
      have hsub : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v) \ BadERem L v₀ N v ⊆
          (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v).filter fun a => ({v, a} : Block) ∈ ERem L N := by
        intro a ha; refine mem_filter.mpr ⟨(mem_sdiff.mp ha).1, ?_⟩; by_contra hno
        exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp ha).1).1,
          (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_sdiff.mp ha).1).2).2).1⟩, hno⟩)
      have h1 := card_sdiff_add_card_inter (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v) (BadERem L v₀ N v)
      have h2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v) ∩ BadERem L v₀ N v).card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
      have h3 := (card_le_card hsub).trans (bijection_one_of_min hN hstar hdeg6 hmin hvB hγ)
      omega
    -- Also if |SCol6 g1| = 6 AND |SCol6 g2| = 6, then at least one of g1, g2 has |H5 ∩ MVerts| ≥ 1!
    have h66_pos : (SCol6 c g1).card = 6 → (SCol6 c g2).card = 6 →
        1 ≤ (H5Set L v₀ w N ∩ MVerts v₀ w N g1).card + (H5Set L v₀ w N ∩ MVerts v₀ w N g2).card := by
      intro hS1 hS2; by_contra h0
      have h10 : ((((V11 v₀ \ SCol6 c g1).erase (w g1)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card = 0 := by
        have := gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hv1B hv2B (mem_inter.mp hg1m).1 (mem_inter.mp hg1m).2; omega
      have h20 : ((((V11 v₀ \ SCol6 c g2).erase (w g2)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card = 0 := by
        have := gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hv1B hv2B (mem_inter.mp hg2m).1 (mem_inter.mp hg2m).2; omega
      -- Both ((((V11 \ SCol6 g_i).erase (w g_i)).erase v₁).erase v₂) (size 2) ⊆ Bcomm (size ≤ 2), so SCol6 g_i ⊆ V11 \ ({v₁, v₂} ∪ Bcomm) (size 7)!
      have hsub_B : ∀ γ ∈ FreeN v₀ c w N v₁ ∩ FreeN v₀ c w N v₂, (SCol6 c γ).card = 6 →
          (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂) \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card = 0 →
          SCol6 c γ ⊆ V11 v₀ \ ({v₁, v₂} ∪ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)) ∧ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂).card = 2 := by
        intro γ hγ hS6 hg0
        have hsubA : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ ⊆ BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ :=
          sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hg0)
        have hAv2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hv1v2.symm, (mem_filter.mp (mem_inter.mp hγ).2).2.1⟩),
              card_erase_of_mem (mem_filter.mp (mem_inter.mp hγ).1).2.1, card_erase_of_mem (hw_av γ),
              card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11, hS6]
        have hBeq2 : (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂).card = 2 := le_antisymm hBcomm_v12 (hAv2 ▸ card_le_card hsubA)
        have hAeqB : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ = BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ :=
          eq_of_subset_of_card_le hsubA (by omega)
        refine ⟨fun x hx => mem_sdiff.mpr ⟨SCol6_sub_V11 hmax hv₀ γ hx, fun hm => ?_⟩, hBeq2⟩
        rcases mem_union.mp hm with h12' | hB
        · simp only [mem_insert, mem_singleton] at h12'; rcases h12' with rfl|rfl
          · exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (mem_inter.mp hγ).1).2.1).2).2 hx
          · exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (mem_inter.mp hγ).2).2.1).2).2 hx
        · rw [← hAeqB] at hB
          exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hB).2).2).2).2 hx
      obtain ⟨hsub1, hB2⟩ := hsub_B g1 hg1m hS1 h10
      obtain ⟨hsub2, _⟩ := hsub_B g2 hg2m hS2 h20
      have hdisj : Disjoint ({v₁, v₂} : Block) (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂) := disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl|rfl
        · exact (mem_erase.mp (mem_filter.mp (mem_inter.mp h2).1).1).1 rfl
        · exact (mem_erase.mp (mem_filter.mp (mem_inter.mp h2).2).1).1 rfl
      have hBV11 : BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ ⊆ V11 v₀ := fun x hx => (mem_erase.mp (mem_filter.mp (mem_inter.mp hx).1).1).2
      have hv12V : ({v₁, v₂} : Block) ⊆ V11 v₀ := fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact (mem_filter.mp hv1R2).1; exact (mem_filter.mp hv2R2).1
      have hcard7 : (V11 v₀ \ ({v₁, v₂} ∪ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂))).card = 7 := by
        rw [card_sdiff_of_subset (union_subset hv12V hBV11), hW11, card_union_of_disjoint hdisj, card_pair hv1v2, hB2]
      have hunion := (card_le_card (union_subset hsub1 hsub2)).trans (by rw [hcard7])
      have hiu := card_union_add_card_inter (SCol6 c g1) (SCol6 c g2)
      have h4 := SCol6_inter_le_four hlin hpair h12g
      omega
    -- Sum on C2 = {g3, g4, g1, g2}:
    have hsumS4 : (SCol6 c g3).card + (SCol6 c g4).card + (SCol6 c g1).card + (SCol6 c g2).card = 18 := by
      rw [hC2_eq4, sum_insert (by simp [hg3_ne4, hg3_ne1, hg3_ne2]), sum_insert (by simp [hg4_ne1, hg4_ne2]), sum_pair h12g] at hS_C2; omega
    have hsumR4 : (H5Set L v₀ w N ∩ MVerts v₀ w N g3).card + (H5Set L v₀ w N ∩ MVerts v₀ w N g4).card +
        (H5Set L v₀ w N ∩ MVerts v₀ w N g1).card + (H5Set L v₀ w N ∩ MVerts v₀ w N g2).card ≤ 4 := by
      have hle : ∑ γ ∈ C2, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 4 :=
        (sum_le_sum_of_subset (subset_univ C2)).trans (by rw [hRHS4])
      rw [hC2_eq4, sum_insert (by simp [hg3_ne4, hg3_ne1, hg3_ne2]), sum_insert (by simp [hg4_ne1, hg4_ne2]), sum_pair h12g] at hle; omega
    have hb1 := hbp_pair g1 hg1m; have hb2 := hbp_pair g2 hg2m
    have hb3 := hbp_one v₁ (by simp) g3 (mem_sdiff.mp hg3m).1
    have hb4 := hbp_one v₂ (by simp) g4 (mem_sdiff.mp hg4m).1
    have h1_c := hSc_vals g1; have h2_c := hSc_vals g2; have h3_c := hSc_vals g3; have h4_c := hSc_vals g4
    by_cases h16 : (SCol6 c g1).card = 6 ∧ (SCol6 c g2).card = 6
    · have := h66_pos h16.1 h16.2; omega
    · omega
  · -- |C2| = 3 ⇒ FreeN v₁ = FreeN v₂ = C2!
    have hC2_3 : C2.card = 3 := by omega
    have hFv1_eq : FreeN v₀ c w N v₁ = C2 := eq_of_subset_of_card_le subset_union_left (by rw [hv1_p.2.1, hC2_3])
    have hFv2_eq : FreeN v₀ c w N v₂ = C2 := eq_of_subset_of_card_le subset_union_right (by rw [hv2_p.2.1, hC2_3])
    -- Check H5Set ∩ MVerts γ for γ ∈ C2!
    -- Since H5Set = {u₁, u₂}, any extra edge {u_i, b} in γ ∈ C2 satisfies b ∈ H5Set (by no_swap at v₁ on {v₁, u_i} ∈ ERem)!
    -- So the ONLY possible extra edge of H5Set in C2 is {u₁, u₂}, which lies in AT MOST ONE color γ* ∈ C2!
    -- Thus ∑_{γ ∈ C2} |H5Set ∩ MVerts γ| ≤ 2, AND at most ONE color γ* ∈ C2 has |H5Set ∩ MVerts γ| > 0!
    have hH5_in_C2_only12 : ∀ γ ∈ C2, ∀ x ∈ H5Set L v₀ w N ∩ MVerts v₀ w N γ, ({u₁, u₂} : Block) ∈ ExtraN v₀ w N γ := by
      intro γ hγ x hx
      have hxH5 := (mem_inter.mp hx).1; have hxM := (mem_inter.mp hx).2
      obtain ⟨b, hbx, he⟩ := MVerts_partner hN hxM
      rw [hH5_eq, mem_insert, mem_singleton] at hxH5
      rcases hxH5 with rfl|rfl
      · have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B (hFv1_eq.symm ▸ hγ) he hbx (by rw [pair_comm]; exact hE1v1)
        rw [hH5_eq, mem_insert, mem_singleton] at hbH5
        have hbu2 : b = u₂ := hbH5.resolve_left hbx
        exact hbu2 ▸ he
      · have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hv1B (hFv1_eq.symm ▸ hγ) he hbx hEv12
        rw [hH5_eq, mem_insert, mem_singleton] at hbH5
        have hbu1 : b = u₁ := hbH5.resolve_right hbx
        rw [hbu1, pair_comm] at he; exact he
    have hsum_H5_C2_le2 : ∑ γ ∈ C2, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 2 := by
      by_cases hex : ∃ γ0 ∈ C2, ({u₁, u₂} : Block) ∈ ExtraN v₀ w N γ0
      · obtain ⟨γ0, hγ0C, hγ0e⟩ := hex
        rw [← add_sum_erase _ _ hγ0C]
        have hrest0 : ∑ γ ∈ C2.erase γ0, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = 0 := sum_eq_zero fun γ hγ =>
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
            have he := hH5_in_C2_only12 γ (mem_erase.mp hγ).2 x hx
            exact disjoint_left.mp ((Compatible.unique hN) γ γ0 (mem_erase.mp hγ).1) (mem_erase.mp he).2 (mem_erase.mp hγ0e).2)
        have hle2 : (H5Set L v₀ w N ∩ MVerts v₀ w N γ0).card ≤ 2 :=
          (card_le_card inter_subset_left).trans (by rw [hH5_eq, card_pair h12])
        omega
      · push Not at hex
        have h0 : ∑ γ ∈ C2, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = 0 := sum_eq_zero fun γ hγ =>
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => hex γ hγ (hH5_in_C2_only12 γ hγ x hx))
        omega
    -- Apply pair_gain_le2 to (v₁, v₂) on C2 (card 3)!
    have hpg := pair_gain_le2 hlin hmax hv₀ hc hpair hw_av hC2_3 hv1v2
      (fun γ hγ => (mem_filter.mp (hFv1_eq.symm ▸ hγ)).2.1)
      (fun γ hγ => (mem_filter.mp (hFv2_eq.symm ▸ hγ)).2.1) hBcomm_v12
    have hgain_le : ∑ γ ∈ C2, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card ≤
        ∑ γ ∈ C2, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card :=
      sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hv1B hv2B (hFv1_eq.symm ▸ hγ) (hFv2_eq.symm ▸ hγ)
    have hS_C2_le18 : ∑ γ ∈ C2, (SCol6 c γ).card ≤ 18 := by
      calc ∑ γ ∈ C2, (SCol6 c γ).card ≤ ∑ _γ ∈ C2, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
        _ = 18 := by rw [sum_const, hC2_3]; decide
    have hS_C2_mod3 : 3 ∣ ∑ γ ∈ C2, (SCol6 c γ).card := dvd_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
    by_cases hS18 : ∑ γ ∈ C2, (SCol6 c γ).card = 18
    · -- All 3 colors of C2 have |SCol6| = 6!
      -- AND at least TWO colors γ_a, γ_b ∈ C2 have |H5 ∩ MVerts| = 0 (since at most one γ₀ has {u₁, u₂} ∈ ExtraN γ₀)!
      -- Wait: on those TWO colors γ_a ≠ γ_b, gain = 0 for BOTH, contradicting SCol6_inter_le_four!
      have hS6_all : ∀ γ ∈ C2, (SCol6 c γ).card = 6 := fun γ hγ => by
        by_contra hne; have hle3 : (SCol6 c γ).card ≤ 3 := by rcases hSc_vals γ with h|h|h <;> omega
        have hrest : ∑ i ∈ C2.erase γ, (SCol6 c i).card ≤ 12 := by
          calc ∑ i ∈ C2.erase γ, (SCol6 c i).card ≤ ∑ _i ∈ C2.erase γ, 6 := sum_le_sum fun i _ => by rcases hSc_vals i with h|h|h <;> omega
            _ = 12 := by rw [sum_const, card_erase_of_mem hγ, hC2_3]; decide
        rw [← add_sum_erase _ _ hγ] at hS18; omega
      have htwo0 : ∃ g1 ∈ C2, ∃ g2 ∈ C2, g1 ≠ g2 ∧
          (H5Set L v₀ w N ∩ MVerts v₀ w N g1).card = 0 ∧ (H5Set L v₀ w N ∩ MVerts v₀ w N g2).card = 0 := by
        obtain ⟨a, b, d, hab, had, hbd, hCeq⟩ := card_eq_three.mp hC2_3
        have ha : a ∈ C2 := hCeq ▸ by simp
        have hb : b ∈ C2 := hCeq ▸ by simp
        have hd : d ∈ C2 := hCeq ▸ by simp
        have huniq : ∀ x ∈ C2, ∀ y ∈ C2, x ≠ y → (H5Set L v₀ w N ∩ MVerts v₀ w N x).card > 0 → (H5Set L v₀ w N ∩ MVerts v₀ w N y).card = 0 := by
          intro x hx y hy hxy hpx; obtain ⟨p, hp⟩ := card_pos.mp hpx
          have hex := hH5_in_C2_only12 x hx p hp
          exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun q hq =>
            disjoint_left.mp ((Compatible.unique hN) x y hxy) (mem_erase.mp hex).2 (mem_erase.mp (hH5_in_C2_only12 y hy q hq)).2)
        by_cases ha0 : (H5Set L v₀ w N ∩ MVerts v₀ w N a).card = 0
        · by_cases hb0 : (H5Set L v₀ w N ∩ MVerts v₀ w N b).card = 0
          · exact ⟨a, ha, b, hb, hab, ha0, hb0⟩
          · exact ⟨a, ha, d, hd, had, ha0, huniq b hb d hd hbd (by omega)⟩
        · exact ⟨b, hb, d, hd, hbd, huniq a ha b hb hab (by omega), huniq a ha d hd had (by omega)⟩
      obtain ⟨g1, hg1C, g2, hg2C, h12g, h10', h20'⟩ := htwo0
      have h10 : ((((V11 v₀ \ SCol6 c g1).erase (w g1)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card = 0 := by
        have := gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hv1B hv2B (hFv1_eq.symm ▸ hg1C) (hFv2_eq.symm ▸ hg1C); omega
      have h20 : ((((V11 v₀ \ SCol6 c g2).erase (w g2)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card = 0 := by
        have := gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hv1B hv2B (hFv1_eq.symm ▸ hg2C) (hFv2_eq.symm ▸ hg2C); omega
      have hsub_B : ∀ γ ∈ C2,
          (((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂) \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card = 0 →
          SCol6 c γ ⊆ V11 v₀ \ ({v₁, v₂} ∪ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)) ∧ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂).card = 2 := by
        intro γ hγ hg0
        have hsubA : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ ⊆ BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ :=
          sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hg0)
        have hAv2 : ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hv1v2.symm, (mem_filter.mp (hFv2_eq.symm ▸ hγ)).2.1⟩),
              card_erase_of_mem (mem_filter.mp (hFv1_eq.symm ▸ hγ)).2.1, card_erase_of_mem (hw_av γ),
              card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ), hW11, hS6_all γ hγ]
        have hBeq2 : (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂).card = 2 := le_antisymm hBcomm_v12 (hAv2 ▸ card_le_card hsubA)
        have hAeqB : (((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ = BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ :=
          eq_of_subset_of_card_le hsubA (by omega)
        refine ⟨fun x hx => mem_sdiff.mpr ⟨SCol6_sub_V11 hmax hv₀ γ hx, fun hm => ?_⟩, hBeq2⟩
        rcases mem_union.mp hm with h12' | hB
        · simp only [mem_insert, mem_singleton] at h12'; rcases h12' with rfl|rfl
          · exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (hFv1_eq.symm ▸ hγ)).2.1).2).2 hx
          · exact (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (hFv2_eq.symm ▸ hγ)).2.1).2).2 hx
        · rw [← hAeqB] at hB
          exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hB).2).2).2).2 hx
      obtain ⟨hsub1, hB2⟩ := hsub_B g1 hg1C h10
      obtain ⟨hsub2, _⟩ := hsub_B g2 hg2C h20
      have hdisj : Disjoint ({v₁, v₂} : Block) (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂) := disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl|rfl
        · exact (mem_erase.mp (mem_filter.mp (mem_inter.mp h2).1).1).1 rfl
        · exact (mem_erase.mp (mem_filter.mp (mem_inter.mp h2).2).1).1 rfl
      have hBV11 : BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂ ⊆ V11 v₀ := fun x hx => (mem_erase.mp (mem_filter.mp (mem_inter.mp hx).1).1).2
      have hv12V : ({v₁, v₂} : Block) ⊆ V11 v₀ := fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl; exact (mem_filter.mp hv1R2).1; exact (mem_filter.mp hv2R2).1
      have hcard7 : (V11 v₀ \ ({v₁, v₂} ∪ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂))).card = 7 := by
        rw [card_sdiff_of_subset (union_subset hv12V hBV11), hW11, card_union_of_disjoint hdisj, card_pair hv1v2, hB2]
      have hunion := (card_le_card (union_subset hsub1 hsub2)).trans (by rw [hcard7])
      have hiu := card_union_add_card_inter (SCol6 c g1) (SCol6 c g2)
      have h4 := SCol6_inter_le_four hlin hpair h12g
      have hS1 := hS6_all g1 hg1C; have hS2 := hS6_all g2 hg2C
      omega
    · -- ∑_{C2} |SCol6| ≤ 15 ⇒ pair_gain_le2 gives LHS ≥ 4 > 2 ≥ RHS(C2)!
      obtain ⟨k, hk⟩ := hS_C2_mod3
      have hk_cases : ∑ γ ∈ C2, (SCol6 c γ).card = 15 ∨ ∑ γ ∈ C2, (SCol6 c γ).card = 12 ∨ ∑ γ ∈ C2, (SCol6 c γ).card ≤ 9 := by omega
      rcases hk_cases with h | h | h
      · have hg := hpg.2.1 h
        change 4 ≤ ∑ γ ∈ C2, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card at hg; omega
      · have hg := hpg.2.2.1 h
        change 6 ≤ ∑ γ ∈ C2, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card at hg; omega
      · have hg := hpg.2.2.2 h
        change 7 ≤ ∑ γ ∈ C2, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase v₁).erase v₂ \ (BadERem L v₀ N v₁ ∩ BadERem L v₀ N v₂)).card at hg; omega


/- Part 3B Step B: kill_case_A + paired6_colorable -/

-- Helper: kill_v3 (used in (10, 0, 7) when 4 vertices of R₂ are paired into 2 extra edges and 2 vertices have CExtra = 0)
private lemma kill_v3_of_m10_r0_r7 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {x y v₃ : Point} (hxB : x ∈ BSet L N) (hyB : y ∈ BSet L N)
    (hxy : x ≠ y) (hxv : x ≠ v₃) (hyv : y ≠ v₃)
    (hExy : ({x, y} : Block) ∈ ERem L N) (hExv : ({x, v₃} : Block) ∈ ERem L N) (hEyv : ({y, v₃} : Block) ∈ ERem L N)
    (hFxy : FreeN v₀ c w N x ∪ FreeN v₀ c w N y = univ)
    (hv3R2 : v₃ ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2) (hv3w : v₃ ∈ univ.image w)
    (hno_partner : ∀ γ : Fin 6, ∀ b : Point, b ≠ v₃ → ({v₃, b} : Block) ∈ ExtraN v₀ w N γ → b ∉ H5Set L v₀ w N) :
    False := by
  have hNsub : Absorbed N ⊆ PSet L := biUnion_subset.mpr fun i _ => (Compatible.pairs hN) i
  have hv3V := (mem_filter.mp hv3R2).1; have hv3d2 := (mem_filter.mp hv3R2).2
  by_cases hC0 : CExtra v₀ w N v₃ = 0
  · -- deg (ERem L N) v₃ = 6 ⇒ v₃ ∈ BSet L N ⇒ triangle {x, y, v₃} in BSet!
    have hv3B : v₃ ∈ BSet L N := by
      have hsp := deg_sdiff_add_absorbed hNsub v₃
      have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v₃
      have habs := deg_absorbed_eq_star_add_CExtra hw_inj hw_av hN hstar hv3V
      rw [if_pos hv3w, hC0] at habs; change deg (ERem L N) v₃ + deg (Absorbed N) v₃ = deg (PSet L) v₃ at hsp
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact kill_triangle hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
      hxB hyB hv3B hxy hxv hyv hExy hEyv hExv
  · by_cases hC1 : CExtra v₀ w N v₃ = 1
    · -- |FreeN v₃| = 2 > 0, pick γ ∈ FreeN v₃ ⊆ FreeN x ∪ FreeN y, contradicts no_add_of_min!
      have hF2 : (FreeN v₀ c w N v₃).card = 2 := by
        have := FreeN_card hc hw_inj hw_av hN hstar hv3V; rw [hv3d2, if_pos hv3w, hC1] at this; omega
      obtain ⟨γ, hγ⟩ := card_pos.mp (by omega : 0 < (FreeN v₀ c w N v₃).card)
      have hm : γ ∈ FreeN v₀ c w N x ∪ FreeN v₀ c w N y := hFxy.symm ▸ mem_univ _
      rcases mem_union.mp hm with hxF | hyF
      · exact no_add_of_min hN hstar hdeg6 hmin hxB hExv hxF hγ
      · exact no_add_of_min hN hstar hdeg6 hmin hyB hEyv hyF hγ
    · -- CExtra v₃ ≥ 2 > 0: pick γ with v₃ ∈ MVerts γ, partner b ≠ v₃; by no_swap, b ∈ H5Set, contradicting hno_partner!
      obtain ⟨γ, hγ⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N v₃)
      obtain ⟨b, hbv, he⟩ := MVerts_partner hN (mem_filter.mp hγ).2
      have hm : γ ∈ FreeN v₀ c w N x ∪ FreeN v₀ c w N y := hFxy.symm ▸ mem_univ _
      have hbH5 : b ∈ H5Set L v₀ w N := by
        rcases mem_union.mp hm with hxF | hyF
        · exact no_swap_of_min hN hstar hdeg6 hmin hxB hxF he hbv hExv
        · exact no_swap_of_min hN hstar hdeg6 hmin hyB hyF he hbv hEyv
      exact hno_partner γ b hbv he hbH5

-- Helper: general RHS upper bound for Case A!
private lemma caseA_RHS_bound {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    {K4 : Block} (hK4_sub : K4 ⊆ BSet L N) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    let U2u := R₂ \ univ.image w
    let U2c := R₂ ∩ univ.image w
    ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤
      2 * (K4 ∩ R₁).card + 3 * (R₁ \ K4).card + (K4 ∩ U2u).card + 2 * (U2u \ K4).card + (U2c \ K4).card := by
  intro R₁ R₂ U2u U2c
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  rw [sum_H5_MVerts_eq]
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  -- Split H5Set into 5 disjoint pieces inside R₁ ∪ R₂ (since K4 ∩ U2c is disjoint from H5Set)!
  let f (v : Point) : ℕ :=
    if v ∈ K4 ∩ R₁ then 2 else if v ∈ R₁ \ K4 then 3
    else if v ∈ K4 ∩ U2u then 1 else if v ∈ U2u \ K4 then 2
    else if v ∈ U2c \ K4 then 1 else 0
  have hle_f : ∀ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ f v := fun v hv => by
    dsimp only [f]
    rcases mem_union.mp (hH5_sub hv) with h1 | h2
    · by_cases hK : v ∈ K4
      · rw [if_pos (mem_inter.mpr ⟨hK, h1⟩)]; exact le_of_eq ((hB_p v (hK4_sub hK)).1 h1).1
      · rw [if_neg (fun hm => hK (mem_inter.mp hm).1), if_pos (mem_sdiff.mpr ⟨h1, hK⟩)]
        exact (hH5_p v hv).1 h1
    · have hn1 : v ∉ R₁ := disjoint_right.mp hR12_disj h2
      rw [if_neg (fun hm => hn1 (mem_inter.mp hm).2), if_neg (fun hm => hn1 (mem_sdiff.mp hm).1)]
      by_cases hw : v ∈ univ.image w
      · have hnu : v ∉ U2u := fun hm => (mem_sdiff.mp hm).2 hw
        rw [if_neg (fun hm => hnu (mem_inter.mp hm).2), if_neg (fun hm => hnu (mem_sdiff.mp hm).1)]
        by_cases hK : v ∈ K4
        · exact absurd hv ((hB_p v (hK4_sub hK)).2.1 h2 hw).2.2
        · rw [if_pos (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h2, hw⟩, hK⟩)]; exact (hH5_p v hv).2.1 h2 hw
      · have hmu : v ∈ U2u := mem_sdiff.mpr ⟨h2, hw⟩
        by_cases hK : v ∈ K4
        · rw [if_pos (mem_inter.mpr ⟨hK, hmu⟩)]; exact le_of_eq ((hB_p v (hK4_sub hK)).2.2 h2 hw).1
        · rw [if_neg (fun hm => hK (mem_inter.mp hm).1), if_pos (mem_sdiff.mpr ⟨hmu, hK⟩)]
          exact (hH5_p v hv).2.2 h2 hw
  have hsum_le : ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ ∑ v ∈ R₁ ∪ R₂, f v :=
    (sum_le_sum hle_f).trans (sum_le_sum_of_subset hH5_sub)
  have hsum_f : ∑ v ∈ R₁ ∪ R₂, f v =
      2 * (K4 ∩ R₁).card + 3 * (R₁ \ K4).card + (K4 ∩ U2u).card + 2 * (U2u \ K4).card + (U2c \ K4).card := by
    have hR2_part : R₂ = U2u ∪ U2c := by ext v; simp only [U2u, U2c, mem_union, mem_sdiff, mem_inter]; tauto
    have hU2_disj : Disjoint U2u U2c := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hsplit : ∀ S : Block, S = (K4 ∩ S) ∪ (S \ K4) := fun S => by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hsd : ∀ S : Block, Disjoint (K4 ∩ S) (S \ K4) := fun S => disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
    rw [sum_union hR12_disj, hR2_part, sum_union hU2_disj]
    have hsplit_sum : ∀ S : Block, ∑ v ∈ S, f v = ∑ v ∈ K4 ∩ S, f v + ∑ v ∈ S \ K4, f v := fun S => by
      conv_lhs => rw [hsplit S]
      exact sum_union (hsd S)
    rw [hsplit_sum R₁, hsplit_sum U2u, hsplit_sum U2c]
    have h1 : ∑ v ∈ K4 ∩ R₁, f v = 2 * (K4 ∩ R₁).card := by
      have hc1 : ∀ v ∈ K4 ∩ R₁, f v = 2 := fun v hv => by dsimp only [f]; rw [if_pos hv]
      rw [sum_congr rfl hc1, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v ∈ R₁ \ K4, f v = 3 * (R₁ \ K4).card := by
      have hc2 : ∀ v ∈ R₁ \ K4, f v = 3 := fun v hv => by
        dsimp only [f]; rw [if_neg (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1), if_pos hv]
      rw [sum_congr rfl hc2, sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ v ∈ K4 ∩ U2u, f v = (K4 ∩ U2u).card := by
      have hc3 : ∀ v ∈ K4 ∩ U2u, f v = 1 := fun v hv => by
        have hn1 : v ∉ R₁ := disjoint_right.mp hR12_disj (mem_sdiff.mp (mem_inter.mp hv).2).1
        dsimp only [f]; rw [if_neg (fun h => hn1 (mem_inter.mp h).2), if_neg (fun h => hn1 (mem_sdiff.mp h).1), if_pos hv]
      rw [sum_congr rfl hc3, sum_const, smul_eq_mul, mul_one]
    have h4 : ∑ v ∈ U2u \ K4, f v = 2 * (U2u \ K4).card := by
      have hc4 : ∀ v ∈ U2u \ K4, f v = 2 := fun v hv => by
        have hn1 : v ∉ R₁ := disjoint_right.mp hR12_disj (mem_sdiff.mp (mem_sdiff.mp hv).1).1
        dsimp only [f]; rw [if_neg (fun h => hn1 (mem_inter.mp h).2), if_neg (fun h => hn1 (mem_sdiff.mp h).1),
          if_neg (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1), if_pos hv]
      rw [sum_congr rfl hc4, sum_const, smul_eq_mul, mul_comm]
    have h5 : ∑ v ∈ K4 ∩ U2c, f v = 0 := sum_eq_zero fun v hv => by
      have hn1 : v ∉ R₁ := disjoint_right.mp hR12_disj (mem_inter.mp (mem_inter.mp hv).2).1
      have hnu : v ∉ U2u := fun h => (mem_sdiff.mp h).2 (mem_inter.mp (mem_inter.mp hv).2).2
      dsimp only [f]; rw [if_neg (fun h => hn1 (mem_inter.mp h).2), if_neg (fun h => hn1 (mem_sdiff.mp h).1),
        if_neg (fun h => hnu (mem_inter.mp h).2), if_neg (fun h => hnu (mem_sdiff.mp h).1),
        if_neg (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hv).1)]
    have h6 : ∑ v ∈ U2c \ K4, f v = (U2c \ K4).card := by
      have hc6 : ∀ v ∈ U2c \ K4, f v = 1 := fun v hv => by
        have hn1 : v ∉ R₁ := disjoint_right.mp hR12_disj (mem_inter.mp (mem_sdiff.mp hv).1).1
        have hnu : v ∉ U2u := fun h => (mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp hv).1).2
        dsimp only [f]; rw [if_neg (fun h => hn1 (mem_inter.mp h).2), if_neg (fun h => hn1 (mem_sdiff.mp h).1),
          if_neg (fun h => hnu (mem_inter.mp h).2), if_neg (fun h => hnu (mem_sdiff.mp h).1), if_pos hv]
      rw [sum_congr rfl hc6, sum_const, smul_eq_mul, mul_one]
    rw [h1, h2, h3, h4, h5, h6]; omega
  omega

-- Helper: kill (10, 1, 5) when z ∈ R₁ and |U2u ∩ K4| = 1!
set_option maxHeartbeats 1600000 in
private lemma kill_caseA_10_1_5_zR1 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10_eq : (TSet L).card = 10)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {pw x y z : Point}
    (hwB : pw ∈ BSet L N) (hxB : x ∈ BSet L N) (hyB : y ∈ BSet L N) (hzB : z ∈ BSet L N)
    (hwx : pw ≠ x) (hwy : pw ≠ y) (hwz : pw ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxR2 : x ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hyR2 : y ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hwR2 : pw ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hzR1 : z ∈ (V11 v₀).filter fun v => deg (TSet L) v = 1)
    (hEwx : ({pw, x} : Block) ∈ ERem L N) (hExy : ({x, y} : Block) ∈ ERem L N) (hEyz : ({y, z} : Block) ∈ ERem L N)
    (hnot_xz : ({x, z} : Block) ∉ ERem L N) (hnot_yw : ({y, pw} : Block) ∉ ERem L N)
    (hr1_1 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 1)
    (hr2_5 : ((V11 v₀).filter fun v => deg (TSet L) v = 2).card = 5)
    (hu2u_1 : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).card = 1)
    (hu2u_in : x ∉ univ.image w ∨ y ∉ univ.image w ∨ pw ∉ univ.image w) :
    False := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  let U2c := R₂ ∩ univ.image w
  let K4 : Block := {pw, x, y, z}
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hR1_eq : R₁ = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hzR1) (by rw [card_singleton, hr1_1])).symm
  have htp_le2 : (TPSet L v₀).card ≤ 2 := by
    have hU5 : (V11 v₀ \ (R₁ ∪ R₂)).card = 5 := by
      have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)),
          card_union_of_disjoint hR12_disj, hW11, hr1_1, hr2_5]
    have htp := TPSet_card_bound hlin hmax hv₀ hsupp11
    change 2 * (TPSet L v₀).card + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤
      6 * (TSet L).card + (V11 v₀ \ (R₁ ∪ R₂)).card * ((V11 v₀ \ (R₁ ∪ R₂)).card - 1) at htp
    rw [hm10_eq, hr1_1, hr2_5, hU5] at htp; omega
  -- FreeN x ⊔ FreeN y = univ, FreeN z ⊂ FreeN x, FreeN pw = FreeN y!
  have hFx3 : (FreeN v₀ c w N x).card = 3 := by by_cases h : x ∈ univ.image w; exact ((hB_p x hxB).2.1 hxR2 h).2.1; exact ((hB_p x hxB).2.2 hxR2 h).2
  have hFy3 : (FreeN v₀ c w N y).card = 3 := by by_cases h : y ∈ univ.image w; exact ((hB_p y hyB).2.1 hyR2 h).2.1; exact ((hB_p y hyB).2.2 hyR2 h).2
  have hFw3 : (FreeN v₀ c w N pw).card = 3 := by by_cases h : pw ∈ univ.image w; exact ((hB_p pw hwB).2.1 hwR2 h).2.1; exact ((hB_p pw hwB).2.2 hwR2 h).2
  have hFz2 : (FreeN v₀ c w N z).card = 2 := ((hB_p z hzB).1 hzR1).2
  have hdxy : Disjoint (FreeN v₀ c w N x) (FreeN v₀ c w N y) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hxB hExy h1 h2
  have hFxy : FreeN v₀ c w N x ∪ FreeN v₀ c w N y = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hdxy, hFx3, hFy3, card_univ, Fintype.card_fin])
  have hFz_sub : FreeN v₀ c w N z ⊆ FreeN v₀ c w N x := fun γ hγ => by
    have hm : γ ∈ FreeN v₀ c w N x ∪ FreeN v₀ c w N y := hFxy.symm ▸ mem_univ _
    exact (mem_union.mp hm).resolve_right (fun hyF => no_add_of_min hN hstar hdeg6 hmin hyB hEyz hyF hγ)
  have hFw_eq : FreeN v₀ c w N pw = FreeN v₀ c w N y := eq_of_subset_of_card_le (fun γ hγ => by
    have hm : γ ∈ FreeN v₀ c w N x ∪ FreeN v₀ c w N y := hFxy.symm ▸ mem_univ _
    exact (mem_union.mp hm).resolve_left (fun hxF => no_add_of_min hN hstar hdeg6 hmin hxB (by rw [pair_comm]; exact hEwx) hxF hγ)) (by omega)
  have htotS : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card + ∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 30 := by
    rw [← sum_union hdxy, hFxy, sum_SCol6_card hmax hc, hm10_eq]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hSx_le18 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card ≤ 18 := by
    calc _ ≤ ∑ _γ ∈ FreeN v₀ c w N x, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
      _ = 18 := by rw [sum_const, hFx3]; decide
  have hSy_le18 : ∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card ≤ 18 := by
    calc _ ≤ ∑ _γ ∈ FreeN v₀ c w N y, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
      _ = 18 := by rw [sum_const, hFy3]; decide
  have hSx_div : 3 ∣ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card := dvd_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
  have htotR : ∑ γ ∈ FreeN v₀ c w N x, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card +
      ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v := by
    rw [← sum_union hdxy, hFxy, sum_H5_MVerts_eq]
  have hmix := mixed_R2_R1_gain_sum hsize hlin hcov hmax hv₀ hc hpair hw_av hN hstar hdeg6 hmin
    hxz hxB hzB (mem_filter.mp hxR2).1 (mem_filter.mp hzR1).1 (hR1_sub hzR1) hnot_xz hFx3 hFz2 hFz_sub
  -- Any v ∈ U2c \ K4 with {x, v}, {y, v} ∈ ERem cannot be in H5Set!
  have hnot_H5_of_xyE : ∀ v ∈ U2c, ({x, v} : Block) ∈ ERem L N → ({y, v} : Block) ∈ ERem L N → v ∉ H5Set L v₀ w N := by
    intro v hv hExv hEyv hvH5
    have hvR2 := (mem_inter.mp hv).1; have hvw := (mem_inter.mp hv).2
    have hC1 : CExtra v₀ w N v = 1 := le_antisymm ((hH5_p v hvH5).2.1 hvR2 hvw) (mem_filter.mp hvH5).2.2
    have hF2 : (FreeN v₀ c w N v).card = 2 := by
      have := FreeN_card hc hw_inj hw_av hN hstar (mem_filter.mp hvR2).1; rw [(mem_filter.mp hvR2).2, if_pos hvw, hC1] at this; omega
    obtain ⟨γ, hγ⟩ := card_pos.mp (by omega : 0 < (FreeN v₀ c w N v).card)
    rcases mem_union.mp (hFxy.symm ▸ mem_univ γ) with hxF | hyF
    · exact no_add_of_min hN hstar hdeg6 hmin hxB hExv hxF hγ
    · exact no_add_of_min hN hstar hdeg6 hmin hyB hEyv hyF hγ
  -- Note U2u has card 1, so only ONE of {x, y, pw} is outside univ.image w!
  have huniq_u2u : ∀ a b : Point, a ∈ R₂ → b ∈ R₂ → a ∉ univ.image w → b ∉ univ.image w → a = b := fun a b ha hb hna hnb => by
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hu2u_1
    have h1 : a = u := mem_singleton.mp (hu_eq ▸ mem_sdiff.mpr ⟨ha, hna⟩)
    have h2 : b = u := mem_singleton.mp (hu_eq ▸ mem_sdiff.mpr ⟨hb, hnb⟩)
    exact h1.trans h2.symm
  -- Also |R₂ \ {pw, x, y}| = 2, and both vertices are in U2c!
  have hR2_rem2 : (R₂ \ ({pw, x, y} : Block)).card = 2 := by
    have hsub : ({pw, x, y} : Block) ⊆ R₂ := fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl; exact hwR2; exact hxR2; exact hyR2
    rw [card_sdiff_of_subset hsub, hr2_5, card_insert_of_notMem (by simp [hwx, hwy]), card_pair hxy]
  obtain ⟨v₁, v₂, hv12, hv12_eq⟩ := card_eq_two.mp hR2_rem2
  have hv1m : v₁ ∈ R₂ \ ({pw, x, y} : Block) := hv12_eq ▸ by simp
  have hv2m : v₂ ∈ R₂ \ ({pw, x, y} : Block) := hv12_eq ▸ by simp
  have hv1R2 := (mem_sdiff.mp hv1m).1; have hv2R2 := (mem_sdiff.mp hv2m).1
  have hv1nK : v₁ ∉ ({pw, x, y} : Block) := (mem_sdiff.mp hv1m).2
  have hv2nK : v₂ ∉ ({pw, x, y} : Block) := (mem_sdiff.mp hv2m).2
  have hv1w : v₁ ∈ univ.image w := by
    by_contra hnw; rcases hu2u_in with hxnw | hynw | hwnw
    · exact hv1nK (huniq_u2u v₁ x hv1R2 hxR2 hnw hxnw ▸ by simp)
    · exact hv1nK (huniq_u2u v₁ y hv1R2 hyR2 hnw hynw ▸ by simp)
    · exact hv1nK (huniq_u2u v₁ pw hv1R2 hwR2 hnw hwnw ▸ by simp)
  have hv2w : v₂ ∈ univ.image w := by
    by_contra hnw; rcases hu2u_in with hxnw | hynw | hwnw
    · exact hv2nK (huniq_u2u v₂ x hv2R2 hxR2 hnw hxnw ▸ by simp)
    · exact hv2nK (huniq_u2u v₂ y hv2R2 hyR2 hnw hynw ▸ by simp)
    · exact hv2nK (huniq_u2u v₂ pw hv2R2 hwR2 hnw hwnw ▸ by simp)
  have hR2_eq5 : R₂ = {pw, x, y, v₁, v₂} := by
    ext v; simp only [mem_insert, mem_singleton]
    constructor
    · intro hv; by_cases h : v ∈ ({pw, x, y} : Block)
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
      · have hm : v ∈ ({v₁, v₂} : Block) := hv12_eq ▸ mem_sdiff.mpr ⟨hv, h⟩
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl|rfl; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl|rfl|rfl|rfl|rfl); exact hwR2; exact hxR2; exact hyR2; exact hv1R2; exact hv2R2
  rcases hu2u_in with hxnw | hynw | hwnw
  · -- Subcase 1: x ∉ image w, y, pw ∈ image w!
    have hyw : y ∈ univ.image w := by by_contra h; exact hxy (huniq_u2u x y hxR2 hyR2 hxnw h)
    have hww : pw ∈ univ.image w := by by_contra h; exact hwx (huniq_u2u pw x hwR2 hxR2 h hxnw)
    have hyC0 := ((hB_p y hyB).2.1 hyR2 hyw).1; have hwC0 := ((hB_p pw hwB).2.1 hwR2 hww).1
    have hxC1 := ((hB_p x hxB).2.2 hxR2 hxnw).1
    -- {y, pw} ∈ TPSet and |Bcomm(y, pw)| ≤ 2!
    obtain ⟨tyw, htywT, hsub_yw⟩ : ∃ t ∈ TSet L, ({y, pw} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hwR2).1 hwy.symm hnot_yw with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    have hyw_tp : ({y, pw} : Block) ∈ TPSet L v₀ := (mem_TPSet hwy.symm (mem_union_right _ hyR2) (mem_union_right _ hwR2)).mpr ⟨tyw, htywT, hsub_yw⟩
    have hBcomm_yw : (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 2 :=
      (card_le_card (inter_subset_inter (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hyR2).1 hyC0)
                                        (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hwR2).1 hwC0))).trans
        (NT_inter_le2_of_common_triple hlin hmax hwy.symm (mem_filter.mp hyR2).2 (mem_filter.mp hwR2).2 htywT (hsub_yw (by simp)) (hsub_yw (by simp)))
    have hpg_y := pair_gain_le2 hlin hmax hv₀ hc hpair hw_av hFy3 hwy.symm
      (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFw_eq.symm ▸ hγ)).2.1) hBcomm_yw
    have hgain_y : ∑ γ ∈ FreeN v₀ c w N y, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase y).erase pw \ (BadERem L v₀ N y ∩ BadERem L v₀ N pw)).card ≤
        ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card :=
      sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hyB hwB hγ (hFw_eq.symm ▸ hγ)
    -- Show LHS ≥ 5!
    have hLHS5 : 5 ≤ ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v := by
      obtain ⟨k, hk⟩ := hSx_div
      have hcases : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨
                    ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨
                    ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
      rcases hcases with h18 | h15 | h12
      · have h2 := hpg_y.2.2.1 (by omega); dsimp only at h2; omega
      · have h1 := (hmix.2 hxnw).1 h15; have h2 := hpg_y.2.1 (by omega); dsimp only at h1 h2; omega
      · have h1 := (hmix.2 hxnw).2.1 h12; have h2 := hpg_y.1 (by omega); dsimp only at h1 h2; omega
    -- Show at least one of v₁, v₂ is NOT in H5Set ⇒ RHS ≤ 4!
    have hex_notH5 : v₁ ∉ H5Set L v₀ w N ∨ v₂ ∉ H5Set L v₀ w N := by
      by_contra hboth; push Not at hboth
      -- For each v ∈ {v₁, v₂}, {x, v} ∉ ERem ∨ {y, v} ∉ ERem!
      have hv1_bad : ({x, v₁} : Block) ∉ ERem L N ∨ ({y, v₁} : Block) ∉ ERem L N := by
        by_contra h; push Not at h; exact hnot_H5_of_xyE v₁ (mem_inter.mpr ⟨hv1R2, hv1w⟩) h.1 h.2 hboth.1
      have hv2_bad : ({x, v₂} : Block) ∉ ERem L N ∨ ({y, v₂} : Block) ∉ ERem L N := by
        by_contra h; push Not at h; exact hnot_H5_of_xyE v₂ (mem_inter.mpr ⟨hv2R2, hv2w⟩) h.1 h.2 hboth.2
      have hxv1 : x ≠ v₁ := fun h => hv1nK (h ▸ by simp); have hyv1 : y ≠ v₁ := fun h => hv1nK (h ▸ by simp)
      have hxv2 : x ≠ v₂ := fun h => hv2nK (h ▸ by simp); have hyv2 : y ≠ v₂ := fun h => hv2nK (h ▸ by simp)
      -- Each of v₁, v₂ gives EITHER {x, v} ∈ TPSet OR {y, v} ∈ TPSet OR ∃ γ, {x, v} ∈ ExtraN γ!
      have hclass : ∀ v ∈ ({v₁, v₂} : Block), v ∈ R₂ → v ∉ ({pw, x, y} : Block) →
          (({x, v} : Block) ∉ ERem L N ∨ ({y, v} : Block) ∉ ERem L N) →
          (∃ p ∈ TPSet L v₀, p = {x, v} ∨ p = {y, v}) ∨ (∃ γ : Fin 6, ({x, v} : Block) ∈ ExtraN v₀ w N γ) := by
        intro v _ hvR2 hvnK hbad
        have hxv : x ≠ v := fun h => hvnK (h ▸ by simp); have hyv : y ≠ v := fun h => hvnK (h ▸ by simp)
        rcases hbad with hnx | hny
        · rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hvR2).1 hxv hnx with ⟨t, htT, hsub⟩ | h
          · exact Or.inl ⟨{x, v}, (mem_TPSet hxv (mem_union_right _ hxR2) (mem_union_right _ hvR2)).mpr ⟨t, htT, hsub⟩, Or.inl rfl⟩
          · exact Or.inr h
        · rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hvR2).1 hyv hny with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · exact Or.inl ⟨{y, v}, (mem_TPSet hyv (mem_union_right _ hyR2) (mem_union_right _ hvR2)).mpr ⟨t, htT, hsub⟩, Or.inr rfl⟩
          · exfalso; have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, v}, hγ, mem_insert_self _ _⟩⟩⟩; omega
      have hc1 := hclass v₁ (by simp) hv1R2 hv1nK hv1_bad
      have hc2 := hclass v₂ (by simp) hv2R2 hv2nK hv2_bad
      have hcxz : ({x, z} : Block) ∈ TPSet L v₀ ∨ ∃ γ : Fin 6, ({x, z} : Block) ∈ ExtraN v₀ w N γ := by
        rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hzR1).1 hxz hnot_xz with ⟨t, htT, hsub⟩ | h
        · exact Or.inl ((mem_TPSet hxz (mem_union_right _ hxR2) (mem_union_left _ hzR1)).mpr ⟨t, htT, hsub⟩)
        · exact Or.inr h
      have hex_uniq : ∀ a b : Point, a ≠ x → b ≠ x → (∃ γ, ({x, a} : Block) ∈ ExtraN v₀ w N γ) → (∃ γ, ({x, b} : Block) ∈ ExtraN v₀ w N γ) → a = b := by
        rintro a b hax hbx ⟨γa, ha⟩ ⟨γb, hb⟩
        obtain ⟨γ0, hγ0⟩ := card_eq_one.mp hxC1
        have h1 : γa = γ0 := mem_singleton.mp (hγ0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, a}, ha, mem_insert_self _ _⟩⟩)
        have h2 : γb = γ0 := mem_singleton.mp (hγ0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, b}, hb, mem_insert_self _ _⟩⟩)
        exact MVerts_partner_unique hN ha ((h2.trans h1.symm) ▸ hb) hax
      have hcard3 : ∀ p1 p2 : Block, p1 ∈ TPSet L v₀ → p2 ∈ TPSet L v₀ → p1 ≠ p2 → p1 ≠ {y, pw} → p2 ≠ {y, pw} → False := by
        intro p1 p2 h1 h2 h12' h1y h2y
        have h3 : 3 ≤ (TPSet L v₀).card := by
          have hle := card_le_card (show ({p1, p2, {y, pw}} : Space) ⊆ TPSet L v₀ from fun q hq => by
            simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl|rfl|rfl; exact h1; exact h2; exact hyw_tp)
          rw [card_insert_of_notMem (by simp [h12', h1y]), card_pair h2y] at hle; exact hle
        omega
      have hv1z : v₁ ≠ z := fun h => disjoint_right.mp hR12_disj hv1R2 (h ▸ hzR1)
      have hv2z : v₂ ≠ z := fun h => disjoint_right.mp hR12_disj hv2R2 (h ▸ hzR1)
      have hne_p : ∀ (a b : Point) (pa pb : Block), a ≠ b → a ∉ ({pw, x, y} : Block) → b ∉ ({pw, x, y} : Block) →
          (pa = {x, a} ∨ pa = {y, a}) → (pb = {x, b} ∨ pb = {y, b}) → pa ≠ pb := by
        intro a b pa pb hab han hbn hpa hpb heq
        have ham : a ∈ pb := by rcases hpa with rfl|rfl <;> exact heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases hpb with rfl|rfl <;> (simp only [mem_insert, mem_singleton] at ham; rcases ham with h|h; exact han (h ▸ by simp); exact hab h)
      have hne_yw : ∀ (a : Point) (pa : Block), a ∉ ({pw, x, y} : Block) → (pa = {x, a} ∨ pa = {y, a}) → pa ≠ {y, pw} := by
        intro a pa han hpa heq
        have ham : a ∈ ({y, pw} : Block) := by rcases hpa with rfl|rfl <;> exact heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at ham; rcases ham with h|h <;> exact han (h ▸ by simp)
      have hznK : z ∉ ({pw, x, y} : Block) := by simp [hwz.symm, hxz.symm, hyz.symm]
      rcases hc1 with ⟨p1, hp1, hp1eq⟩ | he1
      · rcases hc2 with ⟨p2, hp2, hp2eq⟩ | he2
        · exact hcard3 p1 p2 hp1 hp2 (hne_p v₁ v₂ p1 p2 hv12 hv1nK hv2nK hp1eq hp2eq) (hne_yw v₁ p1 hv1nK hp1eq) (hne_yw v₂ p2 hv2nK hp2eq)
        · rcases hcxz with hxz_tp | hexz
          · exact hcard3 p1 {x, z} hp1 hxz_tp (hne_p v₁ z p1 {x, z} hv1z hv1nK hznK hp1eq (Or.inl rfl)) (hne_yw v₁ p1 hv1nK hp1eq) (hne_yw z {x, z} hznK (Or.inl rfl))
          · exact hv2z (hex_uniq v₂ z hxv2.symm hxz.symm he2 hexz)
      · rcases hc2 with ⟨p2, hp2, hp2eq⟩ | he2
        · rcases hcxz with hxz_tp | hexz
          · exact hcard3 p2 {x, z} hp2 hxz_tp (hne_p v₂ z p2 {x, z} hv2z hv2nK hznK hp2eq (Or.inl rfl)) (hne_yw v₂ p2 hv2nK hp2eq) (hne_yw z {x, z} hznK (Or.inl rfl))
          · exact hv1z (hex_uniq v₁ z hxv1.symm hxz.symm he1 hexz)
        · exact hv12 (hex_uniq v₁ v₂ hxv1.symm hxv2.symm he1 he2)
    -- Now RHS ≤ 4!
    have hRHS_le4 : ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ 4 := by
      have hsub : H5Set L v₀ w N ⊆ if v₁ ∉ H5Set L v₀ w N then {z, x, v₂} else {z, x, v₁} := fun v hv => by
        rcases mem_union.mp (hH5_sub hv) with h1 | h2
        · change v ∈ R₁ at h1; rw [hR1_eq, mem_singleton] at h1; split_ifs <;> simp [h1]
        · change v ∈ R₂ at h2; rw [hR2_eq5, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h2
          rcases h2 with h | h | h | h | h
          · subst v; exact absurd hv ((hB_p pw hwB).2.1 hwR2 hww).2.2
          · subst v; split_ifs <;> simp
          · subst v; exact absurd hv ((hB_p y hyB).2.1 hyR2 hyw).2.2
          · subst v; split_ifs with h1n
            · simp
            · exact absurd hv h1n
          · subst v; split_ifs with h1n
            · exact absurd hv (hex_notH5.resolve_left (not_not.mpr h1n))
            · simp
      have hle_c : ∀ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ if v = z then 2 else 1 := fun v hv => by
        by_cases hvz : v = z
        · rw [if_pos hvz, hvz]; exact le_of_eq ((hB_p z hzB).1 hzR1).1
        · rw [if_neg hvz]
          have hvR2 : v ∈ R₂ := (mem_union.mp (hH5_sub hv)).resolve_left (fun h => hvz (mem_singleton.mp (hR1_eq ▸ h)))
          by_cases hvx : v = x
          · rw [hvx]; exact le_of_eq hxC1
          · have hvw : v ∈ univ.image w := by by_contra hnw; exact hvx (huniq_u2u v x hvR2 hxR2 hnw hxnw)
            exact (hH5_p v hv).2.1 hvR2 hvw
      have hsum_le := (sum_le_sum hle_c).trans (sum_le_sum_of_subset hsub)
      have hz_ne_v2 : z ≠ v₂ := fun h => disjoint_left.mp hR12_disj hzR1 (h ▸ hv2R2)
      have hz_ne_v1 : z ≠ v₁ := fun h => disjoint_left.mp hR12_disj hzR1 (h ▸ hv1R2)
      have hx_ne_v2 : x ≠ v₂ := fun h => hv2nK (h ▸ by simp)
      have hx_ne_v1 : x ≠ v₁ := fun h => hv1nK (h ▸ by simp)
      split_ifs at hsum_le
      · have hval : (∑ v ∈ ({z, x, v₁} : Block), (if v = z then 2 else 1)) = 4 := by
          rw [sum_insert (show z ∉ ({x, v₁} : Block) from by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxz.symm, hz_ne_v1⟩),
              sum_pair hx_ne_v1]
          simp only [ite_true, if_neg hxz, if_neg hz_ne_v1.symm]; decide
        exact hsum_le.trans (le_of_eq hval)
      · have hval : (∑ v ∈ ({z, x, v₂} : Block), (if v = z then 2 else 1)) = 4 := by
          rw [sum_insert (show z ∉ ({x, v₂} : Block) from by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxz.symm, hz_ne_v2⟩),
              sum_pair hx_ne_v2]
          simp only [ite_true, if_neg hxz, if_neg hz_ne_v2.symm]; decide
        exact hsum_le.trans (le_of_eq hval)
    omega
  · -- Subcase 2: y ∉ image w, x, pw ∈ image w!
    have hxw : x ∈ univ.image w := by by_contra h; exact hxy (huniq_u2u x y hxR2 hyR2 h hynw)
    have hww : pw ∈ univ.image w := by by_contra h; exact hwy (huniq_u2u pw y hwR2 hyR2 h hynw)
    have hxC0 := ((hB_p x hxB).2.1 hxR2 hxw).1; have hwC0 := ((hB_p pw hwB).2.1 hwR2 hww).1
    have hyC1 := ((hB_p y hyB).2.2 hyR2 hynw).1
    -- Both {x, z} and {y, pw} ∈ TPSet (since CExtra x = CExtra pw = 0), exhausting maxTp = 2!
    obtain ⟨txz, htxzT, hsub_xz⟩ : ∃ t ∈ TSet L, ({x, z} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hzR1).1 hxz hnot_xz with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N x := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, z}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    obtain ⟨tyw, htywT, hsub_yw⟩ : ∃ t ∈ TSet L, ({y, pw} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hwR2).1 hwy.symm hnot_yw with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N pw := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩; omega
    have hxz_tp : ({x, z} : Block) ∈ TPSet L v₀ := (mem_TPSet hxz (mem_union_right _ hxR2) (mem_union_left _ hzR1)).mpr ⟨txz, htxzT, hsub_xz⟩
    have hyw_tp : ({y, pw} : Block) ∈ TPSet L v₀ := (mem_TPSet hwy.symm (mem_union_right _ hyR2) (mem_union_right _ hwR2)).mpr ⟨tyw, htywT, hsub_yw⟩
    have hxz_ne_yw : ({x, z} : Block) ≠ {y, pw} := fun h => by
      have : x ∈ ({y, pw} : Block) := h ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
      rcases this with h|h; exact hxy h; exact hwx h.symm
    have hTP_eq : TPSet L v₀ = {{x, z}, {y, pw}} := (eq_of_subset_of_card_le
      (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl|rfl; exact hxz_tp; exact hyw_tp)
      (by rw [card_pair hxz_ne_yw]; exact htp_le2)).symm
    -- y's unique extra edge {y, e_y} lies in γ_y ∈ FreeN x ⇒ by no_swap at x, e_y ∈ H5Set ⊆ R₁ ∪ R₂!
    obtain ⟨γy, hγy⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N y)
    obtain ⟨ey, hey_y, hey_ex⟩ := MVerts_partner hN (mem_filter.mp hγy).2
    have hγy_Fx : γy ∈ FreeN v₀ c w N x := by
      have hm : γy ∈ FreeN v₀ c w N x ∪ FreeN v₀ c w N y := hFxy.symm ▸ mem_univ _
      exact (mem_union.mp hm).resolve_right (fun hyF => (mem_filter.mp hyF).2.2 (mem_filter.mp hγy).2)
    have hey_H5 : ey ∈ H5Set L v₀ w N := no_swap_of_min hN hstar hdeg6 hmin hxB hγy_Fx hey_ex hey_y hExy
    have hey_R12 : ey ∈ R₁ ∪ R₂ := hH5_sub hey_H5
    -- Show ey ∉ NT L pw (else {pw, ey} ∈ TPSet = {{x, z}, {y, pw}}, impossible since ey ≠ y and ey ≠ pw)!
    have hey_not_NT : ey ∉ NT L pw := fun hm => by
      obtain ⟨t, htT, hwt, heyt, hey_w⟩ := (mem_filter.mp hm).2
      have hp : ({pw, ey} : Block) ∈ TPSet L v₀ := (mem_TPSet hey_w.symm (mem_union_right _ hwR2) hey_R12).mpr
        ⟨t, htT, fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl; exact hwt; exact heyt⟩
      rw [hTP_eq, mem_insert, mem_singleton] at hp
      rcases hp with h1 | h2
      · have : pw ∈ ({x, z} : Block) := h1 ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
        rcases this with h|h; exact hwx h; exact hwz h
      · have : ey ∈ ({y, pw} : Block) := h2 ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at this
        rcases this with h|h; exact hey_y h; exact hey_w h
    -- Hence |BadERem y ∩ BadERem pw| ≤ |NT y ∩ NT pw| ≤ 2!
    have hBcomm_yw : (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 2 := by
      have hsub1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hyR2).1 hyC1 hey_ex hey_y
      have hsub2 := BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hwR2).1 hwC0
      have hsub : BadERem L v₀ N y ∩ BadERem L v₀ N pw ⊆ NT L y ∩ NT L pw := fun a ha => by
        have h1 := hsub1 (mem_inter.mp ha).1; have h2 := hsub2 (mem_inter.mp ha).2
        rcases mem_insert.mp h1 with rfl | haNT
        · exact absurd h2 hey_not_NT
        · exact mem_inter.mpr ⟨haNT, h2⟩
      exact (card_le_card hsub).trans (NT_inter_le2_of_common_triple hlin hmax hwy.symm (mem_filter.mp hyR2).2 (mem_filter.mp hwR2).2 htywT (hsub_yw (by simp)) (hsub_yw (by simp)))
    -- pair_gain_le2 on (y, pw) + mixed_R2_R1 on (x, z) (x ∈ image w) gives LHS ≥ 6 > 5 ≥ RHS!
    have hpg_y := pair_gain_le2 hlin hmax hv₀ hc hpair hw_av hFy3 hwy.symm
      (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFw_eq.symm ▸ hγ)).2.1) hBcomm_yw
    have hgain_y : ∑ γ ∈ FreeN v₀ c w N y, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase y).erase pw \ (BadERem L v₀ N y ∩ BadERem L v₀ N pw)).card ≤
        ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card :=
      sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hyB hwB hγ (hFw_eq.symm ▸ hγ)
    have hLHS6 : 6 ≤ ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v := by
      obtain ⟨k, hk⟩ := hSx_div
      have hcases : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨
                    ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨
                    ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
      rcases hcases with h18 | h15 | h12
      · have h2 := hpg_y.2.2.1 (by omega); dsimp only at h2; omega
      · have h1 := (hmix.1 hxw).1 h15; have h2 := hpg_y.2.1 (by omega); dsimp only at h1 h2; omega
      · have h1 := (hmix.1 hxw).2.1 h12; have h2 := hpg_y.1 (by omega); dsimp only at h1 h2; omega
    have hRHS_le5 : ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ 5 := by
      have h1 := caseA_RHS_bound hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
        (K4 := K4) (fun v hv => by simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact hwB; exact hxB; exact hyB; exact hzB)
      rw [sum_H5_MVerts_eq] at h1
      change ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤
        2 * (K4 ∩ R₁).card + 3 * (R₁ \ K4).card + (K4 ∩ U2u).card + 2 * (U2u \ K4).card + (U2c \ K4).card at h1
      have hKR1 : (K4 ∩ R₁).card = 1 := by
        have : K4 ∩ R₁ = {z} := by ext v; simp only [K4, hR1_eq, mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
        rw [this, card_singleton]
      have hR1m : (R₁ \ K4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hv1 := (mem_sdiff.mp hv).1; rw [hR1_eq, mem_singleton] at hv1; exact (mem_sdiff.mp hv).2 (by simp [K4, hv1]))
      have hU2u_eq : U2u = {y} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyR2, hynw⟩)) (by rw [card_singleton, hu2u_1])).symm
      have hKU2u : (K4 ∩ U2u).card = 1 := by
        have : K4 ∩ U2u = {y} := by ext v; simp only [K4, hU2u_eq, mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
        rw [this, card_singleton]
      have hU2um : (U2u \ K4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hv1 := (mem_sdiff.mp hv).1; rw [hU2u_eq, mem_singleton] at hv1; exact (mem_sdiff.mp hv).2 (by simp [K4, hv1]))
      have hsub_u2c : U2c \ K4 ⊆ R₂ \ ({pw, x, y} : Block) := fun v hv => by
        have hv1 := (mem_inter.mp (mem_sdiff.mp hv).1).1; have hv2 := (mem_sdiff.mp hv).2
        refine mem_sdiff.mpr ⟨hv1, fun hm => hv2 ?_⟩
        simp only [mem_insert, mem_singleton] at hm
        simp only [K4, mem_insert, mem_singleton]
        rcases hm with rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
      have hU2cm : (U2c \ K4).card ≤ 2 := (card_le_card hsub_u2c).trans (by rw [hR2_rem2])
      omega
    omega
  · -- Subcase 3: pw ∉ image w, x, y ∈ image w!
    have hxw : x ∈ univ.image w := by by_contra h; exact hwx (huniq_u2u pw x hwR2 hxR2 hwnw h)
    have hyw : y ∈ univ.image w := by by_contra h; exact hwy (huniq_u2u pw y hwR2 hyR2 hwnw h)
    have hxC0 := ((hB_p x hxB).2.1 hxR2 hxw).1; have hyC0 := ((hB_p y hyB).2.1 hyR2 hyw).1
    have hwC1 := ((hB_p pw hwB).2.2 hwR2 hwnw).1
    -- Both {x, z} and {y, pw} ∈ TPSet, exhausting maxTp = 2!
    obtain ⟨txz, htxzT, hsub_xz⟩ : ∃ t ∈ TSet L, ({x, z} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hzR1).1 hxz hnot_xz with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N x := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, z}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    obtain ⟨tyw, htywT, hsub_yw⟩ : ∃ t ∈ TSet L, ({y, pw} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hwR2).1 hwy.symm hnot_yw with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    have hxz_tp : ({x, z} : Block) ∈ TPSet L v₀ := (mem_TPSet hxz (mem_union_right _ hxR2) (mem_union_left _ hzR1)).mpr ⟨txz, htxzT, hsub_xz⟩
    have hyw_tp : ({y, pw} : Block) ∈ TPSet L v₀ := (mem_TPSet hwy.symm (mem_union_right _ hyR2) (mem_union_right _ hwR2)).mpr ⟨tyw, htywT, hsub_yw⟩
    have hxz_ne_yw : ({x, z} : Block) ≠ {y, pw} := fun h => by
      have : x ∈ ({y, pw} : Block) := h ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
      rcases this with h|h; exact hxy h; exact hwx h.symm
    have hTP_eq : TPSet L v₀ = {{x, z}, {y, pw}} := (eq_of_subset_of_card_le
      (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl|rfl; exact hxz_tp; exact hyw_tp)
      (by rw [card_pair hxz_ne_yw]; exact htp_le2)).symm
    -- Both v₁, v₂ ∈ U2c \ K4 have {x, v_i}, {y, v_i} ∈ ERem (since CExtra x = CExtra y = 0 and TPSet = {{x, z}, {y, pw}})!
    -- So NEITHER v₁ nor v₂ is in H5Set! Hence H5Set ⊆ {z, pw}, giving RHS ≤ 3!
    have hv_notH5 : ∀ v ∈ ({v₁, v₂} : Block), v ∉ H5Set L v₀ w N := fun v hv => by
      have hvR2 : v ∈ R₂ := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hv1R2; exact hv2R2
      have hvw : v ∈ univ.image w := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hv1w; exact hv2w
      have hvnK : v ∉ ({pw, x, y} : Block) := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hv1nK; exact hv2nK
      have hxv : x ≠ v := fun h => hvnK (h ▸ by simp); have hyv : y ≠ v := fun h => hvnK (h ▸ by simp)
      have hExv : ({x, v} : Block) ∈ ERem L N := by
        by_contra hnot
        rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hvR2).1 hxv hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
        · have hp : ({x, v} : Block) ∈ TPSet L v₀ := (mem_TPSet hxv (mem_union_right _ hxR2) (mem_union_right _ hvR2)).mpr ⟨t, htT, hsub⟩
          rw [hTP_eq, mem_insert, mem_singleton] at hp; rcases hp with h1 | h2
          · have : v ∈ ({x, z} : Block) := h1 ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at this
            rcases this with h|h; exact hxv h.symm; exact disjoint_right.mp hR12_disj hvR2 (h ▸ hzR1)
          · have : v ∈ ({y, pw} : Block) := h2 ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at this
            rcases this with h|h; exact hvnK (h ▸ by simp); exact hvnK (h ▸ by simp)
        · have : 0 < CExtra v₀ w N x := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, v}, hγ, mem_insert_self _ _⟩⟩⟩; omega
      have hEyv : ({y, v} : Block) ∈ ERem L N := by
        by_contra hnot
        rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hvR2).1 hyv hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
        · have hp : ({y, v} : Block) ∈ TPSet L v₀ := (mem_TPSet hyv (mem_union_right _ hyR2) (mem_union_right _ hvR2)).mpr ⟨t, htT, hsub⟩
          rw [hTP_eq, mem_insert, mem_singleton] at hp; rcases hp with h1 | h2
          · have : y ∈ ({x, z} : Block) := h1 ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
            rcases this with h|h; exact hxy h.symm; exact hyz h
          · have : v ∈ ({y, pw} : Block) := h2 ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at this
            rcases this with h|h; exact hvnK (h ▸ by simp); exact hvnK (h ▸ by simp)
        · have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, v}, hγ, mem_insert_self _ _⟩⟩⟩; omega
      exact hnot_H5_of_xyE v (mem_inter.mpr ⟨hvR2, hvw⟩) hExv hEyv
    have hRHS_le3 : ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ 3 := by
      have hsub : H5Set L v₀ w N ⊆ {z, pw} := fun v hv => by
        rcases mem_union.mp (hH5_sub hv) with h1 | h2
        · change v ∈ R₁ at h1; rw [hR1_eq, mem_singleton] at h1; simp [h1]
        · change v ∈ R₂ at h2; rw [hR2_eq5, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h2
          rcases h2 with h | h | h | h | h
          · subst v; simp
          · subst v; exact absurd hv ((hB_p x hxB).2.1 hxR2 hxw).2.2
          · subst v; exact absurd hv ((hB_p y hyB).2.1 hyR2 hyw).2.2
          · subst v; exact absurd hv (hv_notH5 v₁ (mem_insert_self _ _))
          · subst v; exact absurd hv (hv_notH5 v₂ (mem_insert_of_mem (mem_singleton_self _)))
      have hle : ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ ∑ v ∈ ({z, pw} : Block), CExtra v₀ w N v := sum_le_sum_of_subset hsub
      rw [sum_pair hwz.symm, ((hB_p z hzB).1 hzR1).1, hwC1] at hle; exact hle
    -- Both sides have le3 ⇒ LHS ≥ 4 > 3 ≥ RHS!
    obtain ⟨γw, hγw⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N pw)
    obtain ⟨ew, hew_w, hew_ex⟩ := MVerts_partner hN (mem_filter.mp hγw).2
    have hBcomm_yw3 : (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 3 := by
      have hsub1 := BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hyR2).1 hyC0
      have hsub2 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hwR2).1 hwC1 hew_ex hew_w
      have hsub : BadERem L v₀ N y ∩ BadERem L v₀ N pw ⊆ insert ew (NT L y ∩ NT L pw) := fun a ha => by
        have h1 := hsub1 (mem_inter.mp ha).1; have h2 := hsub2 (mem_inter.mp ha).2
        rcases mem_insert.mp h2 with rfl | h2'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨h1, h2'⟩)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
        have := NT_inter_le2_of_common_triple hlin hmax hwy.symm (mem_filter.mp hyR2).2 (mem_filter.mp hwR2).2 htywT (hsub_yw (by simp)) (hsub_yw (by simp)); omega))
    have hpg_y := pair_gain_le3 hmax hv₀ hc hpair hw_av hFy3 hwy.symm
      (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFw_eq.symm ▸ hγ)).2.1) hBcomm_yw3
    have hgain_y : ∑ γ ∈ FreeN v₀ c w N y, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase y).erase pw \ (BadERem L v₀ N y ∩ BadERem L v₀ N pw)).card ≤
        ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card :=
      sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hyB hwB hγ (hFw_eq.symm ▸ hγ)
    obtain ⟨k, hk⟩ := hSx_div
    have hcases : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨
                  ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨
                  ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
    rcases hcases with h18 | h15 | h12
    · have h2 := hpg_y.2.1 (by omega); dsimp only at h2; omega
    · have h1 := (hmix.1 hxw).1 h15; have h2 := hpg_y.1 (by omega); dsimp only at h2; omega
    · have h1 := (hmix.1 hxw).2.1 h12; omega


/- Part 3B Step B: kill_caseA_10_0_7_u2u2 + kill_case_A + paired6_colorable -/

-- Helper: kill (10, 0, 7) when |K4 ∩ U2u| = 2!
set_option maxHeartbeats 1600000 in
private lemma kill_caseA_10_0_7_u2u2 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x)
    (hm10_eq : (TSet L).card = 10)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {w : Fin 6 → Point} (hw_inj : Function.Injective w) (hw_av : ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ)
    (hR1_sub : ((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w)
    (hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
      5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {pw x y z : Point}
    (hwB : pw ∈ BSet L N) (hxB : x ∈ BSet L N) (hyB : y ∈ BSet L N) (hzB : z ∈ BSet L N)
    (hwx : pw ≠ x) (hwy : pw ≠ y) (hwz : pw ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxR2 : x ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hyR2 : y ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hzR2 : z ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hwR2 : pw ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hEwx : ({pw, x} : Block) ∈ ERem L N) (hExy : ({x, y} : Block) ∈ ERem L N) (hEyz : ({y, z} : Block) ∈ ERem L N)
    (hnot_xz : ({x, z} : Block) ∉ ERem L N) (hnot_yw : ({y, pw} : Block) ∉ ERem L N)
    (hr1_0 : ((V11 v₀).filter fun v => deg (TSet L) v = 1).card = 0)
    (hr2_7 : ((V11 v₀).filter fun v => deg (TSet L) v = 2).card = 7)
    (hu2u_2 : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).card = 2)
    (hK4_u2u2 : (({pw, x, y, z} : Block) ∩ (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w)).card = 2) :
    False := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  let U2c := R₂ ∩ univ.image w
  let K4 : Block := {pw, x, y, z}
  change (K4 ∩ U2u).card = 2 at hK4_u2u2
  change U2u.card = 2 at hu2u_2
  change R₂.card = 7 at hr2_7
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  have hR1_empty : R₁ = ∅ := card_eq_zero.mp hr1_0
  have hH5_sub_R2 : H5Set L v₀ w N ⊆ R₂ := fun v hv => by
    rcases mem_union.mp (hH5_sub hv) with h1 | h2
    · change v ∈ R₁ at h1; rw [hR1_empty] at h1; exact absurd h1 (notMem_empty _)
    · exact h2
  have hU2u_sub_K4 : U2u ⊆ K4 := by
    have heq : K4 ∩ U2u = U2u := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← heq]; exact inter_subset_left
  have htp_le4 : (TPSet L v₀).card ≤ 4 := by
    have hU4 : (V11 v₀ \ (R₁ ∪ R₂)).card = 4 := by
      have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [hR1_empty, empty_union, card_sdiff_of_subset (filter_subset _ _), hW11, hr2_7]
    have htp := TPSet_card_bound hlin hmax hv₀ hsupp11
    change 2 * (TPSet L v₀).card + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤
      6 * (TSet L).card + (V11 v₀ \ (R₁ ∪ R₂)).card * ((V11 v₀ \ (R₁ ∪ R₂)).card - 1) at htp
    rw [hm10_eq, hr1_0, hr2_7, hU4] at htp; omega
  -- FreeN x = FreeN z, FreeN y = FreeN pw, FreeN x ⊔ FreeN y = univ!
  have hF3 : ∀ v ∈ K4, (FreeN v₀ c w N v).card = 3 := fun v hv => by
    have hvB : v ∈ BSet L N := by simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact hwB; exact hxB; exact hyB; exact hzB
    have hvR2 : v ∈ R₂ := by simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact hwR2; exact hxR2; exact hyR2; exact hzR2
    by_cases hw : v ∈ univ.image w; exact ((hB_p v hvB).2.1 hvR2 hw).2.1; exact ((hB_p v hvB).2.2 hvR2 hw).2
  have hFx3 := hF3 x (by simp [K4]); have hFy3 := hF3 y (by simp [K4])
  have hFz3 := hF3 z (by simp [K4]); have hFw3 := hF3 pw (by simp [K4])
  have hdxy : Disjoint (FreeN v₀ c w N x) (FreeN v₀ c w N y) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hxB hExy h1 h2
  have hFxy : FreeN v₀ c w N x ∪ FreeN v₀ c w N y = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hdxy, hFx3, hFy3, card_univ, Fintype.card_fin])
  have hFz_eq : FreeN v₀ c w N z = FreeN v₀ c w N x := eq_of_subset_of_card_le (fun γ hγ =>
    (mem_union.mp (hFxy.symm ▸ mem_univ γ)).resolve_right fun hyF => no_add_of_min hN hstar hdeg6 hmin hyB hEyz hyF hγ) (by omega)
  have hFw_eq : FreeN v₀ c w N pw = FreeN v₀ c w N y := eq_of_subset_of_card_le (fun γ hγ =>
    (mem_union.mp (hFxy.symm ▸ mem_univ γ)).resolve_left fun hxF => no_add_of_min hN hstar hdeg6 hmin hxB (by rw [pair_comm]; exact hEwx) hxF hγ) (by omega)
  have htotS : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card + ∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 30 := by
    rw [← sum_union hdxy, hFxy, sum_SCol6_card hmax hc, hm10_eq]
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hSx_le18 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card ≤ 18 := by
    calc _ ≤ ∑ _γ ∈ FreeN v₀ c w N x, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
      _ = 18 := by rw [sum_const, hFx3]; decide
  have hSy_le18 : ∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card ≤ 18 := by
    calc _ ≤ ∑ _γ ∈ FreeN v₀ c w N y, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
      _ = 18 := by rw [sum_const, hFy3]; decide
  have hSx_div : 3 ∣ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card := dvd_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
  have htotR : ∑ γ ∈ FreeN v₀ c w N x, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card +
      ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v := by
    rw [← sum_union hdxy, hFxy, sum_H5_MVerts_eq]
  have hRHS_le5 : ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤ 5 := by
    have h1 := caseA_RHS_bound hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
      (K4 := K4) (fun v hv => by simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact hwB; exact hxB; exact hyB; exact hzB)
    rw [sum_H5_MVerts_eq] at h1
    change ∑ v ∈ H5Set L v₀ w N, CExtra v₀ w N v ≤
      2 * (K4 ∩ R₁).card + 3 * (R₁ \ K4).card + (K4 ∩ U2u).card + 2 * (U2u \ K4).card + (U2c \ K4).card at h1
    have hK4c : K4.card = 4 := by
      rw [card_insert_of_notMem (by simp [hwx, hwy, hwz]), card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    have hK4R2 : K4 ⊆ R₂ := fun v hv => by simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact hwR2; exact hxR2; exact hyR2; exact hzR2
    have hU2cm : (U2c \ K4).card ≤ 3 := by
      have hsub : U2c \ K4 ⊆ R₂ \ K4 := sdiff_subset_sdiff inter_subset_left Subset.rfl
      exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hK4R2, hr2_7, hK4c])
    have hKR1 : (K4 ∩ R₁).card = 0 := by rw [hR1_empty, inter_empty, card_empty]
    have hR1m : (R₁ \ K4).card = 0 := by rw [hR1_empty, empty_sdiff, card_empty]
    have hU2um : (U2u \ K4).card = 0 := card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr hU2u_sub_K4)
    omega
  -- Helper: if |Bcomm(x, z)| ≤ 2 ∧ |Bcomm(y, pw)| ≤ 3 (or vice versa), LHS ≥ 6 > 5 ≥ RHS!
  have hkill_23 : ((BadERem L v₀ N x ∩ BadERem L v₀ N z).card ≤ 2 ∧ (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 3) ∨
      ((BadERem L v₀ N x ∩ BadERem L v₀ N z).card ≤ 3 ∧ (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 2) → False := by
    rintro (⟨h2, h3⟩ | ⟨h3, h2⟩)
    · have hpx := pair_gain_le2 hlin hmax hv₀ hc hpair hw_av hFx3 hxz (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFz_eq.symm ▸ hγ)).2.1) h2
      have hpy := pair_gain_le3 hmax hv₀ hc hpair hw_av hFy3 hwy.symm (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFw_eq.symm ▸ hγ)).2.1) h3
      have hgx : ∑ γ ∈ FreeN v₀ c w N x, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).erase z \ (BadERem L v₀ N x ∩ BadERem L v₀ N z)).card ≤
          ∑ γ ∈ FreeN v₀ c w N x, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hxB hzB hγ (hFz_eq.symm ▸ hγ)
      have hgy : ∑ γ ∈ FreeN v₀ c w N y, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase y).erase pw \ (BadERem L v₀ N y ∩ BadERem L v₀ N pw)).card ≤
          ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hyB hwB hγ (hFw_eq.symm ▸ hγ)
      obtain ⟨k, hk⟩ := hSx_div
      have hcases : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
      rcases hcases with h18 | h15 | h12
      · have h1 := hpx.1 h18; have h2' := hpy.2.1 (by omega); dsimp only at h1 h2'; omega
      · have h1 := hpx.2.1 h15; have h2' := hpy.1 (by omega); dsimp only at h1 h2'; omega
      · have h1 := hpx.2.2.1 h12; dsimp only at h1; omega
    · have hpx := pair_gain_le3 hmax hv₀ hc hpair hw_av hFx3 hxz (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFz_eq.symm ▸ hγ)).2.1) h3
      have hpy := pair_gain_le2 hlin hmax hv₀ hc hpair hw_av hFy3 hwy.symm (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFw_eq.symm ▸ hγ)).2.1) h2
      have hgx : ∑ γ ∈ FreeN v₀ c w N x, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase x).erase z \ (BadERem L v₀ N x ∩ BadERem L v₀ N z)).card ≤
          ∑ γ ∈ FreeN v₀ c w N x, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hxB hzB hγ (hFz_eq.symm ▸ hγ)
      have hgy : ∑ γ ∈ FreeN v₀ c w N y, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase y).erase pw \ (BadERem L v₀ N y ∩ BadERem L v₀ N pw)).card ≤
          ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin hyB hwB hγ (hFw_eq.symm ▸ hγ)
      obtain ⟨k, hk⟩ := hSx_div
      have hcases : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
      rcases hcases with h18 | h15 | h12
      · have h2' := hpy.2.2.1 (by omega); dsimp only at h2'; omega
      · have h1 := hpx.1 h15; have h2' := hpy.2.1 (by omega); dsimp only at h1 h2'; omega
      · have h1 := hpx.2.1 h12; have h2' := hpy.1 (by omega); dsimp only at h1 h2'; omega
  -- Helper for Opposite case: u1, u2 ∈ U2u (same FreeN), v1, v2 ∈ U2c (same FreeN), {u1, v1}, {u2, v1} ∈ ERem!
  have hopp : ∀ (u1 u2 v1 v2 : Point),
      u1 ∈ BSet L N → u2 ∈ BSet L N → v1 ∈ BSet L N → v2 ∈ BSet L N →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      u1 ∈ R₂ → u2 ∈ R₂ → v1 ∈ R₂ → v2 ∈ R₂ →
      u1 ∉ univ.image w → u2 ∉ univ.image w → v1 ∈ univ.image w → v2 ∈ univ.image w →
      ({u1, v1} : Block) ∈ ERem L N → ({u2, v1} : Block) ∈ ERem L N →
      ({u1, u2} : Block) ∉ ERem L N → ({v1, v2} : Block) ∉ ERem L N →
      FreeN v₀ c w N u1 = FreeN v₀ c w N u2 → FreeN v₀ c w N v1 = FreeN v₀ c w N v2 →
      FreeN v₀ c w N u1 ∪ FreeN v₀ c w N v1 = univ →
      (BadERem L v₀ N u1 ∩ BadERem L v₀ N u2).card ≥ 4 → False := by
    intro u1 u2 v1 v2 hu1B hu2B hv1B hv2B hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12 hu1R hu2R hv1R hv2R hu1nw hu2nw hv1w hv2w hEu1v1 hEu2v1 hnot_u12 hnot_v12 hFu hFv hFuv hBge4
    have hu1C1 := ((hB_p u1 hu1B).2.2 hu1R hu1nw).1; have hu2C1 := ((hB_p u2 hu2B).2.2 hu2R hu2nw).1
    have hv1C0 := ((hB_p v1 hv1B).2.1 hv1R hv1w).1; have hv2C0 := ((hB_p v2 hv2B).2.1 hv2R hv2w).1
    have hU2u_eq : U2u = {u1, u2} := (eq_of_subset_of_card_le
      (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl; exact mem_sdiff.mpr ⟨hu1R, hu1nw⟩; exact mem_sdiff.mpr ⟨hu2R, hu2nw⟩)
      (by rw [card_pair hu12, hu2u_2])).symm
    obtain ⟨γ1, hγ1⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N u1)
    obtain ⟨e1, he1u1, he1_ex⟩ := MVerts_partner hN (mem_filter.mp hγ1).2
    obtain ⟨γ2, hγ2⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N u2)
    obtain ⟨e2, he2u2, he2_ex⟩ := MVerts_partner hN (mem_filter.mp hγ2).2
    -- Show {u1, u2} ∈ TPSet (else {u1, u2} is extra edge of both ⇒ e1 = u2, e2 = u1 ⇒ BadERem u1 ∩ BadERem u2 ⊆ NT u1 ∩ NT u2, card ≤ 3 by nt_inter_le3_of_same_free)!
    obtain ⟨tu12, htu12T, hsub_u12⟩ : ∃ t ∈ TSet L, ({u1, u2} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hu1R).1 (mem_filter.mp hu2R).1 hu12 hnot_u12 with h | ⟨γ, hγ⟩
      · exact h
      · exfalso
        -- Then {u1, u2} is the unique extra edge of u1 AND u2, so e1 = u2, e2 = u1!
        have he1eq : e1 = u2 := by
          obtain ⟨g0, hg0⟩ := card_eq_one.mp hu1C1
          have h1 : γ1 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, e1}, he1_ex, mem_insert_self _ _⟩⟩)
          have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, u2}, hγ, mem_insert_self _ _⟩⟩)
          exact MVerts_partner_unique hN he1_ex ((h2.trans h1.symm) ▸ hγ) he1u1
        have hsub : BadERem L v₀ N u1 ∩ BadERem L v₀ N u2 ⊆ NT L u1 ∩ NT L u2 := fun a ha => by
          have h1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hu1R).1 hu1C1 he1_ex he1u1 (mem_inter.mp ha).1
          have h2 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hu2R).1 hu2C1 he2_ex he2u2 (mem_inter.mp ha).2
          have hau2 : a ≠ u2 := (mem_erase.mp (mem_filter.mp (mem_inter.mp ha).2).1).1
          have hau1 : a ≠ u1 := (mem_erase.mp (mem_filter.mp (mem_inter.mp ha).1).1).1
          have he2eq : e2 = u1 := by
            obtain ⟨g0, hg0⟩ := card_eq_one.mp hu2C1
            have h1' : γ2 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u2, e2}, he2_ex, mem_insert_self _ _⟩⟩)
            have h2' : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, u2}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
            have hγ' : ({u2, u1} : Block) ∈ ExtraN v₀ w N γ2 := by rw [pair_comm, h1', ← h2']; exact hγ
            exact MVerts_partner_unique hN he2_ex hγ' he2u2
          exact mem_inter.mpr ⟨(mem_insert.mp h1).resolve_left (he1eq ▸ hau2), (mem_insert.mp h2).resolve_left (he2eq ▸ hau1)⟩
        have hnot_tri : ∀ t ∈ TSet L, ¬ ({u1, u2} : Block) ⊆ t := fun t ht hsub' => by
          have hP := (Compatible.pairs hN) γ (mem_erase.mp hγ).2
          have hle := hlin {u1, u2} (mem_filter.mp hP).1 t (mem_filter.mp ht).1 (fun heq => by
            have h2c := card_pair hu12; have h3c := triple_card_eq3 hmax ht; rw [heq] at h2c; omega)
          rw [inter_eq_left.mpr hsub', card_pair hu12] at hle; omega
        have hC2_3 : (FreeN v₀ c w N v1).card = 3 := ((hB_p v1 hv1B).2.1 hv1R hv1w).2.1
        have hle3 := nt_inter_le3_of_same_free hlin hmax hc hu12 (mem_filter.mp hu1R).2 (mem_filter.mp hu2R).2 hnot_tri hC2_3
          (fun A hu1A => (mem_union.mp (hFuv.symm ▸ mem_univ (c A))).resolve_left fun hF =>
            (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hF).2.1).2).2 (mem_SCol6.mpr ⟨A, rfl, hu1A⟩))
          (fun A hu2A => (mem_union.mp (hFuv.symm ▸ mem_univ (c A))).resolve_left fun hF =>
            (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (hFu ▸ hF)).2.1).2).2 (mem_SCol6.mpr ⟨A, rfl, hu2A⟩))
        have := (card_le_card hsub).trans hle3; omega
    -- Also {v1, v2} ∈ TPSet!
    obtain ⟨tv12, htv12T, hsub_v12⟩ : ∃ t ∈ TSet L, ({v1, v2} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv1R).1 (mem_filter.mp hv2R).1 hv12 hnot_v12 with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N v1 := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v1, v2}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    -- Since |BadERem u1 ∩ BadERem u2| ≥ 4 and |NT u1 ∩ NT u2| ≤ 2, we MUST have e1 ≠ e2, e1 ∈ NT u2, e2 ∈ NT u1!
    have hNT2 := NT_inter_le2_of_common_triple hlin hmax hu12 (mem_filter.mp hu1R).2 (mem_filter.mp hu2R).2 htu12T (hsub_u12 (by simp)) (hsub_u12 (by simp))
    have hsub_u12B : BadERem L v₀ N u1 ∩ BadERem L v₀ N u2 ⊆
        (NT L u1 ∩ NT L u2) ∪ (if e1 ∈ NT L u2 then {e1} else ∅) ∪ (if e2 ∈ NT L u1 then {e2} else ∅) ∪ (if e1 = e2 then {e1} else ∅) := by
      intro a ha
      have h1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hu1R).1 hu1C1 he1_ex he1u1 (mem_inter.mp ha).1
      have h2 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hu2R).1 hu2C1 he2_ex he2u2 (mem_inter.mp ha).2
      rcases mem_insert.mp h1 with rfl | h1NT <;> rcases mem_insert.mp h2 with h2e | h2NT
      · simp [h2e]
      · simp [h2NT]
      · rw [h2e] at h1NT ⊢; simp [h1NT]
      · simp [h1NT, h2NT]
    have he1_ne_e2 : e1 ≠ e2 := fun heq => by
      have hle3 : (BadERem L v₀ N u1 ∩ BadERem L v₀ N u2).card ≤ 3 := by
        have hsub' : BadERem L v₀ N u1 ∩ BadERem L v₀ N u2 ⊆ insert e1 (NT L u1 ∩ NT L u2) := fun a ha => by
          have h1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hu1R).1 hu1C1 he1_ex he1u1 (mem_inter.mp ha).1
          have h2 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hu2R).1 hu2C1 he2_ex he2u2 (mem_inter.mp ha).2
          rcases mem_insert.mp h1 with rfl | h1NT; · exact mem_insert_self _ _
          · rcases mem_insert.mp h2 with rfl | h2NT; exact heq ▸ mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mpr ⟨h1NT, h2NT⟩)
        exact (card_le_card hsub').trans ((card_insert_le _ _).trans (by omega))
      omega
    have he1_NT2 : e1 ∈ NT L u2 := by
      by_contra hn; rw [if_neg hn, if_neg he1_ne_e2] at hsub_u12B
      have h1 := (card_le_card hsub_u12B).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have h2 : (if e2 ∈ NT L u1 then ({e2} : Block) else ∅).card ≤ 1 := by split_ifs <;> simp
      simp at h1; omega
    have he2_NT1 : e2 ∈ NT L u1 := by
      by_contra hn; rw [if_neg hn, if_neg he1_ne_e2] at hsub_u12B
      have h1 := (card_le_card hsub_u12B).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have h2 : (if e1 ∈ NT L u2 then ({e1} : Block) else ∅).card ≤ 1 := by split_ifs <;> simp
      simp at h1; omega
    -- By no_swap at v1 (since γ1, γ2 ∈ FreeN v1), e1, e2 ∈ H5Set ⊆ R₂!
    have hγ1_Fv1 : γ1 ∈ FreeN v₀ c w N v1 := (mem_union.mp (hFuv.symm ▸ mem_univ γ1)).resolve_left fun h => (mem_filter.mp h).2.2 (mem_filter.mp hγ1).2
    have hγ2_Fv1 : γ2 ∈ FreeN v₀ c w N v1 := (mem_union.mp (hFuv.symm ▸ mem_univ γ2)).resolve_left fun h => (mem_filter.mp (hFu ▸ h)).2.2 (mem_filter.mp hγ2).2
    have he1_H5 : e1 ∈ H5Set L v₀ w N := no_swap_of_min hN hstar hdeg6 hmin hv1B hγ1_Fv1 he1_ex he1u1 (by rw [pair_comm]; exact hEu1v1)
    have he2_H5 : e2 ∈ H5Set L v₀ w N := no_swap_of_min hN hstar hdeg6 hmin hv1B hγ2_Fv1 he2_ex he2u2 (by rw [pair_comm]; exact hEu2v1)
    have he1R2 : e1 ∈ R₂ := hH5_sub_R2 he1_H5; have he2R2 : e2 ∈ R₂ := hH5_sub_R2 he2_H5
    have he1_nu2 : e1 ≠ u2 := (mem_filter.mp he1_NT2).2.choose_spec.2.2.2
    have he2_nu1 : e2 ≠ u1 := (mem_filter.mp he2_NT1).2.choose_spec.2.2.2
    have he1_nv1 : e1 ≠ v1 := fun h => ((hB_p v1 hv1B).2.1 hv1R hv1w).2.2 (h ▸ he1_H5)
    have he1_nv2 : e1 ≠ v2 := fun h => ((hB_p v2 hv2B).2.1 hv2R hv2w).2.2 (h ▸ he1_H5)
    have he2_nv1 : e2 ≠ v1 := fun h => ((hB_p v1 hv1B).2.1 hv1R hv1w).2.2 (h ▸ he2_H5)
    have he2_nv2 : e2 ≠ v2 := fun h => ((hB_p v2 hv2B).2.1 hv2R hv2w).2.2 (h ▸ he2_H5)
    have he1w : e1 ∈ univ.image w := by by_contra hnw; have hm : e1 ∈ ({u1, u2} : Block) := hU2u_eq ▸ mem_sdiff.mpr ⟨he1R2, hnw⟩; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact he1u1 h; exact he1_nu2 h
    have he2w : e2 ∈ univ.image w := by by_contra hnw; have hm : e2 ∈ ({u1, u2} : Block) := hU2u_eq ▸ mem_sdiff.mpr ⟨he2R2, hnw⟩; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact he2_nu1 h; exact he2u2 h
    have he1C1 : CExtra v₀ w N e1 = 1 := le_antisymm ((hH5_p e1 he1_H5).2.1 he1R2 he1w) (mem_filter.mp he1_H5).2.2
    have he2C1 : CExtra v₀ w N e2 = 1 := le_antisymm ((hH5_p e2 he2_H5).2.1 he2R2 he2w) (mem_filter.mp he2_H5).2.2
    -- 4 distinct pairs in TPSet: {u1, u2}, {v1, v2}, {u2, e1}, {u1, e2}!
    have hp1 : ({u1, u2} : Block) ∈ TPSet L v₀ := (mem_TPSet hu12 (mem_union_right _ hu1R) (mem_union_right _ hu2R)).mpr ⟨tu12, htu12T, hsub_u12⟩
    have hp2 : ({v1, v2} : Block) ∈ TPSet L v₀ := (mem_TPSet hv12 (mem_union_right _ hv1R) (mem_union_right _ hv2R)).mpr ⟨tv12, htv12T, hsub_v12⟩
    have hp3 : ({u2, e1} : Block) ∈ TPSet L v₀ := by
      obtain ⟨t, htT, hu2t, he1t, _⟩ := (mem_filter.mp he1_NT2).2
      exact (mem_TPSet he1_nu2.symm (mem_union_right _ hu2R) (mem_union_right _ he1R2)).mpr ⟨t, htT, fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl; exact hu2t; exact he1t⟩
    have hp4 : ({u1, e2} : Block) ∈ TPSet L v₀ := by
      obtain ⟨t, htT, hu1t, he2t, _⟩ := (mem_filter.mp he2_NT1).2
      exact (mem_TPSet he2_nu1.symm (mem_union_right _ hu1R) (mem_union_right _ he2R2)).mpr ⟨t, htT, fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl; exact hu1t; exact he2t⟩
    have h4ne : ({u1, u2} : Block) ≠ {v1, v2} ∧ ({u1, u2} : Block) ≠ {u2, e1} ∧ ({u1, u2} : Block) ≠ {u1, e2} ∧
        ({v1, v2} : Block) ≠ {u2, e1} ∧ ({v1, v2} : Block) ≠ {u1, e2} ∧ ({u2, e1} : Block) ≠ {u1, e2} := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hm : u1 ∈ ({v1, v2} : Block) := h ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hu1v1 h; exact hu1v2 h
      · have hm : e1 ∈ ({u1, u2} : Block) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact he1u1 h; exact he1_nu2 h
      · have hm : e2 ∈ ({u1, u2} : Block) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact he2_nu1 h; exact he2u2 h
      · have hm : u2 ∈ ({v1, v2} : Block) := h.symm ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hu2v1 h; exact hu2v2 h
      · have hm : u1 ∈ ({v1, v2} : Block) := h.symm ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hu1v1 h; exact hu1v2 h
      · have hm : e1 ∈ ({u1, e2} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact he1u1 h; exact he1_ne_e2 h
    have hTP_eq : TPSet L v₀ = {{u1, u2}, {v1, v2}, {u2, e1}, {u1, e2}} := (eq_of_subset_of_card_le
      (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl; exact hp1; exact hp2; exact hp3; exact hp4)
      (by
        have hc4 : ({{u1, u2}, {v1, v2}, {u2, e1}, {u1, e2}} : Space).card = 4 := by
          rw [card_insert_of_notMem (by simp [h4ne.1, h4ne.2.1, h4ne.2.2.1]),
              card_insert_of_notMem (by simp [h4ne.2.2.2.1, h4ne.2.2.2.2.1]), card_pair h4ne.2.2.2.2.2]
        omega)).symm
    -- Pick the 7th vertex v3 ∈ R₂ \ {u1, u2, v1, v2, e1, e2}!
    let S6 : Block := {u1, u2, v1, v2, e1, e2}
    have hS6_le6 : S6.card ≤ 6 := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)) 1)) 1)) 1)
    have hpos : 0 < (R₂ \ S6).card := by
      have := card_sdiff_add_card_inter R₂ S6; have : (R₂ ∩ S6).card ≤ 6 := (card_le_card inter_subset_right).trans hS6_le6; omega
    obtain ⟨v3, hv3m⟩ := card_pos.mp hpos
    have hv3R2 := (mem_sdiff.mp hv3m).1; have hv3n6 := (mem_sdiff.mp hv3m).2
    have hv3_ne : v3 ≠ u1 ∧ v3 ≠ u2 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧ v3 ≠ e1 ∧ v3 ≠ e2 := by
      simp only [S6, mem_insert, mem_singleton, not_or] at hv3n6; exact hv3n6
    have hv3w : v3 ∈ univ.image w := by
      by_contra hnw; have hm : v3 ∈ ({u1, u2} : Block) := hU2u_eq ▸ mem_sdiff.mpr ⟨hv3R2, hnw⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hv3_ne.1 h; exact hv3_ne.2.1 h
    -- Show {u1, v3} ∈ ERem and {v1, v3} ∈ ERem!
    have hEu1v3 : ({u1, v3} : Block) ∈ ERem L N := by
      by_contra hnot
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hu1R).1 (mem_filter.mp hv3R2).1 hv3_ne.1.symm hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
      · have hp : ({u1, v3} : Block) ∈ TPSet L v₀ := (mem_TPSet hv3_ne.1.symm (mem_union_right _ hu1R) (mem_union_right _ hv3R2)).mpr ⟨t, htT, hsub⟩
        rw [hTP_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hp
        rcases hp with h|h|h|h <;> (have hm : v3 ∈ _ := h ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with hm|hm <;> first | exact hv3_ne.1 hm | exact hv3_ne.2.1 hm | exact hv3_ne.2.2.1 hm | exact hv3_ne.2.2.2.1 hm | exact hv3_ne.2.2.2.2.1 hm | exact hv3_ne.2.2.2.2.2 hm)
      · obtain ⟨g0, hg0⟩ := card_eq_one.mp hu1C1
        have h1 : γ1 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, e1}, he1_ex, mem_insert_self _ _⟩⟩)
        have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, v3}, hγ, mem_insert_self _ _⟩⟩)
        exact hv3_ne.2.2.2.2.1 (MVerts_partner_unique hN he1_ex ((h2.trans h1.symm) ▸ hγ) he1u1).symm
    have hEv1v3 : ({v1, v3} : Block) ∈ ERem L N := by
      by_contra hnot
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hv1R).1 (mem_filter.mp hv3R2).1 hv3_ne.2.2.1.symm hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
      · have hp : ({v1, v3} : Block) ∈ TPSet L v₀ := (mem_TPSet hv3_ne.2.2.1.symm (mem_union_right _ hv1R) (mem_union_right _ hv3R2)).mpr ⟨t, htT, hsub⟩
        rw [hTP_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hp
        rcases hp with h|h|h|h <;> (have hm : v3 ∈ _ := h ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with hm|hm <;> first | exact hv3_ne.1 hm | exact hv3_ne.2.1 hm | exact hv3_ne.2.2.1 hm | exact hv3_ne.2.2.2.1 hm | exact hv3_ne.2.2.2.2.1 hm | exact hv3_ne.2.2.2.2.2 hm)
      · have : 0 < CExtra v₀ w N v1 := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{v1, v3}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    -- Apply kill_v3_of_m10_r0_r7!
    have hR2_eq7 : R₂ = insert v3 S6 := (eq_of_subset_of_card_le
      (fun a ha => by simp only [S6, mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact hv3R2; exact hu1R; exact hu2R; exact hv1R; exact hv2R; exact he1R2; exact he2R2)
      (by
        have h6 : S6.card = 6 := by
          rw [card_insert_of_notMem (by simp [hu12, hu1v1, hu1v2, he1u1.symm, he2_nu1.symm]),
              card_insert_of_notMem (by simp [hu2v1, hu2v2, he1_nu2.symm, he2u2.symm]),
              card_insert_of_notMem (by simp [hv12, he1_nv1.symm, he2_nv1.symm]),
              card_insert_of_notMem (by simp [he1_nv2.symm, he2_nv2.symm]), card_pair he1_ne_e2]
        rw [card_insert_of_notMem hv3n6, h6, hr2_7])).symm
    exact kill_v3_of_m10_r0_r7 hsize hlin hcov hmax hv₀ hsupp11 (by omega) (by omega) hc hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
      hu1B hv1B hu1v1 hv3_ne.1.symm hv3_ne.2.2.1.symm hEu1v1 hEu1v3 hEv1v3 hFuv hv3R2 hv3w fun γ b hbv he hbH5 => by
        have hbR2 : b ∈ R₂ := hH5_sub_R2 hbH5
        rw [hR2_eq7, mem_insert, mem_insert, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hbR2
        have he_comm : ({b, v3} : Block) ∈ ExtraN v₀ w N γ := by rw [pair_comm]; exact he
        rcases hbR2 with hb|hb|hb|hb|hb|hb|hb <;> rw [hb] at he_comm hbH5 hbv
        · exact hbv rfl
        · obtain ⟨g0, hg0⟩ := card_eq_one.mp hu1C1
          have h1 : γ1 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, e1}, he1_ex, mem_insert_self _ _⟩⟩)
          have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, v3}, he_comm, mem_insert_self _ _⟩⟩)
          exact hv3_ne.2.2.2.2.1 (MVerts_partner_unique hN he1_ex ((h2.trans h1.symm) ▸ he_comm) he1u1).symm
        · obtain ⟨g0, hg0⟩ := card_eq_one.mp hu2C1
          have h1 : γ2 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u2, e2}, he2_ex, mem_insert_self _ _⟩⟩)
          have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u2, v3}, he_comm, mem_insert_self _ _⟩⟩)
          exact hv3_ne.2.2.2.2.2 (MVerts_partner_unique hN he2_ex ((h2.trans h1.symm) ▸ he_comm) he2u2).symm
        · exact ((hB_p v1 hv1B).2.1 hv1R hv1w).2.2 hbH5
        · exact ((hB_p v2 hv2B).2.1 hv2R hv2w).2.2 hbH5
        · obtain ⟨g0, hg0⟩ := card_eq_one.mp he1C1
          have h1 : γ1 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u1, e1}, he1_ex, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
          have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{e1, v3}, he_comm, mem_insert_self _ _⟩⟩)
          exact hv3_ne.1 (MVerts_partner_unique hN (by rw [pair_comm]; exact he1_ex) ((h2.trans h1.symm) ▸ he_comm) he1u1.symm).symm
        · obtain ⟨g0, hg0⟩ := card_eq_one.mp he2C1
          have h1 : γ2 = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u2, e2}, he2_ex, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
          have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{e2, v3}, he_comm, mem_insert_self _ _⟩⟩)
          exact hv3_ne.2.1 (MVerts_partner_unique hN (by rw [pair_comm]; exact he2_ex) ((h2.trans h1.symm) ▸ he_comm) he2u2.symm).symm
  -- Helper for Split case: a ∈ {x, z} ∩ U2u, a' ∈ {x, z} ∩ U2c, b ∈ {y, pw} ∩ U2u, b' ∈ {y, pw} ∩ U2c!
  have hsplit : ∀ (a a' b b' : Point),
      (a = x ∧ a' = z ∨ a = z ∧ a' = x) → (b = y ∧ b' = pw ∨ b = pw ∧ b' = y) →
      a ∉ univ.image w → a' ∈ univ.image w → b ∉ univ.image w → b' ∈ univ.image w → False := by
    intro a a' b b' ha_eq hb_eq hanw ha'w hbnw hb'w
    have haB : a ∈ BSet L N := by rcases ha_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hxB; exact hzB
    have ha'B : a' ∈ BSet L N := by rcases ha_eq with ⟨_, rfl⟩|⟨_, rfl⟩; exact hzB; exact hxB
    have hbB : b ∈ BSet L N := by rcases hb_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hyB; exact hwB
    have hb'B : b' ∈ BSet L N := by rcases hb_eq with ⟨_, rfl⟩|⟨_, rfl⟩; exact hwB; exact hyB
    have haR : a ∈ R₂ := by rcases ha_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hxR2; exact hzR2
    have ha'R : a' ∈ R₂ := by rcases ha_eq with ⟨_, rfl⟩|⟨_, rfl⟩; exact hzR2; exact hxR2
    have hbR : b ∈ R₂ := by rcases hb_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hyR2; exact hwR2
    have hb'R : b' ∈ R₂ := by rcases hb_eq with ⟨_, rfl⟩|⟨_, rfl⟩; exact hwR2; exact hyR2
    have haa' : a ≠ a' := by rcases ha_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; exact hxz; exact hxz.symm
    have hbb' : b ≠ b' := by rcases hb_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; exact hwy.symm; exact hwy
    have hab : a ≠ b := by rcases ha_eq with ⟨rfl, _⟩|⟨rfl, _⟩ <;> rcases hb_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hxy; exact hwx.symm; exact hyz.symm; exact hwz.symm
    have hab' : a ≠ b' := by rcases ha_eq with ⟨rfl, _⟩|⟨rfl, _⟩ <;> rcases hb_eq with ⟨_, rfl⟩|⟨_, rfl⟩; exact hwx.symm; exact hxy; exact hwz.symm; exact hyz.symm
    have ha'b : a' ≠ b := by rcases ha_eq with ⟨_, rfl⟩|⟨_, rfl⟩ <;> rcases hb_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hyz.symm; exact hwz.symm; exact hxy; exact hwx.symm
    have ha'b' : a' ≠ b' := by rcases ha_eq with ⟨_, rfl⟩|⟨_, rfl⟩ <;> rcases hb_eq with ⟨_, rfl⟩|⟨_, rfl⟩; exact hwz.symm; exact hyz.symm; exact hwx.symm; exact hxy
    have haC1 := ((hB_p a haB).2.2 haR hanw).1; have ha'C0 := ((hB_p a' ha'B).2.1 ha'R ha'w).1
    have hbC1 := ((hB_p b hbB).2.2 hbR hbnw).1; have hb'C0 := ((hB_p b' hb'B).2.1 hb'R hb'w).1
    have hU2u_eq : U2u = {a, b} := (eq_of_subset_of_card_le
      (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact mem_sdiff.mpr ⟨haR, hanw⟩; exact mem_sdiff.mpr ⟨hbR, hbnw⟩)
      (by rw [card_pair hab, hu2u_2])).symm
    have hnot_aa' : ({a, a'} : Block) ∉ ERem L N := by rcases ha_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; exact hnot_xz; rw [pair_comm]; exact hnot_xz
    have hnot_bb' : ({b, b'} : Block) ∉ ERem L N := by rcases hb_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; exact hnot_yw; rw [pair_comm]; exact hnot_yw
    obtain ⟨taa', htaa'T, hsub_aa'⟩ : ∃ t ∈ TSet L, ({a, a'} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp haR).1 (mem_filter.mp ha'R).1 haa' hnot_aa' with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N a' := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, a'}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩; omega
    obtain ⟨tbb', htbb'T, hsub_bb'⟩ : ∃ t ∈ TSet L, ({b, b'} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hbR).1 (mem_filter.mp hb'R).1 hbb' hnot_bb' with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N b' := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, b'}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩; omega
    obtain ⟨γa, hγa⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N a)
    obtain ⟨ea, hea_a, hea_ex⟩ := MVerts_partner hN (mem_filter.mp hγa).2
    obtain ⟨γb, hγb⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N b)
    obtain ⟨eb, heb_b, heb_ex⟩ := MVerts_partner hN (mem_filter.mp hγb).2
    -- Note: |BadERem a ∩ BadERem a'| ≤ 2 + (if ea ∈ NT a' then 1 else 0), and same for (b, b')!
    have hB_aa' : (BadERem L v₀ N a ∩ BadERem L v₀ N a').card ≤ if ea ∈ NT L a' then 3 else 2 := by
      have hNT := NT_inter_le2_of_common_triple hlin hmax haa' (mem_filter.mp haR).2 (mem_filter.mp ha'R).2 htaa'T (hsub_aa' (by simp)) (hsub_aa' (by simp))
      have h1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp haR).1 haC1 hea_ex hea_a
      have h2 := BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp ha'R).1 ha'C0
      split_ifs with hm
      · have hsub : BadERem L v₀ N a ∩ BadERem L v₀ N a' ⊆ insert ea (NT L a ∩ NT L a') := fun v hv => by
          rcases mem_insert.mp (h1 (mem_inter.mp hv).1) with rfl | h1'; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mpr ⟨h1', h2 (mem_inter.mp hv).2⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
      · have hsub : BadERem L v₀ N a ∩ BadERem L v₀ N a' ⊆ NT L a ∩ NT L a' := fun v hv => by
          rcases mem_insert.mp (h1 (mem_inter.mp hv).1) with rfl | h1'; exact absurd (h2 (mem_inter.mp hv).2) hm; exact mem_inter.mpr ⟨h1', h2 (mem_inter.mp hv).2⟩
        exact (card_le_card hsub).trans hNT
    have hB_bb' : (BadERem L v₀ N b ∩ BadERem L v₀ N b').card ≤ if eb ∈ NT L b' then 3 else 2 := by
      have hNT := NT_inter_le2_of_common_triple hlin hmax hbb' (mem_filter.mp hbR).2 (mem_filter.mp hb'R).2 htbb'T (hsub_bb' (by simp)) (hsub_bb' (by simp))
      have h1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp hbR).1 hbC1 heb_ex heb_b
      have h2 := BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hb'R).1 hb'C0
      split_ifs with hm
      · have hsub : BadERem L v₀ N b ∩ BadERem L v₀ N b' ⊆ insert eb (NT L b ∩ NT L b') := fun v hv => by
          rcases mem_insert.mp (h1 (mem_inter.mp hv).1) with rfl | h1'; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mpr ⟨h1', h2 (mem_inter.mp hv).2⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
      · have hsub : BadERem L v₀ N b ∩ BadERem L v₀ N b' ⊆ NT L b ∩ NT L b' := fun v hv => by
          rcases mem_insert.mp (h1 (mem_inter.mp hv).1) with rfl | h1'; exact absurd (h2 (mem_inter.mp hv).2) hm; exact mem_inter.mpr ⟨h1', h2 (mem_inter.mp hv).2⟩
        exact (card_le_card hsub).trans hNT
    have hB_xz_eq : BadERem L v₀ N a ∩ BadERem L v₀ N a' = BadERem L v₀ N x ∩ BadERem L v₀ N z := by
      rcases ha_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; rfl; exact inter_comm _ _
    have hB_yw_eq : BadERem L v₀ N b ∩ BadERem L v₀ N b' = BadERem L v₀ N y ∩ BadERem L v₀ N pw := by
      rcases hb_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; rfl; exact inter_comm _ _
    rw [hB_xz_eq] at hB_aa'; rw [hB_yw_eq] at hB_bb'
    by_cases hea_in : ea ∈ NT L a'
    · by_cases heb_in : eb ∈ NT L b'
      · -- BOTH ea ∈ NT a' AND eb ∈ NT b'!
        -- By no_swap at y (for {y, a} ∈ ERem) and at x (for {x, b} ∈ ERem): ea, eb ∈ H5Set ⊆ R₂!
        have hEya : ({y, a} : Block) ∈ ERem L N := by rcases ha_eq with ⟨rfl, _⟩|⟨rfl, _⟩; rw [pair_comm]; exact hExy; exact hEyz
        have hExb : ({x, b} : Block) ∈ ERem L N := by rcases hb_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact hExy; rw [pair_comm]; exact hEwx
        have hγa_Fy : γa ∈ FreeN v₀ c w N y := (mem_union.mp (hFxy.symm ▸ mem_univ γa)).resolve_left fun h => by
          have hF : γa ∈ FreeN v₀ c w N a := by rcases ha_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact h; exact hFz_eq.symm ▸ h
          exact (mem_filter.mp hF).2.2 (mem_filter.mp hγa).2
        have hγb_Fx : γb ∈ FreeN v₀ c w N x := (mem_union.mp (hFxy.symm ▸ mem_univ γb)).resolve_right fun h => by
          have hF : γb ∈ FreeN v₀ c w N b := by rcases hb_eq with ⟨rfl, _⟩|⟨rfl, _⟩; exact h; exact hFw_eq.symm ▸ h
          exact (mem_filter.mp hF).2.2 (mem_filter.mp hγb).2
        have hea_H5 : ea ∈ H5Set L v₀ w N := no_swap_of_min hN hstar hdeg6 hmin hyB hγa_Fy hea_ex hea_a hEya
        have heb_H5 : eb ∈ H5Set L v₀ w N := no_swap_of_min hN hstar hdeg6 hmin hxB hγb_Fx heb_ex heb_b hExb
        have heaR2 : ea ∈ R₂ := hH5_sub_R2 hea_H5; have hebR2 : eb ∈ R₂ := hH5_sub_R2 heb_H5
        have hea_na' : ea ≠ a' := (mem_filter.mp hea_in).2.choose_spec.2.2.2
        have heb_nb' : eb ≠ b' := (mem_filter.mp heb_in).2.choose_spec.2.2.2
        have hea_nb' : ea ≠ b' := fun h => ((hB_p b' hb'B).2.1 hb'R hb'w).2.2 (h ▸ hea_H5)
        have heb_na' : eb ≠ a' := fun h => ((hB_p a' ha'B).2.1 ha'R ha'w).2.2 (h ▸ heb_H5)
        -- Also ea ≠ b (else b ∈ NT a' AND {a, b} ∈ Absorbed, contradicting one of {x, y}, {y, z}, {pw, x} ∈ ERem)!
        have hea_nb : ea ≠ b := fun h => by
          obtain ⟨t, htT, ha't, hbt, _⟩ := (mem_filter.mp (h ▸ hea_in)).2
          have hnotE_a'b : ({a', b} : Block) ∉ ERem L N := fun hE => by
            have hP := (mem_sdiff.mp hE).1
            have hle := hlin {a', b} (mem_filter.mp hP).1 t (mem_filter.mp htT).1 (fun heq => by
              have h2c := card_pair ha'b; have h3c := triple_card_eq3 hmax htT; rw [heq] at h2c; omega)
            have hsub : ({a', b} : Block) ⊆ t := fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact ha't; exact hbt
            rw [inter_eq_left.mpr hsub, card_pair ha'b] at hle; omega
          have hnotE_ab : ({a, b} : Block) ∉ ERem L N := fun hE =>
            (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨γa, mem_univ _, h ▸ (mem_erase.mp hea_ex).2⟩)
          rcases ha_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> rcases hb_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
          · exact hnotE_ab hExy
          · exact hnotE_ab (by rw [pair_comm]; exact hEwx)
          · exact hnotE_ab (by rw [pair_comm]; exact hEyz)
          · exact hnotE_a'b (by rw [pair_comm]; exact hEwx)
        have heb_na : eb ≠ a := fun h => by
          have hnotE_ba : ({b, a} : Block) ∉ ERem L N := fun hE =>
            (mem_sdiff.mp hE).2 (mem_biUnion.mpr ⟨γb, mem_univ _, h ▸ (mem_erase.mp heb_ex).2⟩)
          obtain ⟨t, htT, hb't, hat, _⟩ := (mem_filter.mp (h ▸ heb_in)).2
          have hnotE_b'a : ({b', a} : Block) ∉ ERem L N := fun hE => by
            have hP := (mem_sdiff.mp hE).1
            have hle := hlin {b', a} (mem_filter.mp hP).1 t (mem_filter.mp htT).1 (fun heq => by
              have h2c := card_pair hab'.symm; have h3c := triple_card_eq3 hmax htT; rw [heq] at h2c; omega)
            have hsub : ({b', a} : Block) ⊆ t := fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hb't; exact hat
            rw [inter_eq_left.mpr hsub, card_pair hab'.symm] at hle; omega
          rcases ha_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> rcases hb_eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
          · exact hnotE_ba (by rw [pair_comm]; exact hExy)
          · exact hnotE_ba hEwx
          · exact hnotE_ba hEyz
          · exact hnotE_b'a hEyz
        have heaw : ea ∈ univ.image w := by by_contra hnw; have hm : ea ∈ ({a, b} : Block) := hU2u_eq ▸ mem_sdiff.mpr ⟨heaR2, hnw⟩; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hea_a h; exact hea_nb h
        have hebw : eb ∈ univ.image w := by by_contra hnw; have hm : eb ∈ ({a, b} : Block) := hU2u_eq ▸ mem_sdiff.mpr ⟨hebR2, hnw⟩; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact heb_na h; exact heb_b h
        have heaC1 : CExtra v₀ w N ea = 1 := le_antisymm ((hH5_p ea hea_H5).2.1 heaR2 heaw) (mem_filter.mp hea_H5).2.2
        have hebC1 : CExtra v₀ w N eb = 1 := le_antisymm ((hH5_p eb heb_H5).2.1 hebR2 hebw) (mem_filter.mp heb_H5).2.2
        -- Also ea ≠ eb (since CExtra ea = 1 and {a, ea} ≠ {b, eb} because a ≠ b)!
        have hea_ne_eb : ea ≠ eb := fun heq => by
          obtain ⟨g0, hg0⟩ := card_eq_one.mp heaC1
          have h1 : γa = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, ea}, hea_ex, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
          have h2 : γb = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, eb}, heb_ex, heq ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩)
          have hbe' : ({ea, b} : Block) ∈ ExtraN v₀ w N γa := by rw [heq, pair_comm, h1, ← h2]; exact heb_ex
          have h12 : a = b := MVerts_partner_unique hN (by rw [pair_comm]; exact hea_ex) hbe' hea_a.symm
          exact hab h12
        -- 4 distinct pairs in TPSet: {a, a'}, {b, b'}, {a', ea}, {b', eb}!
        have hp1 : ({a, a'} : Block) ∈ TPSet L v₀ := (mem_TPSet haa' (mem_union_right _ haR) (mem_union_right _ ha'R)).mpr ⟨taa', htaa'T, hsub_aa'⟩
        have hp2 : ({b, b'} : Block) ∈ TPSet L v₀ := (mem_TPSet hbb' (mem_union_right _ hbR) (mem_union_right _ hb'R)).mpr ⟨tbb', htbb'T, hsub_bb'⟩
        have hp3 : ({a', ea} : Block) ∈ TPSet L v₀ := by
          obtain ⟨t, htT, ha't, heat, _⟩ := (mem_filter.mp hea_in).2
          exact (mem_TPSet hea_na'.symm (mem_union_right _ ha'R) (mem_union_right _ heaR2)).mpr ⟨t, htT, fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact ha't; exact heat⟩
        have hp4 : ({b', eb} : Block) ∈ TPSet L v₀ := by
          obtain ⟨t, htT, hb't, hebt, _⟩ := (mem_filter.mp heb_in).2
          exact (mem_TPSet heb_nb'.symm (mem_union_right _ hb'R) (mem_union_right _ hebR2)).mpr ⟨t, htT, fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hb't; exact hebt⟩
        have h4ne : ({a, a'} : Block) ≠ {b, b'} ∧ ({a, a'} : Block) ≠ {a', ea} ∧ ({a, a'} : Block) ≠ {b', eb} ∧
            ({b, b'} : Block) ≠ {a', ea} ∧ ({b, b'} : Block) ≠ {b', eb} ∧ ({a', ea} : Block) ≠ {b', eb} := by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hm : a ∈ ({b, b'} : Block) := h ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hab h; exact hab' h
          · have hm : ea ∈ ({a, a'} : Block) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hea_a h; exact hea_na' h
          · have hm : eb ∈ ({a, a'} : Block) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact heb_na h; exact heb_na' h
          · have hm : ea ∈ ({b, b'} : Block) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hea_nb h; exact hea_nb' h
          · have hm : eb ∈ ({b, b'} : Block) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact heb_b h; exact heb_nb' h
          · have hm : ea ∈ ({b', eb} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hea_nb' h; exact hea_ne_eb h
        have hTP_eq : TPSet L v₀ = {{a, a'}, {b, b'}, {a', ea}, {b', eb}} := (eq_of_subset_of_card_le
          (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl; exact hp1; exact hp2; exact hp3; exact hp4)
          (by
            have hc4 : ({{a, a'}, {b, b'}, {a', ea}, {b', eb}} : Space).card = 4 := by
              rw [card_insert_of_notMem (by simp [h4ne.1, h4ne.2.1, h4ne.2.2.1]),
                  card_insert_of_notMem (by simp [h4ne.2.2.2.1, h4ne.2.2.2.2.1]), card_pair h4ne.2.2.2.2.2]
            omega)).symm
        -- Pick the 7th vertex v3 ∈ R₂ \ {a, a', b, b', ea, eb} and kill via kill_v3_of_m10_r0_r7 on (x, y, v3)!
        let S6 : Block := {a, a', b, b', ea, eb}
        have hS6_le6 : S6.card ≤ 6 := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)) 1)) 1)) 1)
        have hpos : 0 < (R₂ \ S6).card := by
          have := card_sdiff_add_card_inter R₂ S6; have : (R₂ ∩ S6).card ≤ 6 := (card_le_card inter_subset_right).trans hS6_le6; omega
        obtain ⟨v3, hv3m⟩ := card_pos.mp hpos
        have hv3R2 := (mem_sdiff.mp hv3m).1; have hv3n6 := (mem_sdiff.mp hv3m).2
        have hv3_ne : v3 ≠ a ∧ v3 ≠ a' ∧ v3 ≠ b ∧ v3 ≠ b' ∧ v3 ≠ ea ∧ v3 ≠ eb := by
          simp only [S6, mem_insert, mem_singleton, not_or] at hv3n6; exact hv3n6
        have hv3w : v3 ∈ univ.image w := by
          by_contra hnw; have hm : v3 ∈ ({a, b} : Block) := hU2u_eq ▸ mem_sdiff.mpr ⟨hv3R2, hnw⟩
          simp only [mem_insert, mem_singleton] at hm; rcases hm with h|h; exact hv3_ne.1 h; exact hv3_ne.2.2.1 h
        have hv3_nx : v3 ≠ x := by rcases ha_eq with ⟨rfl, _⟩|⟨_, rfl⟩; exact hv3_ne.1; exact hv3_ne.2.1
        have hv3_ny : v3 ≠ y := by rcases hb_eq with ⟨rfl, _⟩|⟨_, rfl⟩; exact hv3_ne.2.2.1; exact hv3_ne.2.2.2.1
        have hnot_TP_v3 : ∀ u : Point, ({u, v3} : Block) ∉ TPSet L v₀ := fun u hp => by
          rw [hTP_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hp
          rcases hp with h|h|h|h <;> (have hm : v3 ∈ _ := h ▸ mem_insert_of_mem (mem_singleton_self _); simp only [mem_insert, mem_singleton] at hm; rcases hm with hm|hm <;> first | exact hv3_ne.1 hm | exact hv3_ne.2.1 hm | exact hv3_ne.2.2.1 hm | exact hv3_ne.2.2.2.1 hm | exact hv3_ne.2.2.2.2.1 hm | exact hv3_ne.2.2.2.2.2 hm)
        have hExv3 : ({x, v3} : Block) ∈ ERem L N := by
          by_contra hnot
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hv3R2).1 hv3_nx.symm hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · exact hnot_TP_v3 x ((mem_TPSet hv3_nx.symm (mem_union_right _ hxR2) (mem_union_right _ hv3R2)).mpr ⟨t, htT, hsub⟩)
          · rcases ha_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · obtain ⟨g0, hg0⟩ := card_eq_one.mp haC1
              have h1 : γa = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, ea}, hea_ex, mem_insert_self _ _⟩⟩)
              have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, v3}, hγ, mem_insert_self _ _⟩⟩)
              exact hv3_ne.2.2.2.2.1 (MVerts_partner_unique hN hea_ex ((h2.trans h1.symm) ▸ hγ) hea_a).symm
            · have : 0 < CExtra v₀ w N a' := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a', v3}, hγ, mem_insert_self _ _⟩⟩⟩; omega
        have hEyv3 : ({y, v3} : Block) ∈ ERem L N := by
          by_contra hnot
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hv3R2).1 hv3_ny.symm hnot with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · exact hnot_TP_v3 y ((mem_TPSet hv3_ny.symm (mem_union_right _ hyR2) (mem_union_right _ hv3R2)).mpr ⟨t, htT, hsub⟩)
          · rcases hb_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · obtain ⟨g0, hg0⟩ := card_eq_one.mp hbC1
              have h1 : γb = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, eb}, heb_ex, mem_insert_self _ _⟩⟩)
              have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, v3}, hγ, mem_insert_self _ _⟩⟩)
              exact hv3_ne.2.2.2.2.2 (MVerts_partner_unique hN heb_ex ((h2.trans h1.symm) ▸ hγ) heb_b).symm
            · have : 0 < CExtra v₀ w N b' := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b', v3}, hγ, mem_insert_self _ _⟩⟩⟩; omega
        have hR2_eq7 : R₂ = insert v3 S6 := (eq_of_subset_of_card_le
          (fun v hv => by simp only [S6, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact hv3R2; exact haR; exact ha'R; exact hbR; exact hb'R; exact heaR2; exact hebR2)
          (by
            have h6 : S6.card = 6 := by
              rw [card_insert_of_notMem (by simp [haa', hab, hab', hea_a.symm, heb_na.symm]),
                  card_insert_of_notMem (by simp [ha'b, ha'b', hea_na'.symm, heb_na'.symm]),
                  card_insert_of_notMem (by simp [hbb', hea_nb.symm, heb_b.symm]),
                  card_insert_of_notMem (by simp [hea_nb'.symm, heb_nb'.symm]), card_pair hea_ne_eb]
            rw [card_insert_of_notMem hv3n6, h6, hr2_7])).symm
        exact kill_v3_of_m10_r0_r7 hsize hlin hcov hmax hv₀ hsupp11 (by omega) (by omega) hc hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          hxB hyB hxy hv3_nx.symm hv3_ny.symm hExy hExv3 hEyv3 hFxy hv3R2 hv3w fun γ p hpv he hpH5 => by
            have hpR2 : p ∈ R₂ := hH5_sub_R2 hpH5
            rw [hR2_eq7, mem_insert, mem_insert, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hpR2
            have he_comm : ({p, v3} : Block) ∈ ExtraN v₀ w N γ := by rw [pair_comm]; exact he
            rcases hpR2 with hp|hp|hp|hp|hp|hp|hp <;> rw [hp] at he_comm hpH5 hpv
            · exact hpv rfl
            · obtain ⟨g0, hg0⟩ := card_eq_one.mp haC1
              have h1 : γa = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, ea}, hea_ex, mem_insert_self _ _⟩⟩)
              have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, v3}, he_comm, mem_insert_self _ _⟩⟩)
              exact hv3_ne.2.2.2.2.1 (MVerts_partner_unique hN hea_ex ((h2.trans h1.symm) ▸ he_comm) hea_a).symm
            · exact ((hB_p a' ha'B).2.1 ha'R ha'w).2.2 hpH5
            · obtain ⟨g0, hg0⟩ := card_eq_one.mp hbC1
              have h1 : γb = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, eb}, heb_ex, mem_insert_self _ _⟩⟩)
              have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, v3}, he_comm, mem_insert_self _ _⟩⟩)
              exact hv3_ne.2.2.2.2.2 (MVerts_partner_unique hN heb_ex ((h2.trans h1.symm) ▸ he_comm) heb_b).symm
            · exact ((hB_p b' hb'B).2.1 hb'R hb'w).2.2 hpH5
            · obtain ⟨g0, hg0⟩ := card_eq_one.mp heaC1
              have h1 : γa = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{a, ea}, hea_ex, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
              have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{ea, v3}, he_comm, mem_insert_self _ _⟩⟩)
              exact hv3_ne.1 (MVerts_partner_unique hN (by rw [pair_comm]; exact hea_ex) ((h2.trans h1.symm) ▸ he_comm) hea_a.symm).symm
            · obtain ⟨g0, hg0⟩ := card_eq_one.mp hebC1
              have h1 : γb = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{b, eb}, heb_ex, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
              have h2 : γ = g0 := mem_singleton.mp (hg0 ▸ mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{eb, v3}, he_comm, mem_insert_self _ _⟩⟩)
              exact hv3_ne.2.2.1 (MVerts_partner_unique hN (by rw [pair_comm]; exact heb_ex) ((h2.trans h1.symm) ▸ he_comm) heb_b.symm).symm
      · rw [if_pos hea_in] at hB_aa'; rw [if_neg heb_in] at hB_bb'
        exact hkill_23 (Or.inr ⟨hB_aa', hB_bb'⟩)
    · rw [if_neg hea_in] at hB_aa'
      exact hkill_23 (Or.inl ⟨hB_aa', hB_bb'.trans (by split_ifs <;> omega)⟩)
  -- Dispatch on which 2 of {pw, x, y, z} are outside univ.image w!
  have hmem_cnt : (if x ∉ univ.image w then 1 else 0) + (if z ∉ univ.image w then 1 else 0) +
      (if y ∉ univ.image w then 1 else 0) + (if pw ∉ univ.image w then 1 else 0) = 2 := by
    have heq : K4 ∩ U2u = K4.filter fun v => v ∉ univ.image w := by
      ext v; simp only [K4, U2u, mem_inter, mem_sdiff, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hK, _, hnw⟩; exact ⟨hK, hnw⟩
      · rintro ⟨hK, hnw⟩; refine ⟨hK, ?_, hnw⟩; rcases hK with rfl|rfl|rfl|rfl; exact hwR2; exact hxR2; exact hyR2; exact hzR2
    rw [heq, card_eq_sum_ones, sum_filter] at hK4_u2u2
    rw [sum_insert (by simp [hwx, hwy, hwz]), sum_insert (by simp [hxy, hxz]), sum_pair hyz] at hK4_u2u2; omega
  by_cases hxw : x ∈ univ.image w
  · by_cases hzw : z ∈ univ.image w
    · have hyw : y ∉ univ.image w := by by_contra h; rw [if_neg (not_not.mpr hxw), if_neg (not_not.mpr hzw), if_neg (not_not.mpr h)] at hmem_cnt; split_ifs at hmem_cnt <;> omega
      have hww : pw ∉ univ.image w := by by_contra h; rw [if_neg (not_not.mpr hxw), if_neg (not_not.mpr hzw), if_neg (not_not.mpr h)] at hmem_cnt; split_ifs at hmem_cnt <;> omega
      by_cases hB3 : (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 3
      · have hB2 : (BadERem L v₀ N x ∩ BadERem L v₀ N z).card ≤ 2 := by
          have hxC0 := ((hB_p x hxB).2.1 hxR2 hxw).1; have hzC0 := ((hB_p z hzB).2.1 hzR2 hzw).1
          obtain ⟨t0, ht0T, hsub0⟩ : ∃ t ∈ TSet L, ({x, z} : Block) ⊆ t := by
            rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 (mem_filter.mp hzR2).1 hxz hnot_xz with h | ⟨γ, hγ⟩
            · exact h
            · exfalso; have : 0 < CExtra v₀ w N x := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, z}, hγ, mem_insert_self _ _⟩⟩⟩; omega
          exact (card_le_card (inter_subset_inter (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hxR2).1 hxC0)
            (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hzR2).1 hzC0))).trans
            (NT_inter_le2_of_common_triple hlin hmax hxz (mem_filter.mp hxR2).2 (mem_filter.mp hzR2).2 ht0T (hsub0 (by simp)) (hsub0 (by simp)))
        exact hkill_23 (Or.inl ⟨hB2, hB3⟩)
      · exact hopp y pw x z hyB hwB hxB hzB hwy.symm hxy.symm hyz hwx hwz hxz hyR2 hwR2 hxR2 hzR2 hyw hww hxw hzw
          (by rw [pair_comm]; exact hExy) hEwx hnot_yw hnot_xz hFw_eq.symm hFz_eq.symm (by rw [union_comm]; exact hFxy) (by omega)
    · by_cases hyw : y ∈ univ.image w
      · have hww : pw ∉ univ.image w := by by_contra h; rw [if_neg (not_not.mpr hxw), if_pos hzw, if_neg (not_not.mpr hyw), if_neg (not_not.mpr h)] at hmem_cnt; omega
        exact hsplit z x pw y (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hzw hxw hww hyw
      · have hww : pw ∈ univ.image w := by by_contra h; rw [if_neg (not_not.mpr hxw), if_pos hzw, if_pos hyw, if_pos h] at hmem_cnt; omega
        exact hsplit z x y pw (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hzw hxw hyw hww
  · by_cases hzw : z ∈ univ.image w
    · by_cases hyw : y ∈ univ.image w
      · have hww : pw ∉ univ.image w := by by_contra h; rw [if_pos hxw, if_neg (not_not.mpr hzw), if_neg (not_not.mpr hyw), if_neg (not_not.mpr h)] at hmem_cnt; omega
        exact hsplit x z pw y (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hxw hzw hww hyw
      · have hww : pw ∈ univ.image w := by by_contra h; rw [if_pos hxw, if_neg (not_not.mpr hzw), if_pos hyw, if_pos h] at hmem_cnt; omega
        exact hsplit x z y pw (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hxw hzw hyw hww
    · have hyw : y ∈ univ.image w := by by_contra h; rw [if_pos hxw, if_pos hzw, if_pos h] at hmem_cnt; split_ifs at hmem_cnt <;> omega
      have hww : pw ∈ univ.image w := by by_contra h; rw [if_pos hxw, if_pos hzw, if_pos h] at hmem_cnt; split_ifs at hmem_cnt <;> omega
      by_cases hB3 : (BadERem L v₀ N x ∩ BadERem L v₀ N z).card ≤ 3
      · have hB2 : (BadERem L v₀ N y ∩ BadERem L v₀ N pw).card ≤ 2 := by
          have hyC0 := ((hB_p y hyB).2.1 hyR2 hyw).1; have hwC0 := ((hB_p pw hwB).2.1 hwR2 hww).1
          obtain ⟨t0, ht0T, hsub0⟩ : ∃ t ∈ TSet L, ({y, pw} : Block) ⊆ t := by
            rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 (mem_filter.mp hwR2).1 hwy.symm hnot_yw with h | ⟨γ, hγ⟩
            · exact h
            · exfalso; have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_self _ _⟩⟩⟩; omega
          exact (card_le_card (inter_subset_inter (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hyR2).1 hyC0)
            (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp hwR2).1 hwC0))).trans
            (NT_inter_le2_of_common_triple hlin hmax hwy.symm (mem_filter.mp hyR2).2 (mem_filter.mp hwR2).2 ht0T (hsub0 (by simp)) (hsub0 (by simp)))
        exact hkill_23 (Or.inr ⟨hB3, hB2⟩)
      · exact hopp x z y pw hxB hzB hyB hwB hxz hxy hwx.symm hyz.symm hwz.symm hwy.symm hxR2 hzR2 hyR2 hwR2 hxw hzw hyw hww
          hExy (by rw [pair_comm]; exact hEyz) hnot_xz hnot_yw hFz_eq.symm hFw_eq.symm hFxy (by omega)

-- 4. KILL CASE A: adjacent x, y ∈ R₂ ∩ BSet in an induced cycle pw - x - y - z!
set_option maxHeartbeats 1600000 in
private lemma kill_case_A {L : Space} {v₀ : Point}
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
    {N : Fin 6 → Space} (hN : Compatible L c N) (hstar : ∀ γ, ({v₀, w γ} : Block) ∈ N γ)
    (hdeg6 : ∀ v : Point, deg (ERem L N) v ≤ 6)
    (hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card)
    {pw x y z : Point}
    (hwB : pw ∈ BSet L N) (hxB : x ∈ BSet L N) (hyB : y ∈ BSet L N) (hzB : z ∈ BSet L N)
    (hwx : pw ≠ x) (hwy : pw ≠ y) (hwz : pw ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxR2 : x ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hyR2 : y ∈ (V11 v₀).filter fun v => deg (TSet L) v = 2)
    (hEwx : ({pw, x} : Block) ∈ ERem L N) (hExy : ({x, y} : Block) ∈ ERem L N) (hEyz : ({y, z} : Block) ∈ ERem L N)
    (hnot_xz : ({x, z} : Block) ∉ ERem L N) (hnot_yw : ({y, pw} : Block) ∉ ERem L N)
    (hL4_wz : (((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪ ((V11 v₀).filter fun v => deg (TSet L) v = 2)).card = 4 →
      ({pw, z} : Block) ∈ ERem L N) :
    False := by
  let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
  let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let U2u := R₂ \ univ.image w
  let U2c := R₂ ∩ univ.image w
  let K4 : Block := {pw, x, y, z}
  obtain ⟨hB_sub, hH5_sub, hB_p, hH5_p⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  change R₁.card ≤ 3 ∧ (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) at hrb
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hK4_subB : K4 ⊆ BSet L N := fun v hv => by simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact hwB; exact hxB; exact hyB; exact hzB
  have hK4_sub12 : K4 ⊆ R₁ ∪ R₂ := hK4_subB.trans hB_sub
  have hK4c : K4.card = 4 := by
    rw [card_insert_of_notMem (by simp [hwx, hwy, hwz]), card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hr12_ge4 : 4 ≤ R₁.card + R₂.card := by rw [← card_union_of_disjoint hR12_disj, ← hK4c]; exact card_le_card hK4_sub12
  have hr2_ge2 : 2 ≤ R₂.card := (card_pair hxy) ▸ card_le_card (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hxR2; exact hyR2)
  have hr1_le2 : R₁.card ≤ 2 := by
    by_contra hgt; have h3 : R₁.card = 3 := by have := hrb.1; omega
    have := hrb.2.1 h3; omega
  have hU2u_bound : U2u.card ≤ if R₁.card + R₂.card ≤ 5 then 0 else R₁.card + R₂.card - 5 := by
    by_cases hne : U2u.Nonempty
    · have h5 := hU2_bound hne
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card at h5
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card + U2u.card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by ext v; simp
        have h2 : (R₁ ∪ R₂) \ univ.image w = U2u := by
          ext v; simp only [U2u, mem_sdiff, mem_union]
          exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩, fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
        rw [h1, ← h2, add_comm]; exact (card_sdiff_add_card_inter _ _).symm
      rw [card_union_of_disjoint hR12_disj] at hpart; split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hU_card : (V11 v₀ \ (R₁ ∪ R₂)).card = 11 - R₁.card - R₂.card := by
    have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)),
        card_union_of_disjoint hR12_disj, hW11]; omega
  have htp := TPSet_card_bound hlin hmax hv₀ hsupp11
  change 2 * (TPSet L v₀).card + 4 * (3 * (TSet L).card - R₁.card - 2 * R₂.card) ≤
    6 * (TSet L).card + (V11 v₀ \ (R₁ ∪ R₂)).card * ((V11 v₀ \ (R₁ ∪ R₂)).card - 1) at htp
  rw [hU_card] at htp
  -- FreeN x ⊔ FreeN y = univ, FreeN z ⊆ FreeN x, FreeN pw ⊆ FreeN y!
  have hFx3 : (FreeN v₀ c w N x).card = 3 := by by_cases h : x ∈ univ.image w; exact ((hB_p x hxB).2.1 hxR2 h).2.1; exact ((hB_p x hxB).2.2 hxR2 h).2
  have hFy3 : (FreeN v₀ c w N y).card = 3 := by by_cases h : y ∈ univ.image w; exact ((hB_p y hyB).2.1 hyR2 h).2.1; exact ((hB_p y hyB).2.2 hyR2 h).2
  have hdxy : Disjoint (FreeN v₀ c w N x) (FreeN v₀ c w N y) := disjoint_left.mpr fun γ h1 h2 => no_add_of_min hN hstar hdeg6 hmin hxB hExy h1 h2
  have hFxy : FreeN v₀ c w N x ∪ FreeN v₀ c w N y = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hdxy, hFx3, hFy3, card_univ, Fintype.card_fin])
  have hFz_sub : FreeN v₀ c w N z ⊆ FreeN v₀ c w N x := fun γ hγ =>
    (mem_union.mp (hFxy.symm ▸ mem_univ γ)).resolve_right fun hyF => no_add_of_min hN hstar hdeg6 hmin hyB hEyz hyF hγ
  have hFw_sub : FreeN v₀ c w N pw ⊆ FreeN v₀ c w N y := fun γ hγ =>
    (mem_union.mp (hFxy.symm ▸ mem_univ γ)).resolve_left fun hxF => no_add_of_min hN hstar hdeg6 hmin hxB (by rw [pair_comm]; exact hEwx) hxF hγ
  -- Helper: if (x ∈ U2c ∨ z ∈ U2c) ∧ (y ∈ U2c ∨ pw ∈ U2c), then |TPSet| ≥ 2!
  have hTP_ge2 : (x ∈ U2c ∨ z ∈ U2c) → (y ∈ U2c ∨ pw ∈ U2c) → 2 ≤ (TPSet L v₀).card := by
    intro hxz_c hyw_c
    have h1 : ({x, z} : Block) ∈ TPSet L v₀ := by
      have hzV : z ∈ V11 v₀ := by rcases mem_union.mp (hB_sub hzB) with h|h <;> exact (mem_filter.mp h).1
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 hzV hxz hnot_xz with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
      · exact (mem_TPSet hxz (mem_union_right _ hxR2) (hB_sub hzB)).mpr ⟨t, htT, hsub⟩
      · exfalso; rcases hxz_c with hxC | hzC
        · have hC0 := ((hB_p x hxB).2.1 (mem_inter.mp hxC).1 (mem_inter.mp hxC).2).1
          have : 0 < CExtra v₀ w N x := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, z}, hγ, mem_insert_self _ _⟩⟩⟩; omega
        · have hC0 := ((hB_p z hzB).2.1 (mem_inter.mp hzC).1 (mem_inter.mp hzC).2).1
          have : 0 < CExtra v₀ w N z := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, z}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩; omega
    have h2 : ({y, pw} : Block) ∈ TPSet L v₀ := by
      have hwV : pw ∈ V11 v₀ := by rcases mem_union.mp (hB_sub hwB) with h|h <;> exact (mem_filter.mp h).1
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 hwV hwy.symm hnot_yw with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
      · exact (mem_TPSet hwy.symm (mem_union_right _ hyR2) (hB_sub hwB)).mpr ⟨t, htT, hsub⟩
      · exfalso; rcases hyw_c with hyC | hwC
        · have hC0 := ((hB_p y hyB).2.1 (mem_inter.mp hyC).1 (mem_inter.mp hyC).2).1
          have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_self _ _⟩⟩⟩; omega
        · have hC0 := ((hB_p pw hwB).2.1 (mem_inter.mp hwC).1 (mem_inter.mp hwC).2).1
          have : 0 < CExtra v₀ w N pw := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩; omega
    have hne : ({x, z} : Block) ≠ {y, pw} := fun h => by
      have : x ∈ ({y, pw} : Block) := h ▸ mem_insert_self _ _; simp only [mem_insert, mem_singleton] at this
      rcases this with h|h; exact hxy h; exact hwx h.symm
    exact (card_pair hne) ▸ card_le_card (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl|rfl; exact h1; exact h2)
  -- Side gain helpers:
  -- For (u, a) ∈ {(x, z), (y, pw)}:
  --   - if u, a ∈ U2c ⇒ side_le2 (18→2, 15→4, 12→6, ≤9→7)!
  --   - if (u ∈ U2c, a ∈ U2u) or (u ∈ U2u, a ∈ U2c) or (u ∈ U2c, a ∈ R₁) ⇒ side_le3 (15→2, 12→4, ≤9→5)!
  have hside_le2 : ∀ (u a : Point), u ≠ a → u ∈ BSet L N → a ∈ BSet L N → u ∈ U2c → a ∈ U2c →
      ({u, a} : Block) ∉ ERem L N → FreeN v₀ c w N a ⊆ FreeN v₀ c w N u →
      let S := ∑ γ ∈ FreeN v₀ c w N u, (SCol6 c γ).card
      let R := ∑ γ ∈ FreeN v₀ c w N u, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card
      (S = 18 → 2 ≤ R) ∧ (S = 15 → 4 ≤ R) ∧ (S = 12 → 6 ≤ R) ∧ (S ≤ 9 → 7 ≤ R) := by
    intro u a hua huB haB huC haC hnotE hFsub S R
    have huR := (mem_inter.mp huC).1; have huw := (mem_inter.mp huC).2
    have haR := (mem_inter.mp haC).1; have haw := (mem_inter.mp haC).2
    have huC0 := ((hB_p u huB).2.1 huR huw).1; have haC0 := ((hB_p a haB).2.1 haR haw).1
    have hFu3 := ((hB_p u huB).2.1 huR huw).2.1; have hFa3 := ((hB_p a haB).2.1 haR haw).2.1
    have hFa_eq : FreeN v₀ c w N a = FreeN v₀ c w N u := eq_of_subset_of_card_le hFsub (by omega)
    obtain ⟨t0, ht0T, hsub0⟩ : ∃ t ∈ TSet L, ({u, a} : Block) ⊆ t := by
      rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp huR).1 (mem_filter.mp haR).1 hua hnotE with h | ⟨γ, hγ⟩
      · exact h
      · exfalso; have : 0 < CExtra v₀ w N u := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u, a}, hγ, mem_insert_self _ _⟩⟩⟩; omega
    have hB2 : (BadERem L v₀ N u ∩ BadERem L v₀ N a).card ≤ 2 :=
      (card_le_card (inter_subset_inter (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp huR).1 huC0)
        (BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp haR).1 haC0))).trans
        (NT_inter_le2_of_common_triple hlin hmax hua (mem_filter.mp huR).2 (mem_filter.mp haR).2 ht0T (hsub0 (by simp)) (hsub0 (by simp)))
    have hpg := pair_gain_le2 hlin hmax hv₀ hc hpair hw_av hFu3 hua
      (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFa_eq.symm ▸ hγ)).2.1) hB2
    have hgle : ∑ γ ∈ FreeN v₀ c w N u, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase a \ (BadERem L v₀ N u ∩ BadERem L v₀ N a)).card ≤ R :=
      sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin huB haB hγ (hFa_eq.symm ▸ hγ)
    exact ⟨fun h => (hpg.1 h).trans hgle, fun h => (hpg.2.1 h).trans hgle, fun h => (hpg.2.2.1 h).trans hgle, fun h => (hpg.2.2.2 h).trans hgle⟩
  have hside_le3 : ∀ (u a : Point), u ≠ a → u ∈ BSet L N → a ∈ BSet L N → u ∈ R₂ →
      ({u, a} : Block) ∉ ERem L N → FreeN v₀ c w N a ⊆ FreeN v₀ c w N u →
      ((u ∈ U2c ∧ a ∈ R₁) ∨ (u ∈ U2c ∧ a ∈ U2u) ∨ (u ∈ U2u ∧ a ∈ U2c)) →
      let S := ∑ γ ∈ FreeN v₀ c w N u, (SCol6 c γ).card
      let R := ∑ γ ∈ FreeN v₀ c w N u, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card
      (S = 15 → 2 ≤ R) ∧ (S = 12 → 4 ≤ R) ∧ (S ≤ 9 → 5 ≤ R) := by
    intro u a hua huB haB huR hnotE hFsub htype S R
    have hFu3 : (FreeN v₀ c w N u).card = 3 := by by_cases h : u ∈ univ.image w; exact ((hB_p u huB).2.1 huR h).2.1; exact ((hB_p u huB).2.2 huR h).2
    rcases htype with ⟨huC, haR1⟩ | ⟨huC, haU⟩ | ⟨huU, haC⟩
    · exact (mixed_R2_R1_gain_sum hsize hlin hcov hmax hv₀ hc hpair hw_av hN hstar hdeg6 hmin
        hua huB haB (mem_filter.mp huR).1 (mem_filter.mp haR1).1 (hR1_sub haR1) hnotE hFu3 ((hB_p a haB).1 haR1).2 hFsub).1 (mem_inter.mp huC).2
    · have huw := (mem_inter.mp huC).2; have haR := (mem_sdiff.mp haU).1; have hanw := (mem_sdiff.mp haU).2
      have huC0 := ((hB_p u huB).2.1 huR huw).1; have haC1 := ((hB_p a haB).2.2 haR hanw).1
      have hFa3 := ((hB_p a haB).2.2 haR hanw).2
      have hFa_eq : FreeN v₀ c w N a = FreeN v₀ c w N u := eq_of_subset_of_card_le hFsub (by omega)
      obtain ⟨t0, ht0T, hsub0⟩ : ∃ t ∈ TSet L, ({u, a} : Block) ⊆ t := by
        rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp huR).1 (mem_filter.mp haR).1 hua hnotE with h | ⟨γ, hγ⟩
        · exact h
        · exfalso; have : 0 < CExtra v₀ w N u := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u, a}, hγ, mem_insert_self _ _⟩⟩⟩; omega
      obtain ⟨γa, hγa⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N a)
      obtain ⟨ea, hea_a, hea_ex⟩ := MVerts_partner hN (mem_filter.mp hγa).2
      have hB3 : (BadERem L v₀ N u ∩ BadERem L v₀ N a).card ≤ 3 := by
        have h1 := BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp huR).1 huC0
        have h2 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp haR).1 haC1 hea_ex hea_a
        have hsub : BadERem L v₀ N u ∩ BadERem L v₀ N a ⊆ insert ea (NT L u ∩ NT L a) := fun v hv => by
          rcases mem_insert.mp (h2 (mem_inter.mp hv).2) with rfl | h2'; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mpr ⟨h1 (mem_inter.mp hv).1, h2'⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
          have := NT_inter_le2_of_common_triple hlin hmax hua (mem_filter.mp huR).2 (mem_filter.mp haR).2 ht0T (hsub0 (by simp)) (hsub0 (by simp)); omega))
      have hpg := pair_gain_le3 hmax hv₀ hc hpair hw_av hFu3 hua
        (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFa_eq.symm ▸ hγ)).2.1) hB3
      have hgle : ∑ γ ∈ FreeN v₀ c w N u, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase a \ (BadERem L v₀ N u ∩ BadERem L v₀ N a)).card ≤ R :=
        sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin huB haB hγ (hFa_eq.symm ▸ hγ)
      exact ⟨fun h => (hpg.1 h).trans hgle, fun h => (hpg.2.1 h).trans hgle, fun h => (hpg.2.2 h).trans hgle⟩
    · have hunw := (mem_sdiff.mp huU).2; have haR := (mem_inter.mp haC).1; have haw := (mem_inter.mp haC).2
      have huC1 := ((hB_p u huB).2.2 huR hunw).1; have haC0 := ((hB_p a haB).2.1 haR haw).1
      have hFa3 := ((hB_p a haB).2.1 haR haw).2.1
      have hFa_eq : FreeN v₀ c w N a = FreeN v₀ c w N u := eq_of_subset_of_card_le hFsub (by omega)
      obtain ⟨t0, ht0T, hsub0⟩ : ∃ t ∈ TSet L, ({u, a} : Block) ⊆ t := by
        rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp huR).1 (mem_filter.mp haR).1 hua hnotE with h | ⟨γ, hγ⟩
        · exact h
        · exfalso; have : 0 < CExtra v₀ w N a := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{u, a}, hγ, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩; omega
      obtain ⟨γu, hγu⟩ := card_pos.mp (by omega : 0 < CExtra v₀ w N u)
      obtain ⟨eu, heu_u, heu_ex⟩ := MVerts_partner hN (mem_filter.mp hγu).2
      have hB3 : (BadERem L v₀ N u ∩ BadERem L v₀ N a).card ≤ 3 := by
        have h1 := BadERem_sub_NT_insert_of_CExtra1 hsize hlin hcov hN (mem_filter.mp huR).1 huC1 heu_ex heu_u
        have h2 := BadERem_sub_NT_of_CExtra0 hsize hlin hcov (c := c) (mem_filter.mp haR).1 haC0
        have hsub : BadERem L v₀ N u ∩ BadERem L v₀ N a ⊆ insert eu (NT L u ∩ NT L a) := fun v hv => by
          rcases mem_insert.mp (h1 (mem_inter.mp hv).1) with rfl | h1'; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mpr ⟨h1', h2 (mem_inter.mp hv).2⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
          have := NT_inter_le2_of_common_triple hlin hmax hua (mem_filter.mp huR).2 (mem_filter.mp haR).2 ht0T (hsub0 (by simp)) (hsub0 (by simp)); omega))
      have hpg := pair_gain_le3 hmax hv₀ hc hpair hw_av hFu3 hua
        (fun γ hγ => (mem_filter.mp hγ).2.1) (fun γ hγ => (mem_filter.mp (hFa_eq.symm ▸ hγ)).2.1) hB3
      have hgle : ∑ γ ∈ FreeN v₀ c w N u, ((((V11 v₀ \ SCol6 c γ).erase (w γ)).erase u).erase a \ (BadERem L v₀ N u ∩ BadERem L v₀ N a)).card ≤ R :=
        sum_le_sum fun γ hγ => gain_le_H5_MVerts_pair hN hstar hdeg6 hmin huB haB hγ (hFa_eq.symm ▸ hγ)
      exact ⟨fun h => (hpg.1 h).trans hgle, fun h => (hpg.2.1 h).trans hgle, fun h => (hpg.2.2 h).trans hgle⟩
  have hSc_vals : ∀ γ : Fin 6, (SCol6 c γ).card = 0 ∨ (SCol6 c γ).card = 3 ∨ (SCol6 c γ).card = 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  have hSx_le18 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card ≤ 18 := by
    calc _ ≤ ∑ _γ ∈ FreeN v₀ c w N x, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
      _ = 18 := by rw [sum_const, hFx3]; decide
  have hSy_le18 : ∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card ≤ 18 := by
    calc _ ≤ ∑ _γ ∈ FreeN v₀ c w N y, 6 := sum_le_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
      _ = 18 := by rw [sum_const, hFy3]; decide
  have hSx_div : 3 ∣ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card := dvd_sum fun γ _ => by rcases hSc_vals γ with h|h|h <;> omega
  have htotS : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card + ∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 3 * (TSet L).card := by
    rw [← sum_union hdxy, hFxy, sum_SCol6_card hmax hc]
  have htotR : ∑ γ ∈ FreeN v₀ c w N x, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card +
      ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card = ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card := by
    rw [← sum_union hdxy, hFxy]
  have hRHS := caseA_RHS_bound hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar hK4_subB
  change ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤
    2 * (K4 ∩ R₁).card + 3 * (R₁ \ K4).card + (K4 ∩ U2u).card + 2 * (U2u \ K4).card + (U2c \ K4).card at hRHS
  -- Also note: (K4 ∩ R₁).card + (R₁ \ K4).card = R₁.card, (K4 ∩ U2u).card + (U2u \ K4).card = U2u.card,
  -- (K4 ∩ U2c).card + (U2c \ K4).card = U2c.card = R₂.card - U2u.card, and (K4 ∩ R₁).card + (K4 ∩ U2u).card + (K4 ∩ U2c).card = 4!
  have hK4_split : (K4 ∩ R₁).card + (K4 ∩ U2u).card + (K4 ∩ U2c).card = 4 := by
    have hR2p : R₂ = U2u ∪ U2c := by ext v; simp only [U2u, U2c, mem_union, mem_sdiff, mem_inter]; by_cases h : v ∈ univ.image w <;> simp [h]
    have hd1 : Disjoint (K4 ∩ R₁) (K4 ∩ U2u ∪ K4 ∩ U2c) := disjoint_left.mpr fun v h1 h2 => by
      rcases mem_union.mp h2 with h|h
      · exact disjoint_left.mp hR12_disj (mem_inter.mp h1).2 (mem_sdiff.mp (mem_inter.mp h).2).1
      · exact disjoint_left.mp hR12_disj (mem_inter.mp h1).2 (mem_inter.mp (mem_inter.mp h).2).1
    have hd2 : Disjoint (K4 ∩ U2u) (K4 ∩ U2c) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h2).2).2
    have heq : K4 = (K4 ∩ R₁) ∪ (K4 ∩ U2u ∪ K4 ∩ U2c) := by
      ext v; constructor
      · intro hv; rcases mem_union.mp (hK4_sub12 hv) with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, h1⟩)
        · rw [hR2p] at h2; rcases mem_union.mp h2 with hu | hc'
          · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hv, hu⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hv, hc'⟩))
      · intro hv; rcases mem_union.mp hv with h | h
        · exact (mem_inter.mp h).1
        · rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).1
    have hc4 := congrArg Finset.card heq; rw [hK4c, card_union_of_disjoint hd1, card_union_of_disjoint hd2] at hc4; omega
  have hR1_s := card_sdiff_add_card_inter R₁ K4; rw [inter_comm] at hR1_s
  have hU2u_s := card_sdiff_add_card_inter U2u K4; rw [inter_comm] at hU2u_s
  have hU2c_s := card_sdiff_add_card_inter U2c K4; rw [inter_comm] at hU2c_s
  have hR2_s : U2u.card + U2c.card = R₂.card := by
    have := card_sdiff_add_card_inter R₂ (univ.image w); exact this
  -- Split by R₁.card ∈ {2, 1, 0}!
  have hr1_cases : R₁.card = 2 ∨ R₁.card = 1 ∨ R₁.card = 0 := by omega
  rcases hr1_cases with hr1_2 | hr1_1 | hr1_0
  · -- R₁.card = 2!
    have hr2_le4 := (hrb.2.2.1 hr1_2).1
    by_cases hr2_2 : R₂.card = 2
    · -- (m, 2, 2): m = 11 ⇒ maxTp = 0; m = 10 ⇒ (10, 2, 2) direct kill!
      have hU2u_0 : U2u.card = 0 := by rw [if_pos (by omega)] at hU2u_bound; omega
      have hxC : x ∈ U2c := mem_inter.mpr ⟨hxR2, by by_contra h; have : 0 < U2u.card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxR2, h⟩⟩; omega⟩
      have hyC : y ∈ U2c := mem_inter.mpr ⟨hyR2, by by_contra h; have : 0 < U2u.card := card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyR2, h⟩⟩; omega⟩
      by_cases hm11' : (TSet L).card = 11
      · rw [hm11', hr1_2, hr2_2] at htp; have := hTP_ge2 (Or.inl hxC) (Or.inl hyC); omega
      · -- (10, 2, 2): R₁ ∪ R₂ = K4, pw, z ∈ R₁, {pw, z} ∈ ERem (by hL4_wz), H5Set = {pw, z}!
        have hR12_4 : (R₁ ∪ R₂).card = 4 := by rw [card_union_of_disjoint hR12_disj, hr1_2, hr2_2]
        have hEwz := hL4_wz hR12_4
        have hR2_eq : R₂ = {x, y} := (eq_of_subset_of_card_le
          (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hxR2; exact hyR2)
          (by rw [card_pair hxy, hr2_2])).symm
        have hwR1 : pw ∈ R₁ := (mem_union.mp (hB_sub hwB)).resolve_right fun h => by change pw ∈ R₂ at h; rw [hR2_eq, mem_insert, mem_singleton] at h; rcases h with h|h; exact hwx h; exact hwy h
        have hzR1 : z ∈ R₁ := (mem_union.mp (hB_sub hzB)).resolve_right fun h => by change z ∈ R₂ at h; rw [hR2_eq, mem_insert, mem_singleton] at h; rcases h with h|h; exact hxz h.symm; exact hyz h.symm
        have hR1_eq : R₁ = {pw, z} := (eq_of_subset_of_card_le
          (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hwR1; exact hzR1)
          (by rw [card_pair hwz, hr1_2])).symm
        have hH5_eq : H5Set L v₀ w N = {pw, z} := by
          ext v; constructor
          · intro hv; rcases mem_union.mp (hH5_sub hv) with h1 | h2
            · exact hR1_eq ▸ h1
            · change v ∈ R₂ at h2; rw [hR2_eq, mem_insert, mem_singleton] at h2; rcases h2 with h|h
              · subst v; exact absurd hv ((hB_p x hxB).2.1 hxR2 (mem_inter.mp hxC).2).2.2
              · subst v; exact absurd hv ((hB_p y hyB).2.1 hyR2 (mem_inter.mp hyC).2).2.2
          · intro hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with h|h
            · subst v; exact mem_filter.mpr ⟨(mem_filter.mp hwR1).1, by have := (mem_filter.mp hwB).2; omega, by have := ((hB_p pw hwB).1 hwR1).1; omega⟩
            · subst v; exact mem_filter.mpr ⟨(mem_filter.mp hzR1).1, by have := (mem_filter.mp hzB).2; omega, by have := ((hB_p z hzB).1 hzR1).1; omega⟩
        -- pw's 2 extra edges cannot lie in FreeN x (size 3) OR FreeN pw (size 2), leaving ≤ 1 color for 2 extra edges!
        let Mw := univ.filter fun γ : Fin 6 => pw ∈ MVerts v₀ w N γ
        have hMw2 : Mw.card = 2 := ((hB_p pw hwB).1 hwR1).1
        have hFw2 : (FreeN v₀ c w N pw).card = 2 := ((hB_p pw hwB).1 hwR1).2
        have hdisj_MFx : Disjoint Mw (FreeN v₀ c w N x) := disjoint_left.mpr fun γ hM hFx => by
          obtain ⟨b, hbw, he⟩ := MVerts_partner hN (mem_filter.mp hM).2
          have hbH5 := no_swap_of_min hN hstar hdeg6 hmin hxB hFx he hbw (by rw [pair_comm]; exact hEwx)
          rw [hH5_eq, mem_insert, mem_singleton] at hbH5
          have hbz : b = z := hbH5.resolve_left hbw
          exact (mem_sdiff.mp hEwz).2 (mem_biUnion.mpr ⟨γ, mem_univ _, hbz ▸ (mem_erase.mp he).2⟩)
        have hdisj_MFw : Disjoint Mw (FreeN v₀ c w N pw) := disjoint_left.mpr fun γ hM hFw => (mem_filter.mp hFw).2.2 (mem_filter.mp hM).2
        have hdisj_FxFw : Disjoint (FreeN v₀ c w N x) (FreeN v₀ c w N pw) := disjoint_left.mpr fun γ h1 h2 => disjoint_left.mp hdxy h1 (hFw_sub h2)
        have hle6 : (Mw ∪ (FreeN v₀ c w N x ∪ FreeN v₀ c w N pw)).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
        rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_MFx, hdisj_MFw⟩), card_union_of_disjoint hdisj_FxFw, hMw2, hFx3, hFw2] at hle6
        omega
    · -- R₁.card = 2, R₂.card ∈ {3, 4}: (10, 2, 3) has maxTp = 1, (10, 2, 4) has maxTp = 0, (11, 2, ≥3) impossible!
      have hm10_eq : (TSet L).card = 10 := by
        by_contra hne; have h11 : (TSet L).card = 11 := by omega
        have := (hrb.2.2.1 hr1_2).2 h11; omega
      have hU2u_le1 : U2u.card ≤ 1 := by split_ifs at hU2u_bound <;> omega
      -- Since |U2u| ≤ 1, at least ONE of {x, y} is in U2c! Actually check BOTH {x, z} and {y, pw}:
      -- If r₂ = 3, U2u = ∅ so x, y ∈ U2c ⇒ |TPSet| ≥ 2 > 1 = maxTp!
      -- If r₂ = 4, maxTp = 0! Still at least ONE of x, y is in U2c ⇒ |TPSet| ≥ 1 > 0 = maxTp!
      by_cases hr2_3 : R₂.card = 3
      · have hU2u_0 : U2u.card = 0 := by rw [if_pos (by omega)] at hU2u_bound; omega
        have hxC : x ∈ U2c := mem_inter.mpr ⟨hxR2, by by_contra h; have : 0 < U2u.card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxR2, h⟩⟩; omega⟩
        have hyC : y ∈ U2c := mem_inter.mpr ⟨hyR2, by by_contra h; have : 0 < U2u.card := card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyR2, h⟩⟩; omega⟩
        rw [hm10_eq, hr1_2, hr2_3] at htp; have := hTP_ge2 (Or.inl hxC) (Or.inl hyC); omega
      · have hr2_4 : R₂.card = 4 := by omega
        rw [hm10_eq, hr1_2, hr2_4] at htp
        have htp0 : (TPSet L v₀).card = 0 := by omega
        have hxyC : x ∈ U2c ∨ y ∈ U2c := by
          by_contra hno; push Not at hno
          have h2 : 2 ≤ U2u.card := (card_pair hxy) ▸ card_le_card (fun v hv => by
            simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
            · exact mem_sdiff.mpr ⟨hxR2, fun hw => hno.1 (mem_inter.mpr ⟨hxR2, hw⟩)⟩
            · exact mem_sdiff.mpr ⟨hyR2, fun hw => hno.2 (mem_inter.mpr ⟨hyR2, hw⟩)⟩)
          omega
        rcases hxyC with hxC | hyC
        · have hzV : z ∈ V11 v₀ := by rcases mem_union.mp (hB_sub hzB) with h|h <;> exact (mem_filter.mp h).1
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hxR2).1 hzV hxz hnot_xz with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · have : 0 < (TPSet L v₀).card := card_pos.mpr ⟨{x, z}, (mem_TPSet hxz (mem_union_right _ hxR2) (hB_sub hzB)).mpr ⟨t, htT, hsub⟩⟩; omega
          · have hC0 := ((hB_p x hxB).2.1 hxR2 (mem_inter.mp hxC).2).1
            have : 0 < CExtra v₀ w N x := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{x, z}, hγ, mem_insert_self _ _⟩⟩⟩; omega
        · have hwV : pw ∈ V11 v₀ := by rcases mem_union.mp (hB_sub hwB) with h|h <;> exact (mem_filter.mp h).1
          rcases non_edge_decomp hsize hlin hcov (c := c) (w := w) (N := N) (mem_filter.mp hyR2).1 hwV hwy.symm hnot_yw with ⟨t, htT, hsub⟩ | ⟨γ, hγ⟩
          · have : 0 < (TPSet L v₀).card := card_pos.mpr ⟨{y, pw}, (mem_TPSet hwy.symm (mem_union_right _ hyR2) (hB_sub hwB)).mpr ⟨t, htT, hsub⟩⟩; omega
          · have hC0 := ((hB_p y hyB).2.1 hyR2 (mem_inter.mp hyC).2).1
            have : 0 < CExtra v₀ w N y := card_pos.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, mem_MVerts.mpr ⟨{y, pw}, hγ, mem_insert_self _ _⟩⟩⟩; omega
  · -- R₁.card = 1!
    have hr2_le5 := (hrb.2.2.2.1 hr1_1).1
    have hr2_ge3 : 3 ≤ R₂.card := by omega
    by_cases hm11' : (TSet L).card = 11
    · have hr2_le4 := (hrb.2.2.2.1 hr1_1).2 hm11'
      have hU2u_0 : U2u.card = 0 := by rw [if_pos (by omega)] at hU2u_bound; omega
      have hR2_eq_U2c : R₂ = U2c := (eq_of_subset_of_card_le (inter_subset_left : U2c ⊆ R₂) (by change R₂.card ≤ U2c.card; have := hR2_s; omega)).symm
      by_cases hr2_4 : R₂.card = 4
      · -- (11, 1, 4): maxTp = 0!
        rw [hm11', hr1_1, hr2_4] at htp
        have := hTP_ge2 (Or.inl (hR2_eq_U2c ▸ hxR2)) (Or.inl (hR2_eq_U2c ▸ hyR2)); omega
      · -- (11, 1, 3): K4 = R₁ ∪ R₂, RHS = 2, one side le2 and other side le3 ⇒ LHS ≥ 4 > 2!
        have hr2_3 : R₂.card = 3 := by omega
        have hKU0 : (K4 ∩ U2u).card = 0 := by have := card_le_card (inter_subset_right (s₁ := K4) (s₂ := U2u)); omega
        have hKR1 : (K4 ∩ R₁).card = 1 := by omega
        have hRHS_le2 : ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 2 := by omega
        have hxC : x ∈ U2c := hR2_eq_U2c ▸ hxR2; have hyC : y ∈ U2c := hR2_eq_U2c ▸ hyR2
        obtain ⟨k, hk⟩ := hSx_div
        have hS11 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 := by omega
        by_cases hzR1 : z ∈ R₁
        · have hwC : pw ∈ U2c := hR2_eq_U2c ▸ (mem_union.mp (hB_sub hwB)).resolve_left fun hwR1 => by
            have h2 : 2 ≤ R₁.card := (card_pair hwz) ▸ card_le_card (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hwR1; exact hzR1); omega
          have hpx := hside_le3 x z hxz hxB hzB hxR2 hnot_xz hFz_sub (Or.inl ⟨hxC, hzR1⟩)
          have hpy := hside_le2 y pw hwy.symm hyB hwB hyC hwC hnot_yw hFw_sub
          rcases hS11 with h18 | h15
          · have := hpy.2.1 (by omega); omega
          · have := hpx.1 h15; have := hpy.1 (by omega); omega
        · have hzC : z ∈ U2c := hR2_eq_U2c ▸ (mem_union.mp (hB_sub hzB)).resolve_left hzR1
          have hwR1 : pw ∈ R₁ := by
            by_contra hn; have hsub : K4 ⊆ R₂ := fun v hv => by
              simp only [K4, mem_insert, mem_singleton] at hv; rcases hv with h|h|h|h
              · subst v; exact (mem_union.mp (hB_sub hwB)).resolve_left hn
              · subst v; exact hxR2
              · subst v; exact hyR2
              · subst v; exact (mem_inter.mp hzC).1
            have := card_le_card hsub; omega
          have hpx := hside_le2 x z hxz hxB hzB hxC hzC hnot_xz hFz_sub
          have hpy := hside_le3 y pw hwy.symm hyB hwB hyR2 hnot_yw hFw_sub (Or.inl ⟨hyC, hwR1⟩)
          rcases hS11 with h18 | h15
          · have := hpx.1 h18; have := hpy.1 (by omega); omega
          · have := hpx.2.1 h15; omega
    · -- m = 10, R₁.card = 1, R₂.card ∈ {3, 4, 5}!
      have hm10_eq : (TSet L).card = 10 := by omega
      have hU2u_le1 : U2u.card ≤ 1 := by split_ifs at hU2u_bound <;> omega
      -- If |K4 ∩ R₁| = 1 AND |K4 ∩ U2u| = 1 (so R₂.card = 5, U2u.card = 1): call kill_caseA_10_1_5_zR1!
      by_cases hspec : (K4 ∩ R₁).card = 1 ∧ (K4 ∩ U2u).card = 1
      · have hu2u_1 : U2u.card = 1 := by omega
        have hr2_5 : R₂.card = 5 := by split_ifs at hU2u_bound <;> omega
        by_cases hzR1 : z ∈ R₁
        · have hwR2 : pw ∈ R₂ := (mem_union.mp (hB_sub hwB)).resolve_left fun hwR1 => by
            have h2 : 2 ≤ R₁.card := (card_pair hwz) ▸ card_le_card (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact hwR1; exact hzR1); omega
          have hu_in : x ∉ univ.image w ∨ y ∉ univ.image w ∨ pw ∉ univ.image w := by
            obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (K4 ∩ U2u).card)
            have huK := (mem_inter.mp hu).1; have hunw := (mem_sdiff.mp (mem_inter.mp hu).2).2
            simp only [K4, mem_insert, mem_singleton] at huK
            rcases huK with rfl|rfl|rfl|rfl; exact Or.inr (Or.inr hunw); exact Or.inl hunw; exact Or.inr (Or.inl hunw); exact absurd (hR1_sub hzR1) hunw
          exact kill_caseA_10_1_5_zR1 hsize hlin hcov hmax hv₀ hsupp11 hm10_eq hc hpair hw_inj hw_av hR1_sub hN hstar hdeg6 hmin
            hwB hxB hyB hzB hwx hwy hwz hxy hxz hyz hxR2 hyR2 hwR2 hzR1 hEwx hExy hEyz hnot_xz hnot_yw hr1_1 hr2_5 hu2u_1 hu_in
        · have hzR2 : z ∈ R₂ := (mem_union.mp (hB_sub hzB)).resolve_left hzR1
          have hwR1 : pw ∈ R₁ := by
            obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (K4 ∩ R₁).card)
            have huK := (mem_inter.mp hu).1; have huR1 := (mem_inter.mp hu).2
            simp only [K4, mem_insert, mem_singleton] at huK
            rcases huK with rfl|rfl|rfl|rfl; exact huR1
            · exact absurd hxR2 (disjoint_left.mp hR12_disj huR1)
            · exact absurd hyR2 (disjoint_left.mp hR12_disj huR1)
            · exact absurd huR1 hzR1
          have hu_in : y ∉ univ.image w ∨ x ∉ univ.image w ∨ z ∉ univ.image w := by
            obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (K4 ∩ U2u).card)
            have huK := (mem_inter.mp hu).1; have hunw := (mem_sdiff.mp (mem_inter.mp hu).2).2
            simp only [K4, mem_insert, mem_singleton] at huK
            rcases huK with rfl|rfl|rfl|rfl; exact absurd (hR1_sub hwR1) hunw; exact Or.inr (Or.inl hunw); exact Or.inl hunw; exact Or.inr (Or.inr hunw)
          exact kill_caseA_10_1_5_zR1 hsize hlin hcov hmax hv₀ hsupp11 hm10_eq hc hpair hw_inj hw_av hR1_sub hN hstar hdeg6 hmin
            hzB hyB hxB hwB hyz.symm hxz.symm hwz.symm hxy.symm hwy.symm hwx.symm hyR2 hxR2 hzR2 hwR1
            (by rw [pair_comm]; exact hEyz) (by rw [pair_comm]; exact hExy) (by rw [pair_comm]; exact hEwx)
            hnot_yw hnot_xz hr1_1 hr2_5 hu2u_1 hu_in
      · -- Otherwise (|K4 ∩ R₁| = 0 ∨ |K4 ∩ U2u| = 0): RHS ≤ 5 AND at least one side is le2 and the other is le3 ⇒ LHS ≥ 6!
        have hRHS_le5 : ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 5 := by
          have hkr_le : (K4 ∩ R₁).card ≤ 1 := (card_le_card inter_subset_right).trans (by omega)
          have hku_le : (K4 ∩ U2u).card ≤ 1 := (card_le_card inter_subset_right).trans (by omega)
          omega
        -- One of {x, z}, {y, pw} is (U2c, U2c) and the other is le3!
        have hK4_u2c_ge3 : 3 ≤ (K4 ∩ U2c).card := by
          have hkr_le : (K4 ∩ R₁).card ≤ 1 := (card_le_card inter_subset_right).trans (by omega)
          have hku_le : (K4 ∩ U2u).card ≤ 1 := (card_le_card inter_subset_right).trans (by omega)
          omega
        have hnot_both_bad : ¬ ((x ∉ U2c ∨ z ∉ U2c) ∧ (y ∉ U2c ∨ pw ∉ U2c)) := by
          rintro ⟨h1, h2⟩
          obtain ⟨a, haK, hanC⟩ : ∃ a ∈ ({x, z} : Block), a ∉ U2c := by rcases h1 with h|h; exact ⟨x, by simp, h⟩; exact ⟨z, by simp, h⟩
          obtain ⟨b, hbK, hbnC⟩ : ∃ b ∈ ({y, pw} : Block), b ∉ U2c := by rcases h2 with h|h; exact ⟨y, by simp, h⟩; exact ⟨pw, by simp, h⟩
          have hab : a ≠ b := by simp only [mem_insert, mem_singleton] at haK hbK; rcases haK with rfl|rfl <;> rcases hbK with rfl|rfl; exact hxy; exact hwx.symm; exact hyz.symm; exact hwz.symm
          have h2le : 2 ≤ (K4 \ U2c).card := (card_pair hab) ▸ card_le_card (fun v hv => by
            simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
            · exact mem_sdiff.mpr ⟨by simp only [K4, mem_insert, mem_singleton] at haK ⊢; rcases haK with rfl|rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)), hanC⟩
            · exact mem_sdiff.mpr ⟨by simp only [K4, mem_insert, mem_singleton] at hbK ⊢; rcases hbK with rfl|rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl, hbnC⟩)
          have := card_sdiff_add_card_inter K4 U2c; omega
        obtain ⟨k, hk⟩ := hSx_div
        have hS10 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
        by_cases hxzC : x ∈ U2c ∧ z ∈ U2c
        · have hpx := hside_le2 x z hxz hxB hzB hxzC.1 hxzC.2 hnot_xz hFz_sub
          have hpy : (∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 15 → 2 ≤ ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card) ∧
              (∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 12 → 4 ≤ ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card) := by
            by_cases hywC : y ∈ U2c ∧ pw ∈ U2c
            · have h := hside_le2 y pw hwy.symm hyB hwB hywC.1 hywC.2 hnot_yw hFw_sub
              exact ⟨fun h15 => by have := h.2.1 h15; omega, fun h12 => by have := h.2.2.1 h12; omega⟩
            · have htype : (y ∈ U2c ∧ pw ∈ R₁) ∨ (y ∈ U2c ∧ pw ∈ U2u) ∨ (y ∈ U2u ∧ pw ∈ U2c) := by
                by_cases hyC : y ∈ U2c
                · have hwnC : pw ∉ U2c := fun h => hywC ⟨hyC, h⟩
                  rcases mem_union.mp (hB_sub hwB) with h1 | h2
                  · exact Or.inl ⟨hyC, h1⟩
                  · exact Or.inr (Or.inl ⟨hyC, mem_sdiff.mpr ⟨h2, fun hw => hwnC (mem_inter.mpr ⟨h2, hw⟩)⟩⟩)
                · have hyU : y ∈ U2u := mem_sdiff.mpr ⟨hyR2, fun hw => hyC (mem_inter.mpr ⟨hyR2, hw⟩)⟩
                  have hwC : pw ∈ U2c := by
                    by_contra hwnC
                    have h2le : 2 ≤ (K4 \ U2c).card := (card_pair hwy) ▸ card_le_card (fun v hv => by
                      simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
                      · exact mem_sdiff.mpr ⟨by simp [K4], hwnC⟩
                      · exact mem_sdiff.mpr ⟨by simp [K4], hyC⟩)
                    have := card_sdiff_add_card_inter K4 U2c; omega
                  exact Or.inr (Or.inr ⟨hyU, hwC⟩)
              have h := hside_le3 y pw hwy.symm hyB hwB hyR2 hnot_yw hFw_sub htype
              exact ⟨h.1, h.2.1⟩
          rcases hS10 with h18 | h15 | h12
          · have := hpx.1 h18; have := hpy.2 (by omega); omega
          · have := hpx.2.1 h15; have := hpy.1 (by omega); omega
          · have := hpx.2.2.1 h12; omega
        · have hywC : y ∈ U2c ∧ pw ∈ U2c := by
            by_contra h; exact hnot_both_bad ⟨not_and_or.mp hxzC, not_and_or.mp h⟩
          have hpy := hside_le2 y pw hwy.symm hyB hwB hywC.1 hywC.2 hnot_yw hFw_sub
          have htype : (x ∈ U2c ∧ z ∈ R₁) ∨ (x ∈ U2c ∧ z ∈ U2u) ∨ (x ∈ U2u ∧ z ∈ U2c) := by
            by_cases hxC : x ∈ U2c
            · have hznC : z ∉ U2c := fun h => hxzC ⟨hxC, h⟩
              rcases mem_union.mp (hB_sub hzB) with h1 | h2
              · exact Or.inl ⟨hxC, h1⟩
              · exact Or.inr (Or.inl ⟨hxC, mem_sdiff.mpr ⟨h2, fun hw => hznC (mem_inter.mpr ⟨h2, hw⟩)⟩⟩)
            · have hxU : x ∈ U2u := mem_sdiff.mpr ⟨hxR2, fun hw => hxC (mem_inter.mpr ⟨hxR2, hw⟩)⟩
              have hzC : z ∈ U2c := by
                by_contra hznC
                have h2le : 2 ≤ (K4 \ U2c).card := (card_pair hxz) ▸ card_le_card (fun v hv => by
                  simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
                  · exact mem_sdiff.mpr ⟨by simp [K4], hxC⟩
                  · exact mem_sdiff.mpr ⟨by simp [K4], hznC⟩)
                have := card_sdiff_add_card_inter K4 U2c; omega
              exact Or.inr (Or.inr ⟨hxU, hzC⟩)
          have hpx := hside_le3 x z hxz hxB hzB hxR2 hnot_xz hFz_sub htype
          rcases hS10 with h18 | h15 | h12
          · have := hpy.2.2.1 (by omega); omega
          · have := hpx.1 h15; have := hpy.2.1 (by omega); omega
          · have := hpx.2.1 h12; have := hpy.1 (by omega); omega
  · -- R₁.card = 0!
    have hR1_empty : R₁ = ∅ := card_eq_zero.mp hr1_0
    have hzR2 : z ∈ R₂ := (mem_union.mp (hB_sub hzB)).resolve_left (fun h => by change z ∈ R₁ at h; rw [hR1_empty] at h; exact notMem_empty _ h)
    have hwR2 : pw ∈ R₂ := (mem_union.mp (hB_sub hwB)).resolve_left (fun h => by change pw ∈ R₁ at h; rw [hR1_empty] at h; exact notMem_empty _ h)
    have hr2_le7 := (hrb.2.2.2.2 hr1_0).1
    have hU2u_le2 : U2u.card ≤ 2 := by split_ifs at hU2u_bound <;> omega
    by_cases hm11' : (TSet L).card = 11
    · have hr2_le6 := (hrb.2.2.2.2 hr1_0).2 hm11'
      by_cases hr2_6 : R₂.card = 6
      · -- (11, 0, 6): maxTp = 1, |U2u| ≤ 1 ⇒ ≥ 3 of K4 in U2c ⇒ both {x, z} and {y, pw} hit U2c ⇒ |TPSet| ≥ 2 > 1!
        rw [hm11', hr1_0, hr2_6] at htp
        have hU2u_le1 : U2u.card ≤ 1 := by rw [if_neg (by omega)] at hU2u_bound; omega
        have hxz_c : x ∈ U2c ∨ z ∈ U2c := by
          by_contra hno; push Not at hno
          have h2 : 2 ≤ U2u.card := (card_pair hxz) ▸ card_le_card (fun v hv => by
            simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
            · exact mem_sdiff.mpr ⟨hxR2, fun hw => hno.1 (mem_inter.mpr ⟨hxR2, hw⟩)⟩
            · exact mem_sdiff.mpr ⟨hzR2, fun hw => hno.2 (mem_inter.mpr ⟨hzR2, hw⟩)⟩); omega
        have hyw_c : y ∈ U2c ∨ pw ∈ U2c := by
          by_contra hno; push Not at hno
          have h2 : 2 ≤ U2u.card := (card_pair hwy.symm) ▸ card_le_card (fun v hv => by
            simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
            · exact mem_sdiff.mpr ⟨hyR2, fun hw => hno.1 (mem_inter.mpr ⟨hyR2, hw⟩)⟩
            · exact mem_sdiff.mpr ⟨hwR2, fun hw => hno.2 (mem_inter.mpr ⟨hwR2, hw⟩)⟩); omega
        have := hTP_ge2 hxz_c hyw_c; omega
      · -- (11, 0, 4) or (11, 0, 5): U2u = ∅, RHS ≤ 1, both sides le2 ⇒ LHS ≥ 6 > 1!
        have hU2u_0 : U2u.card = 0 := by rw [if_pos (by omega)] at hU2u_bound; omega
        have hR2_eq_U2c : R₂ = U2c := (eq_of_subset_of_card_le (inter_subset_left : U2c ⊆ R₂) (by change R₂.card ≤ U2c.card; have := hR2_s; omega)).symm
        have hpx := hside_le2 x z hxz hxB hzB (hR2_eq_U2c ▸ hxR2) (hR2_eq_U2c ▸ hzR2) hnot_xz hFz_sub
        have hpy := hside_le2 y pw hwy.symm hyB hwB (hR2_eq_U2c ▸ hyR2) (hR2_eq_U2c ▸ hwR2) hnot_yw hFw_sub
        obtain ⟨k, hk⟩ := hSx_div
        have hS11 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 := by omega
        rcases hS11 with h18 | h15
        · have := hpx.1 h18; have := hpy.2.1 (by omega); omega
        · have := hpx.2.1 h15; have := hpy.1 (by omega); omega
    · -- m = 10, R₁.card = 0, 4 ≤ R₂.card ≤ 7!
      have hm10_eq : (TSet L).card = 10 := by omega
      by_cases hku2 : (K4 ∩ U2u).card = 2
      · have hu2u_2 : U2u.card = 2 := by
          have : (K4 ∩ U2u).card ≤ U2u.card := card_le_card inter_subset_right; omega
        have hr2_7 : R₂.card = 7 := by split_ifs at hU2u_bound <;> omega
        exact kill_caseA_10_0_7_u2u2 hsize hlin hcov hmax hv₀ hsupp11 hm10_eq hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          hwB hxB hyB hzB hwx hwy hwz hxy hxz hyz hxR2 hyR2 hzR2 hwR2 hEwx hExy hEyz hnot_xz hnot_yw hr1_0 hr2_7 hu2u_2 hku2
      · -- |K4 ∩ U2u| ≤ 1 ⇒ RHS ≤ 5 AND at least 3 of K4 are in U2c ⇒ one side le2, other le3 ⇒ LHS ≥ 6!
        have hku_le1 : (K4 ∩ U2u).card ≤ 1 := by
          have : (K4 ∩ U2u).card ≤ U2u.card := card_le_card inter_subset_right; omega
        have hKR1 : (K4 ∩ R₁).card = 0 := by rw [hR1_empty, inter_empty, card_empty]
        have hR1m : (R₁ \ K4).card = 0 := by rw [hR1_empty, empty_sdiff, card_empty]
        have hRHS_le5 : ∑ γ : Fin 6, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card ≤ 5 := by omega
        have hK4_u2c_ge3 : 3 ≤ (K4 ∩ U2c).card := by omega
        have hnot_both_bad : ¬ ((x ∉ U2c ∨ z ∉ U2c) ∧ (y ∉ U2c ∨ pw ∉ U2c)) := by
          rintro ⟨h1, h2⟩
          obtain ⟨a, haK, hanC⟩ : ∃ a ∈ ({x, z} : Block), a ∉ U2c := by rcases h1 with h|h; exact ⟨x, by simp, h⟩; exact ⟨z, by simp, h⟩
          obtain ⟨b, hbK, hbnC⟩ : ∃ b ∈ ({y, pw} : Block), b ∉ U2c := by rcases h2 with h|h; exact ⟨y, by simp, h⟩; exact ⟨pw, by simp, h⟩
          have hab : a ≠ b := by simp only [mem_insert, mem_singleton] at haK hbK; rcases haK with rfl|rfl <;> rcases hbK with rfl|rfl; exact hxy; exact hwx.symm; exact hyz.symm; exact hwz.symm
          have h2le : 2 ≤ (K4 \ U2c).card := (card_pair hab) ▸ card_le_card (fun v hv => by
            simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl
            · exact mem_sdiff.mpr ⟨by simp only [K4, mem_insert, mem_singleton] at haK ⊢; rcases haK with rfl|rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)), hanC⟩
            · exact mem_sdiff.mpr ⟨by simp only [K4, mem_insert, mem_singleton] at hbK ⊢; rcases hbK with rfl|rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl, hbnC⟩)
          have := card_sdiff_add_card_inter K4 U2c; omega
        obtain ⟨k, hk⟩ := hSx_div
        have hS10 : ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 18 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 15 ∨ ∑ γ ∈ FreeN v₀ c w N x, (SCol6 c γ).card = 12 := by omega
        by_cases hxzC : x ∈ U2c ∧ z ∈ U2c
        · have hpx := hside_le2 x z hxz hxB hzB hxzC.1 hxzC.2 hnot_xz hFz_sub
          have hpy : (∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 15 → 2 ≤ ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card) ∧
              (∑ γ ∈ FreeN v₀ c w N y, (SCol6 c γ).card = 12 → 4 ≤ ∑ γ ∈ FreeN v₀ c w N y, (H5Set L v₀ w N ∩ MVerts v₀ w N γ).card) := by
            by_cases hywC : y ∈ U2c ∧ pw ∈ U2c
            · have h := hside_le2 y pw hwy.symm hyB hwB hywC.1 hywC.2 hnot_yw hFw_sub
              exact ⟨fun h15 => by have := h.2.1 h15; omega, fun h12 => by have := h.2.2.1 h12; omega⟩
            · have htype : (y ∈ U2c ∧ pw ∈ U2u) ∨ (y ∈ U2u ∧ pw ∈ U2c) := by
                by_cases hyC : y ∈ U2c
                · exact Or.inl ⟨hyC, mem_sdiff.mpr ⟨hwR2, fun hw => hywC ⟨hyC, mem_inter.mpr ⟨hwR2, hw⟩⟩⟩⟩
                · have hyU : y ∈ U2u := mem_sdiff.mpr ⟨hyR2, fun hw => hyC (mem_inter.mpr ⟨hyR2, hw⟩)⟩
                  have hwC : pw ∈ U2c := by
                    by_contra hwnC
                    have h2le : 2 ≤ (K4 \ U2c).card := (card_pair hwy) ▸ card_le_card (fun v hv => by
                      simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact mem_sdiff.mpr ⟨by simp [K4], hwnC⟩; exact mem_sdiff.mpr ⟨by simp [K4], hyC⟩)
                    have := card_sdiff_add_card_inter K4 U2c; omega
                  exact Or.inr ⟨hyU, hwC⟩
              have h := hside_le3 y pw hwy.symm hyB hwB hyR2 hnot_yw hFw_sub (Or.inr htype)
              exact ⟨h.1, h.2.1⟩
          rcases hS10 with h18 | h15 | h12
          · have := hpx.1 h18; have := hpy.2 (by omega); omega
          · have := hpx.2.1 h15; have := hpy.1 (by omega); omega
          · have := hpx.2.2.1 h12; omega
        · have hywC : y ∈ U2c ∧ pw ∈ U2c := by
            by_contra h; exact hnot_both_bad ⟨not_and_or.mp hxzC, not_and_or.mp h⟩
          have hpy := hside_le2 y pw hwy.symm hyB hwB hywC.1 hywC.2 hnot_yw hFw_sub
          have htype : (x ∈ U2c ∧ z ∈ U2u) ∨ (x ∈ U2u ∧ z ∈ U2c) := by
            by_cases hxC : x ∈ U2c
            · exact Or.inl ⟨hxC, mem_sdiff.mpr ⟨hzR2, fun hw => hxzC ⟨hxC, mem_inter.mpr ⟨hzR2, hw⟩⟩⟩⟩
            · have hxU : x ∈ U2u := mem_sdiff.mpr ⟨hxR2, fun hw => hxC (mem_inter.mpr ⟨hxR2, hw⟩)⟩
              have hzC : z ∈ U2c := by
                by_contra hznC
                have h2le : 2 ≤ (K4 \ U2c).card := (card_pair hxz) ▸ card_le_card (fun v hv => by
                  simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl; exact mem_sdiff.mpr ⟨by simp [K4], hxC⟩; exact mem_sdiff.mpr ⟨by simp [K4], hznC⟩)
                have := card_sdiff_add_card_inter K4 U2c; omega
              exact Or.inr ⟨hxU, hzC⟩
          have hpx := hside_le3 x z hxz hxB hzB hxR2 hnot_xz hFz_sub (Or.inr htype)
          rcases hS10 with h18 | h15 | h12
          · have := hpy.2.2.1 (by omega); omega
          · have := hpx.1 h15; have := hpy.2.1 (by omega); omega
          · have := hpx.2.1 h12; have := hpy.1 (by omega); omega

-- 5. MAIN THEOREM FOR PART 3: paired6_colorable!
private theorem paired6_colorable {L : Space} {v₀ : Point}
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
            ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card)
    (hfeas : ∃ N : Fin 6 → Space, Compatible L c N ∧
      (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧ ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6) :
    Colorable L := by
  -- Minimize (BSet L N).card over feasible N via Nat.find!
  have hex_k : ∃ k : ℕ, ∃ N : Fin 6 → Space, Compatible L c N ∧
      (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧ (∀ v : Point, deg (ERem L N) v ≤ 6) ∧
      (BSet L N).card = k := by
    obtain ⟨N0, hN0c, hN0s, hN0d⟩ := hfeas
    exact ⟨(BSet L N0).card, N0, hN0c, hN0s, hN0d, rfl⟩
  classical
  obtain ⟨N, hN, hstar, hdeg6, hBmin⟩ := Nat.find_spec hex_k
  have hmin : ∀ N' : Fin 6 → Space, Compatible L c N' → (∀ γ, ({v₀, w γ} : Block) ∈ N' γ) →
      (∀ v : Point, deg (ERem L N') v ≤ 6) → (BSet L N).card ≤ (BSet L N').card := fun N' h1 h2 h3 => by
    rw [hBmin]; exact Nat.find_min' hex_k ⟨N', h1, h2, h3, rfl⟩
  refine color_of_simple_seed hsize (k := 6) (by decide) hc hN hdeg6 ?_
  -- Prove hforest by contradiction using shortest_cycle_of_not_forest!
  by_contra hnot_forest
  let adj : Point → Point → Prop := fun x y => x ≠ y ∧ ({x, y} : Block) ∈ ERem L N
  have hsym : ∀ x y, adj x y → adj y x := fun x y ⟨hne, he⟩ => ⟨hne.symm, by rw [pair_comm]; exact he⟩
  have hirr : ∀ x, ¬ adj x x := fun x ⟨hne, _⟩ => hne rfl
  have hnot_f' : ¬ ∀ K ⊆ BSet L N, K.Nonempty → ∃ x ∈ K, (K.filter fun y => adj x y).card ≤ 1 := by
    intro hf; apply hnot_forest; intro K hKB hKne
    obtain ⟨x, hxK, hx1⟩ := hf K hKB hKne
    refine ⟨x, hxK, ?_⟩
    have hbij : ((ERem L N).filter fun e => x ∈ e ∧ e ⊆ K) = (K.filter fun y => adj x y).image fun y => ({x, y} : Block) := by
      ext e; simp only [adj, mem_filter, mem_image]
      constructor
      · rintro ⟨heE, hxe, heK⟩
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxe, he2])
        have hym : y ∈ e.erase x := hy_eq ▸ mem_singleton_self _
        have hyx := (mem_erase.mp hym).1; have hye := (mem_erase.mp hym).2
        have he_eq : e = {x, y} := (eq_of_subset_of_card_le
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl; exact hxe; exact hye)
          (by rw [he2, card_pair hyx.symm])).symm
        exact ⟨y, ⟨heK hye, hyx.symm, he_eq ▸ heE⟩, he_eq.symm⟩
      · rintro ⟨y, ⟨hyK, hxy, hE⟩, rfl⟩
        exact ⟨hE, mem_insert_self _ _, fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl|rfl; exact hxK; exact hyK⟩
    change ((ERem L N).filter fun e => x ∈ e ∧ e ⊆ K).card ≤ 1
    rw [hbij]; exact (card_image_le).trans hx1
  rcases shortest_cycle_of_not_forest hsym hirr hnot_f' with
      ⟨x, hxB, y, hyB, z, hzB, hxy, hxz, hyz, h1, h2, h3⟩ |
      ⟨Len, hLen4, f, hf_inj, hfB, hf_adj, hf_ind⟩
  · exact kill_triangle hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
      hxB hyB hzB hxy hxz hyz h1.2 h2.2 h3.2
  · let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    obtain ⟨hB_sub, _, _, _⟩ := BSet_and_H5_props hsize hlin hcov hmax hsupp11 hc hw_inj hw_av hR1_sub hN hstar
    have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
    change R₁.card ≤ 3 ∧ (R₁.card = 3 → R₂.card ≤ 1) ∧
      (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
      (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
      (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) at hrb
    have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    by_cases hadj_R2 : ∃ i : Fin Len, f i ∈ R₂ ∧ f ⟨(i.1 + 1) % Len, Nat.mod_lt _ (by omega)⟩ ∈ R₂
    · -- Case A: adjacent x, y ∈ R₂!
      obtain ⟨i, hiR2, hi1R2⟩ := hadj_R2
      let i0 : Fin Len := ⟨(i.1 + Len - 1) % Len, Nat.mod_lt _ (by omega)⟩
      let i1 : Fin Len := i
      let i2 : Fin Len := ⟨(i.1 + 1) % Len, Nat.mod_lt _ (by omega)⟩
      let i3 : Fin Len := ⟨(i.1 + 2) % Len, Nat.mod_lt _ (by omega)⟩
      have hi0_val : i0.1 = if i.1 = 0 then Len - 1 else i.1 - 1 := by
        dsimp only [i0]; split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · have heq : i.1 + Len - 1 = (i.1 - 1) + Len := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hi2_val : i2.1 = if i.1 + 1 < Len then i.1 + 1 else 0 := by
        dsimp only [i2]; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq : i.1 + 1 = Len := by omega
          rw [heq, Nat.mod_self]
      have hi3_val : i3.1 = if i.1 + 2 < Len then i.1 + 2 else i.1 + 2 - Len := by
        dsimp only [i3]; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hi_lt := i.2
          have heq : i.1 + 2 = (i.1 + 2 - Len) + Len := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hi0_next : (i0.1 + 1) % Len = i1.1 := by
        dsimp only [i0, i1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i.1 + Len - 1 + 1 = i.1 + Len := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hi2_next : (i2.1 + 1) % Len = i3.1 := by
        dsimp only [i2, i3]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hidx_ne : i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hval := congrArg Fin.val h <;> (try dsimp only [i1] at hval) <;>
          (try rw [hi0_val] at hval) <;> (try rw [hi2_val] at hval) <;> (try rw [hi3_val] at hval) <;>
          split_ifs at hval <;> omega
      have hEwx : ({f i0, f i1} : Block) ∈ ERem L N := by
        have h := (hf_adj i0).2; have heq : (⟨(i0.1 + 1) % Len, Nat.mod_lt _ (by omega)⟩ : Fin Len) = i1 := Fin.ext hi0_next
        rw [heq] at h; exact h
      have hExy : ({f i1, f i2} : Block) ∈ ERem L N := (hf_adj i1).2
      have hEyz : ({f i2, f i3} : Block) ∈ ERem L N := by
        have h := (hf_adj i2).2; have heq : (⟨(i2.1 + 1) % Len, Nat.mod_lt _ (by omega)⟩ : Fin Len) = i3 := Fin.ext hi2_next
        rw [heq] at h; exact h
      have hnot_xz : ({f i1, f i3} : Block) ∉ ERem L N := fun hE => by
        rcases hf_ind i1 i3 ⟨fun h => hidx_ne.2.2.2.2.1 (hf_inj h), hE⟩ with h | h
        · have h1 : (i1.1 + 1) % Len = i2.1 := rfl
          exact hidx_ne.2.2.2.2.2 (Fin.ext (h1.symm.trans h.symm))
        · have h1 : (i3.1 + 1) % Len = (i.1 + 3) % Len := by dsimp only [i3]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1] at h; dsimp only [i1] at h
          by_cases hlt : i.1 + 3 < Len
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have hi_lt := i.2
            have heq : i.1 + 3 = (i.1 + 3 - Len) + Len := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      have hnot_yw : ({f i2, f i0} : Block) ∉ ERem L N := fun hE => by
        rcases hf_ind i2 i0 ⟨fun h => hidx_ne.2.1 (hf_inj h).symm, hE⟩ with h | h
        · rw [hi2_next] at h; exact hidx_ne.2.2.1 (Fin.ext h)
        · rw [hi0_next] at h; exact hidx_ne.2.2.2.1 (Fin.ext h.symm)
      have hL4_wz : (R₁ ∪ R₂).card = 4 → ({f i0, f i3} : Block) ∈ ERem L N := fun h4 => by
        have hLen_le4 : Len ≤ 4 := by
          have := card_le_card (show univ.image f ⊆ R₁ ∪ R₂ from fun v hv => by obtain ⟨k, _, rfl⟩ := mem_image.mp hv; exact hB_sub (hfB k))
          rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin, h4] at this; exact this
        have hLen_eq4 : Len = 4 := by omega
        have hi3_next : (i3.1 + 1) % Len = i0.1 := by
          rw [hi3_val, hi0_val]
          have hi_lt : i.1 < Len := i.2
          generalize i.1 = k at hi_lt ⊢
          rw [hLen_eq4]; split_ifs <;> omega
        have h := (hf_adj i3).2; have heq : (⟨(i3.1 + 1) % Len, Nat.mod_lt _ (by omega)⟩ : Fin Len) = i0 := Fin.ext hi3_next
        rw [heq, pair_comm] at h; exact h
      exact kill_case_A hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
        (hfB i0) (hfB i1) (hfB i2) (hfB i3)
        (fun h => hidx_ne.1 (hf_inj h)) (fun h => hidx_ne.2.1 (hf_inj h)) (fun h => hidx_ne.2.2.1 (hf_inj h))
        (fun h => hidx_ne.2.2.2.1 (hf_inj h)) (fun h => hidx_ne.2.2.2.2.1 (hf_inj h)) (fun h => hidx_ne.2.2.2.2.2 (hf_inj h))
        hiR2 hi1R2 hEwx hExy hEyz hnot_xz hnot_yw hL4_wz
    · -- No two adjacent vertices of f are in R₂! Show Len = 4, then dispatch to kill_case_B1 or kill_case_B2!
      push Not at hadj_R2
      let I1 := univ.filter fun i : Fin Len => f i ∈ R₁
      let I2 := univ.filter fun i : Fin Len => f i ∈ R₂
      have hI1_le : I1.card ≤ R₁.card := by
        have hsub : I1.image f ⊆ R₁ := fun v hv => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hv; exact (mem_filter.mp hi).2
        rw [← card_image_of_injective I1 hf_inj]; exact card_le_card hsub
      have hI2_le_I1 : I2.card ≤ I1.card := by
        let nxt : Fin Len → Fin Len := fun i => ⟨(i.1 + 1) % Len, Nat.mod_lt _ (by omega)⟩
        have hnxt_inj : Function.Injective nxt := fun a b heq => by
          have hv := congrArg Fin.val heq; dsimp only [nxt] at hv
          have ha : (a.1 + 1) % Len = if a.1 + 1 < Len then a.1 + 1 else 0 := by
            split_ifs with h; exact Nat.mod_eq_of_lt h; rw [show a.1 + 1 = Len by omega, Nat.mod_self]
          have hb : (b.1 + 1) % Len = if b.1 + 1 < Len then b.1 + 1 else 0 := by
            split_ifs with h; exact Nat.mod_eq_of_lt h; rw [show b.1 + 1 = Len by omega, Nat.mod_self]
          rw [ha, hb] at hv; split_ifs at hv <;> exact Fin.ext (by omega)
        have hsub : I2.image nxt ⊆ I1 := fun j hj => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
          exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp (hB_sub (hfB (nxt i)))).resolve_right (hadj_R2 i (mem_filter.mp hi).2)⟩
        rw [← card_image_of_injective I2 hnxt_inj]; exact card_le_card hsub
      have hI12_eq : I1.card + I2.card = Len := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin Len))) (p := fun i => f i ∈ R₁)
        have h2 : univ.filter (fun i : Fin Len => f i ∉ R₁) = I2 := by
          ext i; simp only [I2, mem_filter, mem_univ, true_and]
          exact ⟨fun hn => (mem_union.mp (hB_sub (hfB i))).resolve_left hn, fun h2 => disjoint_right.mp hR12_disj h2⟩
        rw [h2, card_univ, Fintype.card_fin] at h1; exact h1
      have hLen_eq4 : Len = 4 := by
        have hLen_le_R12 : Len ≤ R₁.card + R₂.card := by
          have hsub : univ.image f ⊆ R₁ ∪ R₂ := fun v hv => by obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hB_sub (hfB i)
          have h := card_le_card hsub; rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin, card_union_of_disjoint hR12_disj] at h; exact h
        by_cases h3 : R₁.card = 3
        · have := hrb.2.1 h3; omega
        · have := hrb.1; omega
      subst hLen_eq4
      let p0 := f 0; let p1 := f 1; let p2 := f 2; let p3 := f 3
      have hne01 : p0 ≠ p1 := fun h => by have := hf_inj h; revert this; decide
      have hne02 : p0 ≠ p2 := fun h => by have := hf_inj h; revert this; decide
      have hne03 : p0 ≠ p3 := fun h => by have := hf_inj h; revert this; decide
      have hne12 : p1 ≠ p2 := fun h => by have := hf_inj h; revert this; decide
      have hne13 : p1 ≠ p3 := fun h => by have := hf_inj h; revert this; decide
      have hne23 : p2 ≠ p3 := fun h => by have := hf_inj h; revert this; decide
      have hE01 : ({p0, p1} : Block) ∈ ERem L N := (hf_adj 0).2
      have hE12 : ({p1, p2} : Block) ∈ ERem L N := (hf_adj 1).2
      have hE23 : ({p2, p3} : Block) ∈ ERem L N := (hf_adj 2).2
      have hE30 : ({p3, p0} : Block) ∈ ERem L N := (hf_adj 3).2
      have hnot02 : ({p0, p2} : Block) ∉ ERem L N := fun hE => by
        rcases hf_ind 0 2 ⟨hne02, hE⟩ with h | h <;> revert h <;> decide
      have hnot13 : ({p1, p3} : Block) ∉ ERem L N := fun hE => by
        rcases hf_ind 1 3 ⟨hne13, hE⟩ with h | h <;> revert h <;> decide
      have h0_12 : p0 ∈ R₁ ∨ p0 ∈ R₂ := mem_union.mp (hB_sub (hfB 0))
      have h1_12 : p1 ∈ R₁ ∨ p1 ∈ R₂ := mem_union.mp (hB_sub (hfB 1))
      have h2_12 : p2 ∈ R₁ ∨ p2 ∈ R₂ := mem_union.mp (hB_sub (hfB 2))
      have h3_12 : p3 ∈ R₁ ∨ p3 ∈ R₂ := mem_union.mp (hB_sub (hfB 3))
      rcases h0_12 with h0 | h0 <;> rcases h1_12 with h1 | h1 <;> rcases h2_12 with h2 | h2 <;> rcases h3_12 with h3 | h3
      · -- All 4 in R₁: contradicts R₁.card ≤ 3!
        have h4 : 4 ≤ R₁.card := by
          have : ({p0, p1, p2, p3} : Block).card ≤ R₁.card := card_le_card (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl|rfl|rfl|rfl; exact h0; exact h1; exact h2; exact h3)
          rw [card_insert_of_notMem (by simp [hne01, hne02, hne03]), card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23] at this; exact this
        have := hrb.1; omega
      · exact kill_case_B1 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          (hfB 0) (hfB 1) (hfB 2) (hfB 3) hne01 hne02 hne03 hne12 hne13 hne23 h0 h1 h2 h3 hE01 hE12 hE23 hE30 hnot02 hnot13
      · exact kill_case_B1 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          (hfB 3) (hfB 0) (hfB 1) (hfB 2) hne03.symm hne13.symm hne23.symm hne01 hne02 hne12 h3 h0 h1 h2 hE30 hE01 hE12 hE23 (by rw [pair_comm]; exact hnot13) hnot02
      · exact hadj_R2 2 h2 h3
      · exact kill_case_B1 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          (hfB 2) (hfB 3) (hfB 0) (hfB 1) hne23 hne02.symm hne12.symm hne03.symm hne13.symm hne01 h2 h3 h0 h1 hE23 hE30 hE01 hE12 (by rw [pair_comm]; exact hnot02) (by rw [pair_comm]; exact hnot13)
      · exact kill_case_B2 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          (hfB 0) (hfB 1) (hfB 2) (hfB 3) hne01 hne02 hne03 hne12 hne13 hne23 h0 h2 h1 h3 hE01 hE12 hE23 hE30 hnot02 hnot13
      · exact hadj_R2 1 h1 h2
      · exact hadj_R2 1 h1 h2
      · exact kill_case_B1 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          (hfB 1) (hfB 2) (hfB 3) (hfB 0) hne12 hne13 hne01.symm hne23 hne02.symm hne03.symm h1 h2 h3 h0 hE12 hE23 hE30 hE01 hnot13 (by rw [pair_comm]; exact hnot02)
      · exact hadj_R2 3 h3 h0
      · exact kill_case_B2 hsize hlin hcov hmax hv₀ hsupp11 hm10 hm11 hc hpair hw_inj hw_av hR1_sub hU2_bound hN hstar hdeg6 hmin
          (hfB 1) (hfB 2) (hfB 3) (hfB 0) hne12 hne13 hne01.symm hne23 hne02.symm hne03.symm h1 h3 h2 h0 hE12 hE23 hE30 hE01 hnot13 (by rw [pair_comm]; exact hnot02)
      · exact hadj_R2 2 h2 h3
      · exact hadj_R2 0 h0 h1
      · exact hadj_R2 0 h0 h1
      · exact hadj_R2 0 h0 h1
      · exact hadj_R2 0 h0 h1


end E19H2H4H2H2

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro L v₀ hbase c hc hpair w hw_inj hw_av hR1_sub hU2_bound hfeas
  exact E19H2H4H2H2.paired6_colorable (BaseHyp.size hbase) (BaseHyp.linear hbase) (BaseHyp.covers hbase)
    (BaseHyp.maxSize hbase) (BaseHyp.cone hbase) (BaseHyp.supp11 hbase)
    (BaseHyp.m_ge10 hbase) (BaseHyp.m_le11 hbase) hc hpair hw_inj hw_av hR1_sub hU2_bound hfeas
