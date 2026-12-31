import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-! Vizing's Adjacency Lemma, Konig's 5-edge-coloring theorem for bipartite graphs on Fin 12,
    magic2 / magic3 coloring extensions, and overfull-11 criticality elimination. -/

open private V B S PairDegree nb from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private IsSimpleGraph FiveEdgeColorable FiveCritical HasBipS5 edgeBlock graphOfEdges overfull54 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

namespace E19H3VAL
open Finset E19H4Absorb7Pd9 E19H3Root
open scoped Classical
noncomputable section

-- ============================================================
-- Section 1: Kempe Chains and Two-Color Swap on Fin 12
-- ============================================================

private def Proper5 (H : S) (col : B → Fin 5) : Prop :=
  ∀ e1 ∈ H, ∀ e2 ∈ H, e1 ≠ e2 → (e1 ∩ e2).Nonempty → col e1 ≠ col e2

private def Missing (H : S) (col : B → Fin 5) (x : V) (c : Fin 5) : Prop :=
  ∀ e ∈ H, x ∈ e → col e ≠ c

private def missingSet (H : S) (col : B → Fin 5) (x : V) : Finset (Fin 5) :=
  Finset.univ.filter fun c => Missing H col x c

private lemma pair_card_two_ne {u v : V} (h : ({u, v} : B).card = 2) : u ≠ v := by
  intro heq; subst heq; simp at h

private lemma edge_eq_of_mem {e : B} (h2 : e.card = 2) {u v : V} (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) :
    e = ({u, v} : B) := by
  have hsub : ({u, v} : B) ⊆ e := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hc : ({u, v} : B).card = 2 := card_pair hne
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

private lemma deg_eq_card_nb {H : S} (hsimp : IsSimpleGraph H) (x : V) :
    PairDegree H x = (nb H x).card :=
  (E19H4Absorb7Pd9.nb_card hsimp x).symm

private lemma missing_card {H : S} {col : B → Fin 5} (hcol : Proper5 H col) (x : V) :
    (missingSet H col x).card + PairDegree H x = 5 := by
  let inc := H.filter fun e => x ∈ e
  let usedC := inc.image col
  have hdisj : Disjoint (missingSet H col x) usedC := by
    rw [disjoint_left]
    intro c hc hu
    have hm := (mem_filter.mp hc).2
    rcases mem_image.mp hu with ⟨e, he, rfl⟩
    have he' := mem_filter.mp he
    exact hm e he'.1 he'.2 rfl
  have hunion : missingSet H col x ∪ usedC = Finset.univ := by
    ext c; simp only [mem_union, mem_univ, iff_true, missingSet, mem_filter, true_and, usedC, mem_image, inc]
    by_cases h : Missing H col x c
    · exact Or.inl h
    · right
      unfold Missing at h; push Not at h
      rcases h with ⟨e, heH, hxe, hce⟩
      exact ⟨e, ⟨heH, hxe⟩, hce⟩
  have hinj : Set.InjOn col (inc : Set B) := by
    intro e1 he1 e2 he2 hEq
    by_contra hne
    have h1 := mem_filter.mp he1
    have h2 := mem_filter.mp he2
    exact hcol e1 h1.1 e2 h2.1 hne ⟨x, mem_inter.mpr ⟨h1.2, h2.2⟩⟩ hEq
  have hcu : usedC.card = inc.card := card_image_of_injOn hinj
  have htot := card_union_of_disjoint hdisj
  rw [hunion, card_univ, Fintype.card_fin, hcu] at htot
  exact htot.symm

private lemma exists_missing_of_deg_lt_five {H : S} {col : B → Fin 5} (hcol : Proper5 H col)
    {x : V} (hlt : PairDegree H x < 5) : ∃ c : Fin 5, Missing H col x c := by
  have hc := missing_card hcol x
  have hpos : 0 < (missingSet H col x).card := by omega
  obtain ⟨c, hcm⟩ := card_pos.mp hpos
  exact ⟨c, (mem_filter.mp hcm).2⟩

private lemma pair_ne_of_ne {u v1 v2 : V} (hu1 : u ≠ v1) (hne : v1 ≠ v2) :
    ({u, v1} : B) ≠ {u, v2} := by
  intro hp
  have : v1 ∈ ({u, v2} : B) := hp ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  · exact hu1 rfl
  · exact hne rfl

private lemma deg_erase_mem {H : S} {e : B} (he : e ∈ H) {x : V} (hx : x ∈ e) :
    PairDegree (H.erase e) x + 1 = PairDegree H x := by
  unfold PairDegree
  have he' : e ∈ H.filter (fun f => x ∈ f) := mem_filter.mpr ⟨he, hx⟩
  have hfe : (H.erase e).filter (fun f => x ∈ f) = (H.filter (fun f => x ∈ f)).erase e := by
    ext f; simp [mem_filter, mem_erase, and_assoc]
  rw [hfe, card_erase_of_mem he']
  have hpos : 0 < (H.filter fun f => x ∈ f).card := card_pos.mpr ⟨e, he'⟩
  omega

private lemma deg_erase_notMem {H : S} {e : B} {x : V} (hx : x ∉ e) :
    PairDegree (H.erase e) x = PairDegree H x := by
  unfold PairDegree
  congr 1; ext f
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, hf⟩, hxf⟩; exact ⟨hf, hxf⟩
  · rintro ⟨hf, hxf⟩; exact ⟨⟨fun hfe => hx (hfe ▸ hxf), hf⟩, hxf⟩

private def abAdj (H : S) (col : B → Fin 5) (a b : Fin 5) (u v : V) : Prop :=
  u ≠ v ∧ ({u, v} : B) ∈ H ∧ (col {u, v} = a ∨ col {u, v} = b)

private lemma abAdj_symm {H : S} {col : B → Fin 5} {a b : Fin 5} {u v : V}
    (h : abAdj H col a b u v) : abAdj H col a b v u :=
  ⟨h.1.symm, by simpa [pair_comm] using h.2.1, by simpa [pair_comm] using h.2.2⟩

private def abWalk (H : S) (col : B → Fin 5) (a b : Fin 5) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, abAdj H col a b u w ∧ abWalk H col a b n w v

private lemma abWalk_trans {H : S} {col : B → Fin 5} {a b : Fin 5} :
    ∀ {m n : ℕ} {u v w : V}, abWalk H col a b m u v → abWalk H col a b n v w →
      abWalk H col a b (m + n) u w
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | m + 1, n, u, v, w, ⟨x, hux, hxv⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨x, hux, abWalk_trans hxv h2⟩

private lemma abWalk_symm {H : S} {col : B → Fin 5} {a b : Fin 5} :
    ∀ {n : ℕ} {u v : V}, abWalk H col a b n u v → abWalk H col a b n v u
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨x, hux, hxv⟩ =>
      abWalk_trans (abWalk_symm hxv) (show abWalk H col a b 1 x _ from ⟨_, abAdj_symm hux, rfl⟩)

private def abComp (H : S) (col : B → Fin 5) (a b : Fin 5) (w : V) : B :=
  Finset.univ.filter fun x => ∃ n : ℕ, abWalk H col a b n w x

private lemma mem_abComp_self (H : S) (col : B → Fin 5) (a b : Fin 5) (w : V) :
    w ∈ abComp H col a b w :=
  mem_filter.mpr ⟨mem_univ _, ⟨0, rfl⟩⟩

private lemma abComp_eq_of_mem {H : S} {col : B → Fin 5} {a b : Fin 5} {w x : V}
    (hx : x ∈ abComp H col a b w) : abComp H col a b x = abComp H col a b w := by
  rcases (mem_filter.mp hx).2 with ⟨n, hn⟩
  ext y
  simp only [abComp, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨n + m, abWalk_trans hn hm⟩
  · rintro ⟨m, hm⟩; exact ⟨n + m, abWalk_trans (abWalk_symm hn) hm⟩

private lemma abComp_closed {H : S} {col : B → Fin 5} {a b : Fin 5} {w u v : V}
    (hu : u ∈ abComp H col a b w) (had : abAdj H col a b u v) : v ∈ abComp H col a b w := by
  rcases (mem_filter.mp hu).2 with ⟨n, hn⟩
  exact mem_filter.mpr ⟨mem_univ _, ⟨n + 1, abWalk_trans hn (show abWalk H col a b 1 u v from ⟨v, had, rfl⟩)⟩⟩

private def swapColor (C : B) (a b : Fin 5) (col : B → Fin 5) (e : B) : Fin 5 :=
  if e ⊆ C ∧ (col e = a ∨ col e = b) then (if col e = a then b else a) else col e

private lemma swapColor_proper {H : S} (hsimp : IsSimpleGraph H) {col : B → Fin 5}
    (hcol : Proper5 H col) {a b : Fin 5} (hab : a ≠ b) (w : V) :
    Proper5 H (swapColor (abComp H col a b w) a b col) := by
  let C := abComp H col a b w
  intro e1 he1 e2 he2 hne ⟨v, hv⟩ hEq
  have hv1 : v ∈ e1 := (mem_inter.mp hv).1
  have hv2 : v ∈ e2 := (mem_inter.mp hv).2
  have hsub_iff : ∀ e ∈ H, v ∈ e → (col e = a ∨ col e = b) → (e ⊆ C ↔ v ∈ C) := by
    intro e he hv_e hc
    constructor
    · intro hsub; exact hsub hv_e
    · intro hvC x hx
      by_cases hxv : x = v
      · exact hxv ▸ hvC
      · have heq : e = ({v, x} : B) := edge_eq_of_mem (hsimp e he) hv_e hx (Ne.symm hxv)
        exact abComp_closed hvC ⟨Ne.symm hxv, heq ▸ he, heq ▸ hc⟩
  dsimp only [swapColor] at hEq
  change (if e1 ⊆ C ∧ (col e1 = a ∨ col e1 = b) then if col e1 = a then b else a else col e1) =
         (if e2 ⊆ C ∧ (col e2 = a ∨ col e2 = b) then if col e2 = a then b else a else col e2) at hEq
  by_cases h1 : e1 ⊆ C ∧ (col e1 = a ∨ col e1 = b)
  · rw [if_pos h1] at hEq
    by_cases h2 : e2 ⊆ C ∧ (col e2 = a ∨ col e2 = b)
    · rw [if_pos h2] at hEq
      by_cases h1a : col e1 = a <;> by_cases h2a : col e2 = a
      · exact hcol e1 he1 e2 he2 hne ⟨v, hv⟩ (h1a.trans h2a.symm)
      · rw [if_pos h1a, if_neg h2a] at hEq; exact hab hEq.symm
      · rw [if_neg h1a, if_pos h2a] at hEq; exact hab hEq
      · exact hcol e1 he1 e2 he2 hne ⟨v, hv⟩ ((h1.2.resolve_left h1a).trans (h2.2.resolve_left h2a).symm)
    · rw [if_neg h2] at hEq
      by_cases h1a : col e1 = a
      · rw [if_pos h1a] at hEq
        exact h2 ⟨(hsub_iff e2 he2 hv2 (Or.inr hEq.symm)).mpr (h1.1 hv1), Or.inr hEq.symm⟩
      · rw [if_neg h1a] at hEq
        exact h2 ⟨(hsub_iff e2 he2 hv2 (Or.inl hEq.symm)).mpr (h1.1 hv1), Or.inl hEq.symm⟩
  · rw [if_neg h1] at hEq
    by_cases h2 : e2 ⊆ C ∧ (col e2 = a ∨ col e2 = b)
    · rw [if_pos h2] at hEq
      by_cases h2a : col e2 = a
      · rw [if_pos h2a] at hEq
        exact h1 ⟨(hsub_iff e1 he1 hv1 (Or.inr hEq)).mpr (h2.1 hv2), Or.inr hEq⟩
      · rw [if_neg h2a] at hEq
        exact h1 ⟨(hsub_iff e1 he1 hv1 (Or.inl hEq)).mpr (h2.1 hv2), Or.inl hEq⟩
    · rw [if_neg h2] at hEq
      exact hcol e1 he1 e2 he2 hne ⟨v, hv⟩ hEq

private lemma swapColor_eq_out {C : B} {a b : Fin 5} {col : B → Fin 5} {e : B} {x : V}
    (hx : x ∉ C) (hxe : x ∈ e) : swapColor C a b col e = col e := by
  dsimp only [swapColor]
  have hnot : ¬ (e ⊆ C ∧ (col e = a ∨ col e = b)) := fun h => hx (h.1 hxe)
  simp only [hnot, ↓reduceIte]

private lemma swapColor_missing_out {H : S} {col : B → Fin 5}
    {a b : Fin 5} {w x : V} (hx : x ∉ abComp H col a b w) (c : Fin 5) :
    Missing H (swapColor (abComp H col a b w) a b col) x c ↔ Missing H col x c := by
  constructor
  · intro hm e he hxe
    have h1 := hm e he hxe
    rwa [swapColor_eq_out hx hxe] at h1
  · intro hm e he hxe
    rw [swapColor_eq_out hx hxe]
    exact hm e he hxe

private lemma swapColor_missing_in_a {H : S} (hsimp : IsSimpleGraph H) {col : B → Fin 5}
    {a b : Fin 5} (hab : a ≠ b) {w x : V} (hx : x ∈ abComp H col a b w) :
    Missing H (swapColor (abComp H col a b w) a b col) x a ↔ Missing H col x b := by
  let C := abComp H col a b w
  have hsub_of : ∀ e ∈ H, x ∈ e → (col e = a ∨ col e = b) → e ⊆ C := by
    intro e he hxe hc y hy
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · have heq : e = ({x, y} : B) := edge_eq_of_mem (hsimp e he) hxe hy (Ne.symm hyx)
      exact abComp_closed hx ⟨Ne.symm hyx, heq ▸ he, heq ▸ hc⟩
  constructor
  · intro hm e he hxe hcb
    have h1 := hm e he hxe
    dsimp only [swapColor] at h1
    have hsub := hsub_of e he hxe (Or.inr hcb)
    have hna : col e ≠ a := fun ha => hab (ha.symm.trans hcb)
    have hcond : e ⊆ C ∧ (col e = a ∨ col e = b) := ⟨hsub, Or.inr hcb⟩
    rw [if_pos hcond, if_neg hna] at h1
    exact h1 rfl
  · intro hm e he hxe hca
    dsimp only [swapColor] at hca
    by_cases hcond : e ⊆ C ∧ (col e = a ∨ col e = b)
    · rw [if_pos hcond] at hca
      by_cases h1a : col e = a
      · rw [if_pos h1a] at hca; exact hab hca.symm
      · exact hm e he hxe (hcond.2.resolve_left h1a)
    · rw [if_neg hcond] at hca
      exact hcond ⟨hsub_of e he hxe (Or.inl hca), Or.inl hca⟩

private lemma abAdj_unique_color {H : S} {col : B → Fin 5}
    (hcol : Proper5 H col) {a b : Fin 5} {u v1 v2 : V}
    (h1 : abAdj H col a b u v1) (h2 : abAdj H col a b u v2)
    (heq : col {u, v1} = col {u, v2}) : v1 = v2 := by
  by_contra hne
  exact hcol {u, v1} h1.2.1 {u, v2} h2.2.1 (pair_ne_of_ne h1.1 hne)
    ⟨u, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩ heq

private lemma abAdj_deg_le_two {H : S} {col : B → Fin 5}
    (hcol : Proper5 H col) {a b : Fin 5} (u : V) :
    (Finset.univ.filter fun v => abAdj H col a b u v).card ≤ 2 := by
  let N := Finset.univ.filter fun v => abAdj H col a b u v
  let f : V → Fin 5 := fun v => col {u, v}
  have hsub : N.image f ⊆ {a, b} := by
    intro c hc; rcases mem_image.mp hc with ⟨v, hv, rfl⟩
    simp only [mem_insert, mem_singleton]
    exact (mem_filter.mp hv).2.2.2
  have hinj : Set.InjOn f (N : Set V) := fun v1 hv1 v2 hv2 heq =>
    abAdj_unique_color hcol (mem_filter.mp hv1).2 (mem_filter.mp hv2).2 heq
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans card_le_two

private lemma abAdj_deg_le_one_of_missing {H : S} {col : B → Fin 5}
    (hcol : Proper5 H col) {a b : Fin 5} {u : V} (hm : Missing H col u a ∨ Missing H col u b) :
    (Finset.univ.filter fun v => abAdj H col a b u v).card ≤ 1 := by
  let N := Finset.univ.filter fun v => abAdj H col a b u v
  let f : V → Fin 5 := fun v => col {u, v}
  have hinj : Set.InjOn f (N : Set V) := fun v1 hv1 v2 hv2 heq =>
    abAdj_unique_color hcol (mem_filter.mp hv1).2 (mem_filter.mp hv2).2 heq
  rw [← card_image_of_injOn hinj]
  rcases hm with hma | hmb
  · have hsub : N.image f ⊆ {b} := by
      intro c hc; rcases mem_image.mp hc with ⟨v, hv, rfl⟩
      have hv' := (mem_filter.mp hv).2
      exact mem_singleton.mpr (hv'.2.2.resolve_left (hma {u, v} hv'.2.1 (mem_insert_self _ _)))
    exact (card_le_card hsub).trans (by simp)
  · have hsub : N.image f ⊆ {a} := by
      intro c hc; rcases mem_image.mp hc with ⟨v, hv, rfl⟩
      have hv' := (mem_filter.mp hv).2
      exact mem_singleton.mpr (hv'.2.2.resolve_right (hmb {u, v} hv'.2.1 (mem_insert_self _ _)))
    exact (card_le_card hsub).trans (by simp)

private lemma abWalk_to_fun {H : S} {col : B → Fin 5} {a b : Fin 5} :
    ∀ {n : ℕ} {u v : V}, abWalk H col a b n u v →
      ∃ f : Fin (n + 1) → V, f 0 = u ∧ f ⟨n, by omega⟩ = v ∧
        ∀ i : Fin n, abAdj H col a b (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
  | 0, u, v, h => ⟨fun _ => u, rfl, h, fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  | n + 1, u, v, ⟨w, huw, hwv⟩ => by
      obtain ⟨g, hg0, hgn, hgad⟩ := abWalk_to_fun hwv
      refine ⟨fun i => if h0 : i.val = 0 then u else g ⟨i.val - 1, by omega⟩, rfl, ?_, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact hgn
      · intro i
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, Nat.zero_add, one_ne_zero, Nat.sub_self]
          exact hg0.symm ▸ huw
        · have hi1 : i.val + 1 ≠ 0 := by omega
          simp only [hi, hi1, ↓reduceDIte, Nat.add_sub_cancel]
          have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, by omega⟩ : Fin (n + 1)) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hstep := hgad ⟨i.val - 1, by omega⟩
          rwa [hidx] at hstep

private lemma abWalk_of_fun {H : S} {col : B → Fin 5} {a b : Fin 5} (f : ℕ → V) :
    ∀ k s : ℕ, (∀ t < k, abAdj H col a b (f (s + t)) (f (s + t + 1))) →
      abWalk H col a b k (f s) (f (s + k))
  | 0, s, _ => by simp [abWalk]
  | k + 1, s, h => by
      refine ⟨f (s + 1), by simpa using h 0 (by omega), ?_⟩
      have hrec := abWalk_of_fun f k (s + 1) (fun t ht => by
        have := h (t + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private lemma exists_simple_abWalk {H : S} {col : B → Fin 5} {a b : Fin 5} {u v : V}
    (hreach : ∃ n : ℕ, abWalk H col a b n u v) :
    ∃ (n : ℕ) (f : Fin (n + 1) → V),
      Function.Injective f ∧ f 0 = u ∧ f ⟨n, by omega⟩ = v ∧
      ∀ i : Fin n, abAdj H col a b (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
  let n0 := Nat.find hreach
  have hn0 : abWalk H col a b n0 u v := Nat.find_spec hreach
  obtain ⟨f, hf0, hfn, hfad⟩ := abWalk_to_fun hn0
  refine ⟨n0, f, ?_, hf0, hfn, hfad⟩
  intro i j heq
  by_contra hne
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  have hcut : ∀ i' j' : Fin (n0 + 1), i'.val < j'.val → f i' = f j' → False := by
    intro i' j' hlt hfeq
    let g : ℕ → V := fun k => if hk : k ≤ n0 then f ⟨k, by omega⟩ else v
    have hw1 : abWalk H col a b i'.val u (f i') := by
      have h := abWalk_of_fun g i'.val 0 (fun t ht => by
        have h1 : t ≤ n0 := by omega
        have h2 : t + 1 ≤ n0 := by omega
        simpa only [g, Nat.zero_add, h1, h2, ↓reduceDIte] using hfad ⟨t, by omega⟩)
      have hs0 : g 0 = u := by simp only [g, Nat.zero_le, ↓reduceDIte]; exact hf0
      have hsi : g (0 + i'.val) = f i' := by
        have : i'.val ≤ n0 := by omega
        simp only [g, Nat.zero_add, this, ↓reduceDIte]
      rwa [hs0, hsi] at h
    have hw2 : abWalk H col a b (n0 - j'.val) (f j') v := by
      have h := abWalk_of_fun g (n0 - j'.val) j'.val (fun t ht => by
        have h1 : j'.val + t ≤ n0 := by omega
        have h2 : j'.val + t + 1 ≤ n0 := by omega
        simpa only [g, h1, h2, ↓reduceDIte] using hfad ⟨j'.val + t, by omega⟩)
      have hs1 : g j'.val = f j' := by
        have : j'.val ≤ n0 := by omega
        simp only [g, this, ↓reduceDIte]
      have hs2 : g (j'.val + (n0 - j'.val)) = v := by
        have hsum : j'.val + (n0 - j'.val) = n0 := by omega
        simp only [g, hsum, le_refl, ↓reduceDIte]; exact hfn
      rwa [hs1, hs2] at h
    rw [← hfeq] at hw2
    exact Nat.find_min hreach (by omega) (abWalk_trans hw1 hw2)
  rcases hlt_or with hlt | hlt
  · exact hcut i j hlt heq
  · exact hcut j i hlt heq.symm

private lemma eq_of_mem_card_le_two {T : B} (hT : T.card ≤ 2) {p q r : V}
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) (hqp : q ≠ p) (hrp : r ≠ p) : q = r := by
  by_contra hqr
  have hsub : ({p, q, r} : B) ⊆ T := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({p, q, r} : B).card = 3 := by
    rw [card_insert_of_notMem, card_pair hqr]
    simp [Ne.symm hqp, Ne.symm hrp]
  have := card_le_card hsub
  omega

private lemma abComp_at_most_two_endpoints {H : S} {col : B → Fin 5}
    (hcol : Proper5 H col) {a b : Fin 5} {w x y : V}
    (hw : (Finset.univ.filter fun z => abAdj H col a b w z).card ≤ 1)
    (hx : (Finset.univ.filter fun z => abAdj H col a b x z).card ≤ 1)
    (hy : (Finset.univ.filter fun z => abAdj H col a b y z).card ≤ 1)
    (hxC : x ∈ abComp H col a b w) (hyC : y ∈ abComp H col a b w)
    (hwx : w ≠ x) (hwy : w ≠ y) : x = y := by
  obtain ⟨nx, fx, hix, hfx0, hfxn, hfxad⟩ := exists_simple_abWalk (mem_filter.mp hxC).2
  obtain ⟨ny, fy, hiy, hfy0, hfyn, hfyad⟩ := exists_simple_abWalk (mem_filter.mp hyC).2
  have hnx : 1 ≤ nx := by
    by_contra h0
    have hzero : nx = 0 := by omega
    subst hzero
    exact hwx (hfx0.symm.trans hfxn)
  have hny : 1 ≤ ny := by
    by_contra h0
    have hzero : ny = 0 := by omega
    subst hzero
    exact hwy (hfy0.symm.trans hfyn)
  have hagree : ∀ k : ℕ, (hkx : k ≤ nx) → (hky : k ≤ ny) → fx ⟨k, by omega⟩ = fy ⟨k, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkx hky
      match k with
      | 0 => exact hfx0.trans hfy0.symm
      | 1 =>
        have h1 : abAdj H col a b w (fx ⟨1, by omega⟩) := hfx0 ▸ hfxad ⟨0, by omega⟩
        have h2 : abAdj H col a b w (fy ⟨1, by omega⟩) := hfy0 ▸ hfyad ⟨0, by omega⟩
        exact card_le_one.mp hw _ (mem_filter.mpr ⟨mem_univ _, h1⟩) _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega) (by omega)
        let u := fx ⟨m + 1, by omega⟩
        let Nu := Finset.univ.filter fun z => abAdj H col a b u z
        have hNu : Nu.card ≤ 2 := abAdj_deg_le_two hcol u
        have hp : fx ⟨m, by omega⟩ ∈ Nu := mem_filter.mpr ⟨mem_univ _, abAdj_symm (hfxad ⟨m, by omega⟩)⟩
        have hq : fx ⟨m + 2, by omega⟩ ∈ Nu := mem_filter.mpr ⟨mem_univ _, hfxad ⟨m + 1, by omega⟩⟩
        have hr : fy ⟨m + 2, by omega⟩ ∈ Nu := by
          have hfy := hfyad ⟨m + 1, by omega⟩; rw [← hm1] at hfy; exact mem_filter.mpr ⟨mem_univ _, hfy⟩
        have hqp : fx ⟨m + 2, by omega⟩ ≠ fx ⟨m, by omega⟩ := fun h => by
          have := hix h; simp [Fin.ext_iff] at this
        have hrp : fy ⟨m + 2, by omega⟩ ≠ fx ⟨m, by omega⟩ := fun h => by
          have := hiy (h.trans hm0); simp [Fin.ext_iff] at this
        exact eq_of_mem_card_le_two hNu hp hq hr hqp hrp
  by_cases hle : nx = ny
  · have h := hagree nx le_rfl (by omega)
    rw [hfxn] at h
    have hfyn' : fy ⟨nx, by omega⟩ = y := by
      have : (⟨nx, by omega⟩ : Fin (ny + 1)) = ⟨ny, by omega⟩ := Fin.ext hle
      rwa [this]
    exact h.trans hfyn'
  · by_cases hlt : nx < ny
    · exfalso
      have h1 := hagree nx le_rfl (by omega)
      rw [hfxn] at h1
      let Nx := Finset.univ.filter fun z => abAdj H col a b x z
      have hm1 : fy ⟨nx - 1, by omega⟩ ∈ Nx := by
        have hstep := abAdj_symm (hfyad ⟨nx - 1, by omega⟩)
        have hidx : (⟨(⟨nx - 1, by omega⟩ : Fin ny).val + 1, by omega⟩ : Fin (ny + 1)) = ⟨nx, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, ← h1] at hstep
        exact mem_filter.mpr ⟨mem_univ _, hstep⟩
      have hm2 : fy ⟨nx + 1, by omega⟩ ∈ Nx := by
        have hstep := hfyad ⟨nx, by omega⟩
        rw [← h1] at hstep
        exact mem_filter.mpr ⟨mem_univ _, hstep⟩
      have heq := card_le_one.mp hx _ hm1 _ hm2
      have := hiy heq
      simp [Fin.ext_iff] at this
    · exfalso
      have hgt : ny < nx := by omega
      have h1 := hagree ny (by omega) le_rfl
      rw [hfyn] at h1
      let Ny := Finset.univ.filter fun z => abAdj H col a b y z
      have hm1 : fx ⟨ny - 1, by omega⟩ ∈ Ny := by
        have hstep := abAdj_symm (hfxad ⟨ny - 1, by omega⟩)
        have hidx : (⟨(⟨ny - 1, by omega⟩ : Fin nx).val + 1, by omega⟩ : Fin (nx + 1)) = ⟨ny, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, h1] at hstep
        exact mem_filter.mpr ⟨mem_univ _, hstep⟩
      have hm2 : fx ⟨ny + 1, by omega⟩ ∈ Ny := by
        have hstep := hfxad ⟨ny, by omega⟩
        rw [h1] at hstep
        exact mem_filter.mpr ⟨mem_univ _, hstep⟩
      have heq := card_le_one.mp hy _ hm1 _ hm2
      have := hix heq
      simp [Fin.ext_iff] at this

-- ============================================================
-- Section 2: Vizing Fan and Vizing's Adjacency Lemma (VAL)
-- ============================================================

private def IsFan (H : S) (col : B → Fin 5) (u v : V) (F : List V) : Prop :=
  F.Nodup ∧ ∃ (hne : F ≠ []), F[0]'(List.length_pos_of_ne_nil hne) = v ∧
  (∀ x ∈ F, ({u, x} : B) ∈ H) ∧
  ∀ i (hi : i < F.length), 0 < i →
    ∃ j, ∃ _ : j < i, Missing (H.erase {u, v}) col (F[j]'(by omega)) (col {u, F[i]'hi})

private lemma fan_shift_contra {H : S} (hcrit : FiveCritical H) {u v : V} (huv : ({u, v} : B) ∈ H) :
    ∀ k : ℕ, ∀ (col : B → Fin 5), Proper5 (H.erase {u, v}) col →
      ∀ (F : List V), IsFan H col u v F → (hk : k < F.length) →
      ∀ β : Fin 5, Missing (H.erase {u, v}) col u β →
        Missing (H.erase {u, v}) col (F[k]'hk) β → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro col hcol F hF hk β hmu hmk
    have huv_ne : u ≠ v := pair_card_two_ne (hcrit.1 _ huv)
    rcases hF with ⟨hnodup, hne, hF0, hFmem, hFprop⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [hF0] at hmk
      apply hcrit.2.2.1
      let col' : B → Fin 5 := fun e => if e = {u, v} then β else col e
      refine ⟨col', fun e1 he1 e2 he2 hne12 hmeet hEq => ?_⟩
      dsimp only [col'] at hEq
      by_cases h1 : e1 = {u, v}
      · have h2 : e2 ≠ {u, v} := fun h => hne12 (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte] at hEq
        have he2' : e2 ∈ H.erase {u, v} := mem_erase.mpr ⟨h2, he2⟩
        obtain ⟨z, hz⟩ := hmeet
        have hz1 : z ∈ ({u, v} : B) := h1 ▸ (mem_inter.mp hz).1
        have hz2 : z ∈ e2 := (mem_inter.mp hz).2
        simp only [mem_insert, mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hmu e2 he2' hz2 hEq.symm
        · exact hmk e2 he2' hz2 hEq.symm
      · by_cases h2 : e2 = {u, v}
        · simp only [h1, h2, ↓reduceIte] at hEq
          have he1' : e1 ∈ H.erase {u, v} := mem_erase.mpr ⟨h1, he1⟩
          obtain ⟨z, hz⟩ := hmeet
          have hz1 : z ∈ e1 := (mem_inter.mp hz).1
          have hz2 : z ∈ ({u, v} : B) := h2 ▸ (mem_inter.mp hz).2
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact hmu e1 he1' hz1 hEq
          · exact hmk e1 he1' hz1 hEq
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact hcol e1 (mem_erase.mpr ⟨h1, he1⟩) e2 (mem_erase.mpr ⟨h2, he2⟩) hne12 hmeet hEq
    · have hkpos : 0 < k := by omega
      obtain ⟨j, hj, hmj⟩ := hFprop k hk hkpos
      let xk := F[k]'hk
      let ek : B := {u, xk}
      let γ := col ek
      have hxk_ne_v : xk ≠ v := by
        rw [← hF0]
        intro hEq
        have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
        omega
      have hek_ne : ek ≠ {u, v} := pair_ne_of_ne (pair_card_two_ne (hcrit.1 _ (hFmem xk (List.getElem_mem hk)))) hxk_ne_v
      have hek_mem : ek ∈ H.erase {u, v} := mem_erase.mpr ⟨hek_ne, hFmem xk (List.getElem_mem hk)⟩
      let col1 : B → Fin 5 := fun e => if e = ek then β else col e
      have hcol1 : Proper5 (H.erase {u, v}) col1 := by
        intro e1 he1 e2 he2 hne12 hmeet hEq
        dsimp only [col1] at hEq
        by_cases h1 : e1 = ek
        · have h2 : e2 ≠ ek := fun h => hne12 (h1.trans h.symm)
          simp only [h1, h2, ↓reduceIte] at hEq
          obtain ⟨z, hz⟩ := hmeet
          have hz1 : z ∈ ek := h1 ▸ (mem_inter.mp hz).1
          have hz2 : z ∈ e2 := (mem_inter.mp hz).2
          simp only [ek, mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact hmu e2 he2 hz2 hEq.symm
          · exact hmk e2 he2 hz2 hEq.symm
        · by_cases h2 : e2 = ek
          · simp only [h1, h2, ↓reduceIte] at hEq
            obtain ⟨z, hz⟩ := hmeet
            have hz1 : z ∈ e1 := (mem_inter.mp hz).1
            have hz2 : z ∈ ek := h2 ▸ (mem_inter.mp hz).2
            simp only [ek, mem_insert, mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact hmu e1 he1 hz1 hEq
            · exact hmk e1 he1 hz1 hEq
          · simp only [h1, h2, ↓reduceIte] at hEq
            exact hcol e1 he1 e2 he2 hne12 hmeet hEq
      have hmu1 : Missing (H.erase {u, v}) col1 u γ := by
        intro e he hue hc1
        dsimp only [col1] at hc1
        by_cases hek : e = ek
        · simp only [hek, ↓reduceIte] at hc1
          exact hmu ek hek_mem (mem_insert_self _ _) hc1.symm
        · simp only [hek, ↓reduceIte] at hc1
          exact hcol e he ek hek_mem hek ⟨u, mem_inter.mpr ⟨hue, mem_insert_self _ _⟩⟩ hc1
      have hnot_ek : ∀ r (hr : r < j + 1), ({u, F[r]'(by omega)} : B) ≠ ek := by
        intro r hr
        have hne_rk : F[r]'(by omega) ≠ xk := fun hEq => by
          have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
          omega
        exact pair_ne_of_ne (pair_card_two_ne (hcrit.1 _ (hFmem _ (List.getElem_mem (by omega))))) hne_rk
      have hmiss_pres : ∀ r (hr : r < j + 1) (c : Fin 5),
          Missing (H.erase {u, v}) col (F[r]'(by omega)) c →
          Missing (H.erase {u, v}) col1 (F[r]'(by omega)) c := by
        intro r hr c hmr e he hre hc1
        dsimp only [col1] at hc1
        by_cases hek : e = ek
        · subst hek
          simp only [ek, mem_insert, mem_singleton] at hre
          rcases hre with hru | hrk
          · exact pair_card_two_ne (hcrit.1 _ (hFmem _ (List.getElem_mem (by omega)))) hru.symm
          · have := (List.Nodup.getElem_inj_iff hnodup).mp hrk
            omega
        · simp only [hek, ↓reduceIte] at hc1
          exact hmr e he hre hc1
      let F' := F.take (j + 1)
      have hF'len : F'.length = j + 1 := by simp [F']; omega
      have hF' : IsFan H col1 u v F' := by
        refine ⟨hnodup.take, by intro h; have := congrArg List.length h; simp [hF'len] at this, ?_, ?_, ?_⟩
        · simp [F', hF0]
        · intro x hx; exact hFmem x (List.mem_of_mem_take hx)
        · intro i hi hipos
          have hi' : i < j + 1 := by omega
          obtain ⟨j', hj', hmj'⟩ := hFprop i (by omega) hipos
          refine ⟨j', hj', ?_⟩
          have heq_e : ({u, F'[i]'hi} : B) = {u, F[i]'(by omega)} := by simp [F']
          have hne_ek' : ({u, F'[i]'hi} : B) ≠ ek := by rw [heq_e]; exact hnot_ek i hi'
          have hcol_eq : col1 ({u, F'[i]'hi} : B) = col ({u, F[i]'(by omega)} : B) := by
            dsimp only [col1]; rw [if_neg hne_ek', heq_e]
          rw [hcol_eq]
          have hget : F'[j']'(by omega) = F[j']'(by omega) := by simp [F']
          rw [hget]
          exact hmiss_pres j' (by omega) _ hmj'
      have hmj1 : Missing (H.erase {u, v}) col1 (F'[j]'(by omega)) γ := by
        have hget : F'[j]'(by omega) = F[j]'(by omega) := by simp [F']
        rw [hget]
        exact hmiss_pres j (by omega) γ hmj
      exact ih j (by omega) col1 hcol1 F' hF' (by omega) γ hmu1 hmj1

private lemma fan_elementary {H : S} (hcrit : FiveCritical H) {u v : V} (huv : ({u, v} : B) ∈ H)
    {col : B → Fin 5} (hcol : Proper5 (H.erase {u, v}) col)
    {F : List V} (hF : IsFan H col u v F) :
    (∀ i (hi : i < F.length) (c : Fin 5), Missing (H.erase {u, v}) col u c →
      ¬ Missing (H.erase {u, v}) col (F[i]'hi) c) ∧
    (∀ i j (hi : i < F.length) (hj : j < F.length), i < j →
      ∀ β : Fin 5, Missing (H.erase {u, v}) col (F[i]'hi) β →
        ¬ Missing (H.erase {u, v}) col (F[j]'hj) β) := by
  have hno_u : ∀ i (hi : i < F.length) (c : Fin 5), Missing (H.erase {u, v}) col u c →
      ¬ Missing (H.erase {u, v}) col (F[i]'hi) c := fun i hi c hmu hmi =>
    fan_shift_contra hcrit huv i col hcol F hF hi c hmu hmi
  refine ⟨hno_u, ?_⟩
  by_contra hbad
  push Not at hbad
  let P : ℕ → Prop := fun j =>
    ∃ hj : j < F.length, ∃ i : ℕ, ∃ hij : i < j, ∃ β : Fin 5,
      Missing (H.erase {u, v}) col (F[i]'(by omega)) β ∧ Missing (H.erase {u, v}) col (F[j]'hj) β
  have hexP : ∃ j, P j := by
    rcases hbad with ⟨i, j, hi, hj, hij, β, hmi, hmj⟩
    exact ⟨j, hj, i, hij, β, hmi, hmj⟩
  let j0 := Nat.find hexP
  obtain ⟨hj0, i0, hi0j0, β, hmi0, hmj0⟩ := Nat.find_spec hexP
  have hmin_j0 : ∀ s t (hs : s < t) (ht : t < j0) (c : Fin 5),
      Missing (H.erase {u, v}) col (F[s]'(by omega)) c →
      ¬ Missing (H.erase {u, v}) col (F[t]'(by omega)) c := by
    intro s t hst htj c hms hmt
    exact Nat.find_min hexP htj ⟨by omega, s, hst, c, hms, hmt⟩
  have hdu : PairDegree (H.erase {u, v}) u < 5 := by
    have := deg_erase_mem huv (mem_insert_self u {v})
    have := hcrit.2.1 u
    omega
  obtain ⟨α, hmα⟩ := exists_missing_of_deg_lt_five hcol hdu
  have hαβ : α ≠ β := fun hEq => hno_u i0 (by omega) α hmα (hEq ▸ hmi0)
  have hsimp' : IsSimpleGraph (H.erase {u, v}) := fun e he => hcrit.1 e (mem_of_mem_erase he)
  let H' := H.erase {u, v}
  have hdu1 := abAdj_deg_le_one_of_missing hcol (a := α) (b := β) (Or.inl hmα)
  have hdi1 := abAdj_deg_le_one_of_missing hcol (a := α) (b := β) (Or.inr hmi0)
  have hdj1 := abAdj_deg_le_one_of_missing hcol (a := α) (b := β) (Or.inr hmj0)
  let Cu := abComp H' col α β u
  have hnodup := hF.1
  have hu_ne : ∀ r (hr : r < F.length), u ≠ F[r]'hr := fun r hr =>
    pair_card_two_ne (hcrit.1 _ (hF.2.2.2.1 _ (List.getElem_mem hr)))
  have hij_ne : F[i0]'(by omega) ≠ F[j0]'hj0 := fun hEq => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    omega
  have hswap_other : ∀ (C : B) (x : V) (c : Fin 5), c ≠ α → c ≠ β →
      Missing H' col x c → Missing H' (swapColor C α β col) x c := by
    intro C x c hca hcb hmc e he hxe hEq
    dsimp only [swapColor] at hEq
    by_cases hcond : e ⊆ C ∧ (col e = α ∨ col e = β)
    · rw [if_pos hcond] at hEq
      by_cases ha : col e = α
      · rw [if_pos ha] at hEq; exact hcb hEq.symm
      · rw [if_neg ha] at hEq; exact hca hEq.symm
    · rw [if_neg hcond] at hEq
      exact hmc e he hxe hEq
  have hdo_swap : ∀ (r : ℕ) (hr : r < F.length),
      Missing H' col (F[r]'hr) β →
      u ∉ abComp H' col α β (F[r]'hr) →
      (∀ s (hs : s < r), Missing H' col (F[s]'(by omega)) β → F[s]'(by omega) ∉ abComp H' col α β (F[r]'hr)) →
      False := by
    intro r hr hmr hu_not hs_not
    let Cr := abComp H' col α β (F[r]'hr)
    let col1 := swapColor Cr α β col
    have hcol1 : Proper5 H' col1 := swapColor_proper hsimp' hcol hαβ (F[r]'hr)
    have hmu1 : Missing H' col1 u α := (swapColor_missing_out hu_not α).mpr hmα
    have hmr1 : Missing H' col1 (F[r]'hr) α :=
      (swapColor_missing_in_a hsimp' hαβ (mem_abComp_self H' col α β (F[r]'hr))).mpr hmr
    let F' := F.take (r + 1)
    have hF'len : F'.length = r + 1 := by simp [F']; omega
    have hF' : IsFan H col1 u v F' := by
      refine ⟨hnodup.take, by intro h; have := congrArg List.length h; simp [hF'len] at this, ?_, ?_, ?_⟩
      · simpa [F'] using hF.2.2.1
      · intro x hx; exact hF.2.2.2.1 x (List.mem_of_mem_take hx)
      · intro i hi hipos
        obtain ⟨s, hs, hms⟩ := hF.2.2.2.2 i (by omega) hipos
        refine ⟨s, hs, ?_⟩
        have heq_e : ({u, F'[i]'hi} : B) = {u, F[i]'(by omega)} := by simp [F']
        have hcol_eq : col1 ({u, F'[i]'hi} : B) = col ({u, F[i]'(by omega)} : B) := by
          rw [heq_e]; exact swapColor_eq_out hu_not (mem_insert_self _ _)
        rw [hcol_eq]
        have hget : F'[s]'(by omega) = F[s]'(by omega) := by simp [F']
        rw [hget]
        let c := col {u, F[i]'(by omega)}
        by_cases hca : c = α
        · exact (hno_u s (by omega) α hmα (by rwa [← hca])).elim
        · by_cases hcb : c = β
          · exact (swapColor_missing_out (hs_not s (by omega) (by rwa [← hcb])) c).mpr hms
          · exact hswap_other Cr (F[s]'(by omega)) c hca hcb hms
    have hmr1' : Missing H' col1 (F'[r]'(by omega)) α := by
      have hget : F'[r]'(by omega) = F[r]'hr := by simp [F']
      rwa [hget]
    exact fan_shift_contra hcrit huv r col1 hcol1 F' hF' (by omega) α hmu1 hmr1'
  by_cases hi_in : F[i0]'(by omega) ∈ Cu
  · have hj_not : F[j0]'hj0 ∉ Cu := fun hj_in =>
      hij_ne (abComp_at_most_two_endpoints hcol hdu1 hdi1 hdj1 hi_in hj_in (hu_ne i0 (by omega)) (hu_ne j0 hj0))
    refine hdo_swap j0 hj0 hmj0 ?_ ?_
    · intro hu_in
      have hEq : Cu = abComp H' col α β (F[j0]'hj0) := abComp_eq_of_mem hu_in
      exact hj_not (hEq.symm ▸ mem_abComp_self H' col α β (F[j0]'hj0))
    · intro s hs hms hs_in
      by_cases hsi : s = i0
      · subst hsi
        have hEq1 : abComp H' col α β (F[s]'(by omega)) = Cu := abComp_eq_of_mem hi_in
        have hEq2 : abComp H' col α β (F[s]'(by omega)) = abComp H' col α β (F[j0]'hj0) := abComp_eq_of_mem hs_in
        exact hj_not ((hEq1.symm.trans hEq2).symm ▸ mem_abComp_self H' col α β (F[j0]'hj0))
      · by_cases hlt : s < i0
        · exact hmin_j0 s i0 hlt hi0j0 β hms hmi0
        · exact hmin_j0 i0 s (by omega) hs β hmi0 hms
  · refine hdo_swap i0 (by omega) hmi0 ?_ ?_
    · intro hu_in
      have hEq : Cu = abComp H' col α β (F[i0]'(by omega)) := abComp_eq_of_mem hu_in
      exact hi_in (hEq.symm ▸ mem_abComp_self H' col α β (F[i0]'(by omega)))
    · intro s hs hms _
      exact hmin_j0 s i0 hs hi0j0 β hms hmi0

-- Vizing's Adjacency Lemma (VAL): for every edge {u, v} in a 5-critical graph H,
-- u has at least 6 - PairDegree H v neighbors of degree 5 OTHER than v!
private lemma vizing_adjacency_lemma {H : S} (hcrit : FiveCritical H) {u v : V} (huv : ({u, v} : B) ∈ H) :
    6 - PairDegree H v ≤ ((nb H u).filter fun w => w ≠ v ∧ PairDegree H w = 5).card := by
  obtain ⟨col, hcol⟩ := hcrit.2.2.2 {u, v} huv
  let H' := H.erase {u, v}
  have hcol' : Proper5 H' col := hcol
  have huv_ne : u ≠ v := pair_card_two_ne (hcrit.1 _ huv)
  -- Pick a maximal Vizing fan F at u starting with v (length <= 12 since Nodup on Fin 12!)
  have hex1 : ∃ n : ℕ, ∃ F : List V, IsFan H col u v F ∧ F.length = 12 - n := by
    refine ⟨11, [v], ⟨List.nodup_singleton v, by simp, rfl, fun x hx => by simpa [List.mem_singleton.mp hx] using huv,
      fun i hi hipos => by simp at hi; omega⟩, by simp⟩
  let n0 := Nat.find hex1
  obtain ⟨F, hF, hFlen⟩ := Nat.find_spec hex1
  have hmax : ∀ w : V, w ∉ F → ({u, w} : B) ∈ H →
      ∀ i (hi : i < F.length), ¬ Missing H' col (F[i]'hi) (col {u, w}) := by
    intro w hwnF huw i hi hmi
    have hF' : IsFan H col u v (F ++ [w]) := by
      refine ⟨List.nodup_append.mpr ⟨hF.1, List.nodup_singleton w, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; exact fun hEq => hwnF (hEq ▸ hx)⟩, by simp, ?_, ?_, ?_⟩
      · have hpos : 0 < F.length := List.length_pos_of_ne_nil hF.2.1
        rw [List.getElem_append_left hpos]; exact hF.2.2.1
      · intro x hx
        rcases List.mem_append.mp hx with hxF | hxw
        · exact hF.2.2.2.1 x hxF
        · rw [List.mem_singleton.mp hxw]; exact huw
      · intro k hk hkpos
        by_cases hkl : k < F.length
        · obtain ⟨j, hj, hmj⟩ := hF.2.2.2.2 k hkl hkpos
          refine ⟨j, hj, ?_⟩
          have h1 : (F ++ [w])[k]'hk = F[k]'hkl := List.getElem_append_left hkl
          have h2 : (F ++ [w])[j]'(by omega) = F[j]'(by omega) := List.getElem_append_left (by omega)
          rw [h1, h2]; exact hmj
        · have hkeq : k = F.length := by simp at hk; omega
          refine ⟨i, by omega, ?_⟩
          have h1 : (F ++ [w])[k]'hk = w := by simp [hkeq]
          have h2 : (F ++ [w])[i]'(by omega) = F[i]'hi := List.getElem_append_left hi
          rw [h1, h2]; exact hmi
    have hle12 : (F ++ [w]).length ≤ 12 := by
      have := List.Nodup.length_le_card hF'.1
      simpa [Fintype.card_fin] using this
    have hlt_n0 : 12 - (F ++ [w]).length < n0 := by
      have hlen : (F ++ [w]).length = F.length + 1 := by simp
      omega
    exact Nat.find_min hex1 hlt_n0 ⟨F ++ [w], hF', by omega⟩
  -- Every color missing at any x in F MUST appear on {u, w} for some w in F \ {v}!
  have hel := fan_elementary hcrit huv hcol' hF
  let Fset : B := F.toFinset
  have hFcard : Fset.card = F.length := List.toFinset_card_of_nodup hF.1
  have hvF : v ∈ Fset := List.mem_toFinset.mpr (hF.2.2.1 ▸ List.getElem_mem (List.length_pos_of_ne_nil hF.2.1))
  let Ftail : B := Fset.erase v
  let fanCols : Finset (Fin 5) := Ftail.image fun w => col {u, w}
  have hsub_union : Fset.biUnion (fun x => missingSet H' col x) ⊆ fanCols := by
    intro c hc
    rcases mem_biUnion.mp hc with ⟨x, hxF, hcx⟩
    have hxL : x ∈ F := List.mem_toFinset.mp hxF
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
    have hmc : Missing H' col (F[i]'hi) c := (mem_filter.mp hcx).2
    have hnot_u : ¬ Missing H' col u c := fun hmu => hel.1 i hi c hmu hmc
    unfold Missing at hnot_u; push Not at hnot_u
    rcases hnot_u with ⟨e, heH', hue, hce⟩
    have heH : e ∈ H := mem_of_mem_erase heH'
    obtain ⟨w, hwu, he_eq⟩ := E19H4Absorb7Pd9.ends (hcrit.1 e heH) hue
    have huw : ({u, w} : B) ∈ H := he_eq ▸ heH
    have hcw : col {u, w} = c := he_eq ▸ hce
    have hw_in_F : w ∈ F := by
      by_contra hwnF
      exact hmax w hwnF huw i hi (hcw.symm ▸ hmc)
    have hw_ne_v : w ≠ v := fun hEq => (mem_erase.mp heH').1 (he_eq.trans (by rw [hEq]))
    exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hw_ne_v, List.mem_toFinset.mpr hw_in_F⟩, hcw⟩
  have hdisj : Set.PairwiseDisjoint (Fset : Set V) (fun x => missingSet H' col x) := by
    intro x hx y hy hxy
    change Disjoint (missingSet H' col x) (missingSet H' col y)
    rw [Finset.disjoint_left]
    intro c hcx hcy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
    have hne : i ≠ j := fun h => hxy (by congr)
    by_cases hlt : i < j
    · exact hel.2 i j hi hj hlt c (mem_filter.mp hcx).2 (mem_filter.mp hcy).2
    · exact hel.2 j i hj hi (by omega) c (mem_filter.mp hcy).2 (mem_filter.mp hcx).2
  have hsum_le : ∑ x ∈ Fset, (missingSet H' col x).card ≤ Ftail.card := by
    calc ∑ x ∈ Fset, (missingSet H' col x).card
        = (Fset.biUnion fun x => missingSet H' col x).card := (card_biUnion hdisj).symm
      _ ≤ fanCols.card := card_le_card hsub_union
      _ ≤ Ftail.card := card_image_le
  -- Compute missingSet card for v and for each w in Ftail:
  have hmv : (missingSet H' col v).card = 6 - PairDegree H v := by
    have h1 := missing_card hcol' v
    have h2 : PairDegree H' v + 1 = PairDegree H v := deg_erase_mem huv (mem_insert_of_mem (mem_singleton_self v))
    have h3 := hcrit.2.1 v
    omega
  have hmw : ∀ w ∈ Ftail, (missingSet H' col w).card = 5 - PairDegree H w := by
    intro w hw
    have hw_ne_v : w ≠ v := (mem_erase.mp hw).1
    have hw_ne_u : w ≠ u := (pair_card_two_ne (hcrit.1 _ (hF.2.2.2.1 w (List.mem_toFinset.mp (mem_of_mem_erase hw))))).symm
    have hw_not : w ∉ ({u, v} : B) := by simp [hw_ne_u, hw_ne_v]
    have h1 := missing_card hcol' w
    have h2 : PairDegree H' w = PairDegree H w := deg_erase_notMem (H := H) hw_not
    have h3 := hcrit.2.1 w
    omega
  let S5tail := Ftail.filter fun w => PairDegree H w = 5
  let Ltail := Ftail.filter fun w => PairDegree H w ≠ 5
  have hpart : Ftail.card = S5tail.card + Ltail.card := by
    have := card_filter_add_card_filter_not (s := Ftail) (p := fun w => PairDegree H w = 5)
    change S5tail.card + Ltail.card = Ftail.card at this
    omega
  have hLle : Ltail.card ≤ ∑ w ∈ Ftail, (missingSet H' col w).card := by
    calc Ltail.card = ∑ _w ∈ Ltail, 1 := by simp
      _ ≤ ∑ w ∈ Ltail, (missingSet H' col w).card := by
          refine sum_le_sum fun w hw => ?_
          have hwF := (mem_filter.mp hw).1
          have hne5 := (mem_filter.mp hw).2
          have hle5 := hcrit.2.1 w
          have hmc := hmw w hwF
          omega
      _ ≤ ∑ w ∈ Ftail, (missingSet H' col w).card :=
          sum_le_sum_of_subset (filter_subset _ _)
  have hsplit_sum : ∑ x ∈ Fset, (missingSet H' col x).card =
      (missingSet H' col v).card + ∑ w ∈ Ftail, (missingSet H' col w).card := by
    rw [← add_sum_erase _ _ hvF]
  have hsub_nb : S5tail ⊆ (nb H u).filter fun w => w ≠ v ∧ PairDegree H w = 5 := by
    intro w hw
    have hw1 := mem_filter.mp hw
    have hw2 := mem_erase.mp hw1.1
    exact mem_filter.mpr ⟨mem_nb.mpr (hF.2.2.2.1 w (List.mem_toFinset.mp hw2.2)), hw2.1, hw1.2⟩
  have hcard_le := card_le_card hsub_nb
  omega

-- ============================================================
-- Section 3: Konig's Theorem for Bipartite Graphs (Delta <= 5)
-- ============================================================

private lemma abWalk_bip_parity {H : S} {col : B → Fin 5} {a b : Fin 5} {side : V → Bool}
    (hbip : ∀ u v : V, ({u, v} : B) ∈ H → side u ≠ side v) :
    ∀ {n : ℕ} {u v : V}, abWalk H col a b n u v →
      (n % 2 = 0 → side u = side v) ∧ (n % 2 = 1 → side u ≠ side v)
  | 0, _, _, rfl => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1, u, v, ⟨w, huw, hwv⟩ => by
      have hne := hbip u w huw.2.1
      have ih := abWalk_bip_parity hbip hwv
      constructor
      · intro hev
        have h1 : side w ≠ side v := ih.2 (by omega)
        cases hsu : side u <;> cases hsw : side w <;> cases hsv : side v <;> simp_all
      · intro hodd
        have h1 : side w = side v := ih.1 (by omega)
        rw [← h1]; exact hne

private lemma bipartite_fiveEdgeColorable {H : S} (hsimp : IsSimpleGraph H)
    (hdeg : ∀ v : V, PairDegree H v ≤ 5)
    (hbip : ∃ side : V → Bool, ∀ u v : V, ({u, v} : B) ∈ H → side u ≠ side v) :
    FiveEdgeColorable H := by
  obtain ⟨side, hside⟩ := hbip
  suffices ∀ n : ℕ, ∀ G : S, G.card = n → IsSimpleGraph G → (∀ v : V, PairDegree G v ≤ 5) →
      (∀ u v : V, ({u, v} : B) ∈ G → side u ≠ side v) → FiveEdgeColorable G from
    this H.card H rfl hsimp hdeg hside
  intro n
  induction n with
  | zero =>
    intro G hG _ _ _
    have hemp : G = ∅ := card_eq_zero.mp hG
    subst hemp
    exact ⟨fun _ => 0, fun _ h => (notMem_empty _ h).elim⟩
  | succ m ih =>
    intro G hG hGsimp hGdeg hGbip
    obtain ⟨e, heG⟩ := card_pos.mp (by omega : 0 < G.card)
    obtain ⟨u, v, huv_ne, rfl⟩ := card_eq_two.mp (hGsimp e heG)
    let G' := G.erase {u, v}
    have hG'card : G'.card = m := by rw [card_erase_of_mem heG, hG]; omega
    have hG'simp : IsSimpleGraph G' := fun f hf => hGsimp f (mem_of_mem_erase hf)
    have hG'deg : ∀ x, PairDegree G' x ≤ 5 := fun x =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hGdeg x)
    have hG'bip : ∀ x y, ({x, y} : B) ∈ G' → side x ≠ side y := fun x y h => hGbip x y (mem_of_mem_erase h)
    obtain ⟨col, hcol⟩ := ih G' hG'card hG'simp hG'deg hG'bip
    have hdu : PairDegree G' u < 5 := by
      have h1 : PairDegree G' u + 1 = PairDegree G u := deg_erase_mem heG (mem_insert_self u {v})
      have := hGdeg u; omega
    have hdv : PairDegree G' v < 5 := by
      have h1 : PairDegree G' v + 1 = PairDegree G v := deg_erase_mem heG (mem_insert_of_mem (mem_singleton_self v))
      have := hGdeg v; omega
    obtain ⟨a, hma⟩ := exists_missing_of_deg_lt_five hcol hdu
    obtain ⟨b, hmb⟩ := exists_missing_of_deg_lt_five hcol hdv
    have extend : ∀ (col' : B → Fin 5), Proper5 G' col' → ∀ c : Fin 5,
        Missing G' col' u c → Missing G' col' v c → FiveEdgeColorable G := by
      intro col' hcol' c hmu hmv
      refine ⟨fun f => if f = {u, v} then c else col' f, fun e1 he1 e2 he2 hne12 hmeet hEq => ?_⟩
      dsimp only at hEq
      by_cases h1 : e1 = {u, v}
      · have h2 : e2 ≠ {u, v} := fun h => hne12 (h1.trans h.symm)
        rw [if_pos h1, if_neg h2] at hEq
        obtain ⟨z, hz⟩ := hmeet
        have hz1 : z ∈ ({u, v} : B) := h1 ▸ (mem_inter.mp hz).1
        simp only [mem_insert, mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hmu e2 (mem_erase.mpr ⟨h2, he2⟩) (mem_inter.mp hz).2 hEq.symm
        · exact hmv e2 (mem_erase.mpr ⟨h2, he2⟩) (mem_inter.mp hz).2 hEq.symm
      · by_cases h2 : e2 = {u, v}
        · rw [if_neg h1, if_pos h2] at hEq
          obtain ⟨z, hz⟩ := hmeet
          have hz2 : z ∈ ({u, v} : B) := h2 ▸ (mem_inter.mp hz).2
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact hmu e1 (mem_erase.mpr ⟨h1, he1⟩) (mem_inter.mp hz).1 hEq
          · exact hmv e1 (mem_erase.mpr ⟨h1, he1⟩) (mem_inter.mp hz).1 hEq
        · rw [if_neg h1, if_neg h2] at hEq
          exact hcol' e1 (mem_erase.mpr ⟨h1, he1⟩) e2 (mem_erase.mpr ⟨h2, he2⟩) hne12 hmeet hEq
    by_cases hab : a = b
    · exact extend col hcol a hma (hab ▸ hmb)
    · have hv_not : v ∉ abComp G' col a b u := by
        intro hvC
        obtain ⟨k, f, hinj, hf0, hfk, hfad⟩ := exists_simple_abWalk (mem_filter.mp hvC).2
        have hpar := abWalk_bip_parity hG'bip (mem_filter.mp hvC).2.choose_spec
        -- Use parity of our simple walk f of length k directly!
        have hfk_walk : abWalk G' col a b k u v := by
          let gf : ℕ → V := fun t => if ht : t ≤ k then f ⟨t, by omega⟩ else v
          have hw := abWalk_of_fun gf k 0 (fun t ht => by
            have h1 : t ≤ k := by omega
            have h2 : t + 1 ≤ k := by omega
            simpa only [gf, Nat.zero_add, h1, h2, ↓reduceDIte] using hfad ⟨t, ht⟩)
          have h0 : gf 0 = u := by simp only [gf, Nat.zero_le, ↓reduceDIte]; exact hf0
          have hk' : gf (0 + k) = v := by simp only [gf, Nat.zero_add, le_refl, ↓reduceDIte]; exact hfk
          rw [h0, hk'] at hw; exact hw
        have hodd : k % 2 = 1 := by
          have := (abWalk_bip_parity hG'bip hfk_walk).1
          have hne_side := hGbip u v heG
          by_contra hne1; exact hne_side (this (by omega))
        have hkpos : 1 ≤ k := by omega
        -- Along the simple path f, edge i has color b if i even, a if i odd!
        have halt : ∀ i (hi : i < k),
            col ({f ⟨i, by omega⟩, f ⟨i + 1, by omega⟩} : B) = if i % 2 = 0 then b else a := by
          intro i
          induction i with
          | zero =>
            intro hi
            have had := hfad ⟨0, hi⟩
            have hna : col ({f ⟨0, by omega⟩, f ⟨1, by omega⟩} : B) ≠ a := by
              rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hf0]
              exact hma _ (hf0 ▸ had.2.1) (mem_insert_self _ _)
            simpa using had.2.2.resolve_left hna
          | succ j ihj =>
            intro hj
            have hprev := ihj (by omega)
            have had1 := hfad ⟨j, by omega⟩
            have had2 := hfad ⟨j + 1, hj⟩
            have hne_e : ({f ⟨j, by omega⟩, f ⟨j + 1, by omega⟩} : B) ≠
                {f ⟨j + 1, by omega⟩, f ⟨j + 2, by omega⟩} := by
              rw [E19H4Absorb7Pd9.pair_comm (f ⟨j, by omega⟩)]
              exact pair_ne_of_ne had1.1.symm (fun hEq => by
                have := hinj hEq; simp [Fin.ext_iff] at this)
            have hdiff := hcol _ had1.2.1 _ had2.2.1 hne_e
              ⟨f ⟨j + 1, by omega⟩, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩⟩
            by_cases hje : j % 2 = 0
            · have hodd_s : (j + 1) % 2 ≠ 0 := by omega
              simp only [hje, ↓reduceIte] at hprev
              simp only [hodd_s, ↓reduceIte]
              exact had2.2.2.resolve_right (fun hc => hdiff (hprev.trans hc.symm))
            · have hev_s : (j + 1) % 2 = 0 := by omega
              simp only [hje, ↓reduceIte] at hprev
              simp only [hev_s, ↓reduceIte]
              exact had2.2.2.resolve_left (fun hc => hdiff (hprev.trans hc.symm))
        have hlast := halt (k - 1) (by omega)
        have hev : (k - 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hlast
        have had_last := hfad ⟨k - 1, by omega⟩
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hfk] at hlast had_last
        exact hmb _ had_last.2.1 (mem_insert_of_mem (mem_singleton_self v)) hlast
      let col' := swapColor (abComp G' col a b u) a b col
      have hcol' := swapColor_proper hG'simp hcol hab u
      have hmu' : Missing G' col' u b := by
        have hsym := swapColor_missing_in_a hG'simp (Ne.symm hab) (mem_abComp_self G' col b a u)
        -- Simpler: directly show Missing G' col' u b from hma!
        intro f hf huf hcb
        have hsub : f ⊆ abComp G' col a b u := by
          intro y hy
          by_cases hyu : y = u
          · exact hyu ▸ mem_abComp_self G' col a b u
          · have heq : f = ({u, y} : B) := edge_eq_of_mem (hG'simp f hf) huf hy (Ne.symm hyu)
            -- Wait: col' f = b implies col f = a or col f = b!
            dsimp only [col', swapColor] at hcb
            by_cases hcond : f ⊆ abComp G' col a b u ∧ (col f = a ∨ col f = b)
            · exact hcond.1 hy
            · rw [if_neg hcond] at hcb
              exact abComp_closed (mem_abComp_self G' col a b u) ⟨Ne.symm hyu, heq ▸ hf, Or.inr (heq ▸ hcb)⟩
        dsimp only [col', swapColor] at hcb
        by_cases hcond : f ⊆ abComp G' col a b u ∧ (col f = a ∨ col f = b)
        · rw [if_pos hcond] at hcb
          by_cases hfa : col f = a
          · exact hma f hf huf hfa
          · rw [if_neg hfa] at hcb; exact hab hcb
        · rw [if_neg hcond] at hcb
          exact hcond ⟨hsub, Or.inr hcb⟩
      have hmv' : Missing G' col' v b := (swapColor_missing_out hv_not b).mpr hmb
      exact extend col' hcol' b hmu' hmv'

-- ============================================================
-- Section 4: Magic2 / Magic3 / Overfull-11 Reduction Lemmas
-- ============================================================

-- List edge coloring of any graph G with Delta(G) <= 2 where:
-- every vertex of degree 2 has list {0, 1, 2} and every vertex of degree 1 has >= 2 colors in {0, 1, 2}!
private lemma list_color_deg_le_two :
    ∀ n : ℕ, ∀ (G : S) (L : V → Finset (Fin 3)),
      G.card = n → IsSimpleGraph G →
      (∀ v : V, PairDegree G v ≤ 2) →
      (∀ v : V, PairDegree G v = 2 → L v = Finset.univ) →
      (∀ v : V, PairDegree G v = 1 → 2 ≤ (L v).card) →
      ∃ col : B → Fin 3,
        (∀ e ∈ G, ∀ v ∈ e, col e ∈ L v) ∧
        (∀ e1 ∈ G, ∀ e2 ∈ G, e1 ≠ e2 → (e1 ∩ e2).Nonempty → col e1 ≠ col e2) := by
  intro n
  induction n with
  | zero =>
    intro G L hG _ _ _ _
    have hemp : G = ∅ := card_eq_zero.mp hG
    subst hemp
    exact ⟨fun _ => 0, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  | succ m ih =>
    intro G L hG hsimp hdeg hL2 hL1
    have extend_edge : ∀ {u v : V}, ({u, v} : B) ∈ G → ∀ (col' : B → Fin 3),
        (∀ e ∈ G.erase {u, v}, ∀ x ∈ e, col' e ∈ L x) →
        (∀ e1 ∈ G.erase {u, v}, ∀ e2 ∈ G.erase {u, v}, e1 ≠ e2 → (e1 ∩ e2).Nonempty → col' e1 ≠ col' e2) →
        ∀ c : Fin 3, c ∈ L u → c ∈ L v →
        (∀ e ∈ G.erase {u, v}, u ∈ e → col' e ≠ c) →
        (∀ e ∈ G.erase {u, v}, v ∈ e → col' e ≠ c) →
        ∃ col : B → Fin 3,
          (∀ e ∈ G, ∀ x ∈ e, col e ∈ L x) ∧
          (∀ e1 ∈ G, ∀ e2 ∈ G, e1 ≠ e2 → (e1 ∩ e2).Nonempty → col e1 ≠ col e2) := by
      intro u v huv col' hmem' hprop' c hcu hcv hmu hmv
      refine ⟨fun e => if e = {u, v} then c else col' e, ?_, ?_⟩
      · intro e he x hxe
        dsimp only
        by_cases h1 : e = {u, v}
        · rw [if_pos h1]; rw [h1] at hxe; simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl <;> assumption
        · rw [if_neg h1]; exact hmem' e (mem_erase.mpr ⟨h1, he⟩) x hxe
      · intro e1 he1 e2 he2 hne12 hmeet hEq
        dsimp only at hEq
        by_cases h1 : e1 = {u, v}
        · have h2 : e2 ≠ {u, v} := fun h => hne12 (h1.trans h.symm)
          rw [if_pos h1, if_neg h2] at hEq
          obtain ⟨z, hz⟩ := hmeet
          have hz1 : z ∈ ({u, v} : B) := h1 ▸ (mem_inter.mp hz).1
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact hmu e2 (mem_erase.mpr ⟨h2, he2⟩) (mem_inter.mp hz).2 hEq.symm
          · exact hmv e2 (mem_erase.mpr ⟨h2, he2⟩) (mem_inter.mp hz).2 hEq.symm
        · by_cases h2 : e2 = {u, v}
          · rw [if_neg h1, if_pos h2] at hEq
            obtain ⟨z, hz⟩ := hmeet
            have hz2 : z ∈ ({u, v} : B) := h2 ▸ (mem_inter.mp hz).2
            simp only [mem_insert, mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact hmu e1 (mem_erase.mpr ⟨h1, he1⟩) (mem_inter.mp hz).1 hEq
            · exact hmv e1 (mem_erase.mpr ⟨h1, he1⟩) (mem_inter.mp hz).1 hEq
          · rw [if_neg h1, if_neg h2] at hEq
            exact hprop' e1 (mem_erase.mpr ⟨h1, he1⟩) e2 (mem_erase.mpr ⟨h2, he2⟩) hne12 hmeet hEq
    -- Check if there exists a vertex u with PairDegree G u = 1
    by_cases hdeg1 : ∃ u : V, PairDegree G u = 1
    · obtain ⟨u, hdu⟩ := hdeg1
      obtain ⟨e, heF⟩ := card_pos.mp (by change 0 < PairDegree G u; omega)
      have heG : e ∈ G := (mem_filter.mp heF).1
      have hue : u ∈ e := (mem_filter.mp heF).2
      obtain ⟨v, huv_ne, he_eq⟩ := E19H4Absorb7Pd9.ends (hsimp e heG) hue
      have huv : ({u, v} : B) ∈ G := he_eq ▸ heG
      let G' := G.erase {u, v}
      have hG'card : G'.card = m := by rw [card_erase_of_mem huv, hG]; omega
      have hG'simp : IsSimpleGraph G' := fun f hf => hsimp f (mem_of_mem_erase hf)
      have hG'deg : ∀ x, PairDegree G' x ≤ 2 := fun x =>
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg x)
      have hG'L2 : ∀ x, PairDegree G' x = 2 → L x = Finset.univ := fun x hx => by
        have hle := card_le_card (filter_subset_filter (fun f : B => x ∈ f) (erase_subset {u, v} G))
        change PairDegree G' x ≤ PairDegree G x at hle
        exact hL2 x (by have := hdeg x; omega)
      have hG'L1 : ∀ x, PairDegree G' x = 1 → 2 ≤ (L x).card := fun x hx => by
        have hle := card_le_card (filter_subset_filter (fun f : B => x ∈ f) (erase_subset {u, v} G))
        change PairDegree G' x ≤ PairDegree G x at hle
        by_cases hx2 : PairDegree G x = 2
        · rw [hL2 x hx2, card_univ, Fintype.card_fin]; omega
        · exact hL1 x (by have := hdeg x; omega)
      obtain ⟨col', hmem', hprop'⟩ := ih G' L hG'card hG'simp hG'deg hG'L2 hG'L1
      have hdu' : PairDegree G' u = 0 := by
        have h1 : PairDegree G' u + 1 = PairDegree G u := deg_erase_mem huv (mem_insert_self u {v}); omega
      have hmu : ∀ c : Fin 3, ∀ f ∈ G', u ∈ f → col' f ≠ c := fun c f hf huf => by
        have hpos : 0 < (G'.filter fun e => u ∈ e).card := card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, huf⟩⟩
        change 0 < PairDegree G' u at hpos; omega
      have hdv' : PairDegree G' v ≤ 1 := by
        have h1 : PairDegree G' v + 1 = PairDegree G v := deg_erase_mem huv (mem_insert_of_mem (mem_singleton_self v))
        have := hdeg v; omega
      by_cases hdv0 : PairDegree G' v = 0
      · -- Both u and v have deg 1 in G -> |L u| >= 2 and |L v| >= 2 -> L u ∩ L v nonempty!
        have hdv1 : PairDegree G v = 1 := by
          have h1 : PairDegree G' v + 1 = PairDegree G v := deg_erase_mem huv (mem_insert_of_mem (mem_singleton_self v)); omega
        have hlu := hL1 u hdu
        have hlv := hL1 v hdv1
        have hinter : 0 < (L u ∩ L v).card := by
          have h1 := card_union_add_card_inter (L u) (L v)
          have h2 : (L u ∪ L v).card ≤ 3 := by
            simpa [Fintype.card_fin] using card_le_univ (L u ∪ L v)
          omega
        obtain ⟨c, hc⟩ := card_pos.mp hinter
        have hmv : ∀ f ∈ G', v ∈ f → col' f ≠ c := fun f hf hvf => by
          have hpos : 0 < (G'.filter fun e => v ∈ e).card := card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, hvf⟩⟩
          change 0 < PairDegree G' v at hpos; omega
        exact extend_edge huv col' hmem' hprop' c (mem_inter.mp hc).1 (mem_inter.mp hc).2 (hmu c) hmv
      · -- PairDegree G' v = 1 -> PairDegree G v = 2 -> L v = univ!
        have hdv2 : PairDegree G v = 2 := by
          have h1 : PairDegree G' v + 1 = PairDegree G v := deg_erase_mem huv (mem_insert_of_mem (mem_singleton_self v)); omega
        let usedV := (G'.filter fun f => v ∈ f).image col'
        have husedV : usedV.card ≤ 1 := card_image_le.trans (by change PairDegree G' v ≤ 1; omega)
        have hdiff : 0 < (L u \ usedV).card := by
          have h1 := card_sdiff_add_card_inter (L u) usedV
          have h2 : (L u ∩ usedV).card ≤ 1 := (card_le_card inter_subset_right).trans husedV
          have h3 := hL1 u hdu
          omega
        obtain ⟨c, hc⟩ := card_pos.mp hdiff
        have hcu : c ∈ L u := (mem_sdiff.mp hc).1
        have hcv : c ∈ L v := by rw [hL2 v hdv2]; exact mem_univ c
        have hmv : ∀ f ∈ G', v ∈ f → col' f ≠ c := fun f hf hvf hEq =>
          (mem_sdiff.mp hc).2 (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hvf⟩, hEq⟩)
        exact extend_edge huv col' hmem' hprop' c hcu hcv (hmu c) hmv
    · -- No vertex has degree 1 -> every incident vertex has degree 2, so L u = L v = univ!
      push Not at hdeg1
      obtain ⟨e, heG⟩ := card_pos.mp (by omega : 0 < G.card)
      obtain ⟨u, v, huv_ne, rfl⟩ := card_eq_two.mp (hsimp e heG)
      have hdu2 : PairDegree G u = 2 := by
        have hpos : 0 < PairDegree G u := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heG, mem_insert_self _ _⟩⟩
        have hne1 := hdeg1 u; have hle2 := hdeg u; omega
      have hdv2 : PairDegree G v = 2 := by
        have hpos : 0 < PairDegree G v := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heG, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        have hne1 := hdeg1 v; have hle2 := hdeg v; omega
      let G' := G.erase {u, v}
      have hG'card : G'.card = m := by rw [card_erase_of_mem heG, hG]; omega
      have hG'simp : IsSimpleGraph G' := fun f hf => hsimp f (mem_of_mem_erase hf)
      have hG'deg : ∀ x, PairDegree G' x ≤ 2 := fun x =>
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg x)
      have hG'L2 : ∀ x, PairDegree G' x = 2 → L x = Finset.univ := fun x hx => by
        have hle := card_le_card (filter_subset_filter (fun f : B => x ∈ f) (erase_subset {u, v} G))
        change PairDegree G' x ≤ PairDegree G x at hle
        exact hL2 x (by have := hdeg x; omega)
      have hG'L1 : ∀ x, PairDegree G' x = 1 → 2 ≤ (L x).card := fun x hx => by
        have hle := card_le_card (filter_subset_filter (fun f : B => x ∈ f) (erase_subset {u, v} G))
        change PairDegree G' x ≤ PairDegree G x at hle
        have hne1 := hdeg1 x; have hle2 := hdeg x
        rw [hL2 x (by omega), card_univ, Fintype.card_fin]; omega
      obtain ⟨col', hmem', hprop'⟩ := ih G' L hG'card hG'simp hG'deg hG'L2 hG'L1
      let usedU := (G'.filter fun f => u ∈ f).image col'
      let usedV := (G'.filter fun f => v ∈ f).image col'
      have hu1 : usedU.card ≤ 1 := card_image_le.trans (by
        have h1 : PairDegree G' u + 1 = PairDegree G u := deg_erase_mem heG (mem_insert_self u {v}); change PairDegree G' u ≤ 1; omega)
      have hv1 : usedV.card ≤ 1 := card_image_le.trans (by
        have h1 : PairDegree G' v + 1 = PairDegree G v := deg_erase_mem heG (mem_insert_of_mem (mem_singleton_self v)); change PairDegree G' v ≤ 1; omega)
      have hfree : 0 < ((Finset.univ : Finset (Fin 3)) \ (usedU ∪ usedV)).card := by
        have h1 := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3)) (usedU ∪ usedV)
        have h2 : (usedU ∪ usedV).card ≤ 2 := (card_union_le usedU usedV).trans (by omega)
        have h3 : (Finset.univ ∩ (usedU ∪ usedV)).card ≤ 2 := (card_le_card inter_subset_right).trans h2
        rw [card_univ, Fintype.card_fin] at h1
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hfree
      have hnot := (mem_sdiff.mp hc).2
      have hcu : c ∈ L u := by rw [hL2 u hdu2]; exact mem_univ c
      have hcv : c ∈ L v := by rw [hL2 v hdv2]; exact mem_univ c
      have hmu : ∀ f ∈ G', u ∈ f → col' f ≠ c := fun f hf huf hEq =>
        hnot (mem_union_left _ (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, huf⟩, hEq⟩))
      have hmv : ∀ f ∈ G', v ∈ f → col' f ≠ c := fun f hf hvf hEq =>
        hnot (mem_union_right _ (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hvf⟩, hEq⟩))
      exact extend_edge heG col' hmem' hprop' c hcu hcv hmu hmv

-- Overfull-11 elimination: any simple graph on <= 11 vertices with > 25 edges is NOT 5-edge-colorable!
private lemma not_fiveEdgeColorable_of_overfull11 {G : S} (hsimp : IsSimpleGraph G)
    {drop : V} (hdrop : ∀ e ∈ G, drop ∉ e) (hm : 25 < G.card) : ¬ FiveEdgeColorable G := by
  rintro ⟨col, hcol⟩
  have hcls : ∀ c : Fin 5, (G.filter fun e => col e = c).card ≤ 5 := by
    intro c
    let M := G.filter fun e => col e = c
    have hdisj : Set.PairwiseDisjoint (M : Set B) id := by
      intro e1 he1 e2 he2 hne
      change Disjoint e1 e2
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have h1 := mem_filter.mp he1; have h2 := mem_filter.mp he2
      exact hcol e1 h1.1 e2 h2.1 hne (nonempty_iff_ne_empty.mpr hne_int) (h1.2.trans h2.2.symm)
    have hbi_sub : M.biUnion id ⊆ Finset.univ.erase drop := by
      intro v hv
      rcases mem_biUnion.mp hv with ⟨e, he, hve⟩
      exact mem_erase.mpr ⟨fun hEq => hdrop e (mem_filter.mp he).1 (hEq ▸ hve), mem_univ v⟩
    have hsum : 2 * M.card = (M.biUnion id).card := by
      rw [card_biUnion hdisj]
      calc 2 * M.card = ∑ _e ∈ M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ e ∈ M, e.card := sum_congr rfl fun e he => (hsimp e (mem_filter.mp he).1).symm
    have hle11 : (M.biUnion id).card ≤ 11 := by
      have := card_le_card hbi_sub
      simp only [card_erase_of_mem (mem_univ drop), card_univ, Fintype.card_fin] at this
      exact this
    change M.card ≤ 5
    omega
  have htot : G.card = ∑ c : Fin 5, (G.filter fun e => col e = c).card := by
    have h1 := card_eq_sum_card_fiberwise (f := col) (s := G) (t := Finset.univ) (fun _ _ => mem_univ _)
    exact h1
  have hsum_le : ∑ c : Fin 5, (G.filter fun e => col e = c).card ≤ ∑ _c : Fin 5, 5 :=
    sum_le_sum fun c _ => hcls c
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  omega


-- ============================================================
-- Section 5: Bipartite Δ <= 2 is 2-edge-colorable (for magic3)
-- ============================================================

private lemma bipartite_deg_le_two_twoEdgeColorable {H : S} (hsimp : IsSimpleGraph H)
    (hdeg : ∀ v : V, PairDegree H v ≤ 2)
    {side : V → Bool} (hs : ∀ u v : V, ({u, v} : B) ∈ H → side u ≠ side v) :
    ∃ col : B → Fin 5, Proper5 H col ∧ ∀ e ∈ H, col e = (0 : Fin 5) ∨ col e = (1 : Fin 5) := by
  suffices ∀ n : ℕ, ∀ G : S, G.card = n → IsSimpleGraph G → (∀ v : V, PairDegree G v ≤ 2) →
      (∀ u v : V, ({u, v} : B) ∈ G → side u ≠ side v) →
      ∃ col : B → Fin 5, Proper5 G col ∧ ∀ e ∈ G, col e = (0 : Fin 5) ∨ col e = (1 : Fin 5) from
    this H.card H rfl hsimp hdeg hs
  intro n
  induction n with
  | zero =>
    intro G hG _ _ _
    have hemp : G = ∅ := card_eq_zero.mp hG
    subst hemp
    exact ⟨fun _ => 0, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  | succ m ih =>
    intro G hG hGsimp hGdeg hGbip
    obtain ⟨e, heG⟩ := card_pos.mp (by omega : 0 < G.card)
    obtain ⟨u, v, huv_ne, rfl⟩ := card_eq_two.mp (hGsimp e heG)
    let G' := G.erase {u, v}
    have hG'card : G'.card = m := by rw [card_erase_of_mem heG, hG]; omega
    have hG'simp : IsSimpleGraph G' := fun f hf => hGsimp f (mem_of_mem_erase hf)
    have hG'deg : ∀ x, PairDegree G' x ≤ 2 := fun x =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hGdeg x)
    have hG'bip : ∀ x y, ({x, y} : B) ∈ G' → side x ≠ side y := fun x y h => hGbip x y (mem_of_mem_erase h)
    obtain ⟨col, hcol, h01⟩ := ih G' hG'card hG'simp hG'deg hG'bip
    have hdu : PairDegree G' u ≤ 1 := by
      have h1 : PairDegree G' u + 1 = PairDegree G u := deg_erase_mem heG (mem_insert_self u {v})
      have := hGdeg u; omega
    have hdv : PairDegree G' v ≤ 1 := by
      have h1 : PairDegree G' v + 1 = PairDegree G v := deg_erase_mem heG (mem_insert_of_mem (mem_singleton_self v))
      have := hGdeg v; omega
    have ex_miss : ∀ x : V, PairDegree G' x ≤ 1 →
        ∃ c : Fin 5, (c = 0 ∨ c = 1) ∧ Missing G' col x c := by
      intro x hdx
      by_cases hm0 : Missing G' col x 0
      · exact ⟨0, Or.inl rfl, hm0⟩
      · by_cases hm1 : Missing G' col x 1
        · exact ⟨1, Or.inr rfl, hm1⟩
        · exfalso
          have ⟨e0, he0, hx0, hc0⟩ : ∃ f ∈ G', x ∈ f ∧ col f = 0 := by
            by_contra h; exact hm0 fun f hf hxf hc => h ⟨f, hf, hxf, hc⟩
          have ⟨e1, he1, hx1, hc1⟩ : ∃ f ∈ G', x ∈ f ∧ col f = 1 := by
            by_contra h; exact hm1 fun f hf hxf hc => h ⟨f, hf, hxf, hc⟩
          have hne01 : e0 ≠ e1 := fun hEq => by subst hEq; rw [hc0] at hc1; exact absurd hc1 (by decide)
          have hsub : ({e0, e1} : S) ⊆ G'.filter (fun f => x ∈ f) := by
            intro f hf; simp only [mem_insert, mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact mem_filter.mpr ⟨he0, hx0⟩
            · exact mem_filter.mpr ⟨he1, hx1⟩
          have hle := card_le_card hsub
          rw [card_pair hne01] at hle
          change 2 ≤ PairDegree G' x at hle; omega
    obtain ⟨a, ha01, hma⟩ := ex_miss u hdu
    obtain ⟨b, hb01, hmb⟩ := ex_miss v hdv
    have extend : ∀ (col' : B → Fin 5), Proper5 G' col' →
        (∀ f ∈ G', col' f = 0 ∨ col' f = 1) →
        ∀ c : Fin 5, (c = 0 ∨ c = 1) → Missing G' col' u c → Missing G' col' v c →
        ∃ col2 : B → Fin 5, Proper5 G col2 ∧ ∀ f ∈ G, col2 f = 0 ∨ col2 f = 1 := by
      intro col' hcol' h01' c hc hmu hmv
      refine ⟨fun f => if f = {u, v} then c else col' f, fun e1 he1 e2 he2 hne12 hmeet hEq => ?_, fun f hf => ?_⟩
      · dsimp only at hEq
        by_cases h1 : e1 = {u, v}
        · have h2 : e2 ≠ {u, v} := fun h => hne12 (h1.trans h.symm)
          rw [if_pos h1, if_neg h2] at hEq
          obtain ⟨z, hz⟩ := hmeet
          have hz1 : z ∈ ({u, v} : B) := h1 ▸ (mem_inter.mp hz).1
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact hmu e2 (mem_erase.mpr ⟨h2, he2⟩) (mem_inter.mp hz).2 hEq.symm
          · exact hmv e2 (mem_erase.mpr ⟨h2, he2⟩) (mem_inter.mp hz).2 hEq.symm
        · by_cases h2 : e2 = {u, v}
          · rw [if_neg h1, if_pos h2] at hEq
            obtain ⟨z, hz⟩ := hmeet
            have hz2 : z ∈ ({u, v} : B) := h2 ▸ (mem_inter.mp hz).2
            simp only [mem_insert, mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact hmu e1 (mem_erase.mpr ⟨h1, he1⟩) (mem_inter.mp hz).1 hEq
            · exact hmv e1 (mem_erase.mpr ⟨h1, he1⟩) (mem_inter.mp hz).1 hEq
          · rw [if_neg h1, if_neg h2] at hEq
            exact hcol' e1 (mem_erase.mpr ⟨h1, he1⟩) e2 (mem_erase.mpr ⟨h2, he2⟩) hne12 hmeet hEq
      · by_cases hfe : f = {u, v}
        · simp [hfe, hc]
        · simp only [hfe, ↓reduceIte]; exact h01' f (mem_erase.mpr ⟨hfe, hf⟩)
    by_cases hab : a = b
    · exact extend col hcol h01 a ha01 hma (hab ▸ hmb)
    · have hv_not : v ∉ abComp G' col a b u := by
        intro hvC
        obtain ⟨k, f, hinj, hf0, hfk, hfad⟩ := exists_simple_abWalk (mem_filter.mp hvC).2
        have hfk_walk : abWalk G' col a b k u v := by
          let gf : ℕ → V := fun t => if ht : t ≤ k then f ⟨t, by omega⟩ else v
          have hw := abWalk_of_fun gf k 0 (fun t ht => by
            have h1 : t ≤ k := by omega
            have h2 : t + 1 ≤ k := by omega
            simpa only [gf, Nat.zero_add, h1, h2, ↓reduceDIte] using hfad ⟨t, ht⟩)
          have h0 : gf 0 = u := by simp only [gf, Nat.zero_le, ↓reduceDIte]; exact hf0
          have hk' : gf (0 + k) = v := by simp only [gf, Nat.zero_add, le_refl, ↓reduceDIte]; exact hfk
          rw [h0, hk'] at hw; exact hw
        have hodd : k % 2 = 1 := by
          have := (abWalk_bip_parity hG'bip hfk_walk).1
          have hne_side := hGbip u v heG
          by_contra hne1; exact hne_side (this (by omega))
        have halt : ∀ i (hi : i < k),
            col ({f ⟨i, by omega⟩, f ⟨i + 1, by omega⟩} : B) = if i % 2 = 0 then b else a := by
          intro i
          induction i with
          | zero =>
            intro hi
            have had := hfad ⟨0, hi⟩
            have hna : col ({f ⟨0, by omega⟩, f ⟨1, by omega⟩} : B) ≠ a := by
              rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hf0]
              exact hma _ (hf0 ▸ had.2.1) (mem_insert_self _ _)
            simpa using had.2.2.resolve_left hna
          | succ j ihj =>
            intro hj
            have hprev := ihj (by omega)
            have had1 := hfad ⟨j, by omega⟩
            have had2 := hfad ⟨j + 1, hj⟩
            have hne_e : ({f ⟨j, by omega⟩, f ⟨j + 1, by omega⟩} : B) ≠
                {f ⟨j + 1, by omega⟩, f ⟨j + 2, by omega⟩} := by
              rw [E19H4Absorb7Pd9.pair_comm (f ⟨j, by omega⟩)]
              exact pair_ne_of_ne had1.1.symm (fun hEq => by
                have := hinj hEq; simp [Fin.ext_iff] at this)
            have hdiff := hcol _ had1.2.1 _ had2.2.1 hne_e
              ⟨f ⟨j + 1, by omega⟩, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩⟩
            by_cases hje : j % 2 = 0
            · have hodd_s : (j + 1) % 2 ≠ 0 := by omega
              simp only [hje, ↓reduceIte] at hprev
              simp only [hodd_s, ↓reduceIte]
              exact had2.2.2.resolve_right (fun hc => hdiff (hprev.trans hc.symm))
            · have hev_s : (j + 1) % 2 = 0 := by omega
              simp only [hje, ↓reduceIte] at hprev
              simp only [hev_s, ↓reduceIte]
              exact had2.2.2.resolve_left (fun hc => hdiff (hprev.trans hc.symm))
        have hlast := halt (k - 1) (by omega)
        have hev : (k - 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hlast
        have had_last := hfad ⟨k - 1, by omega⟩
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hfk] at hlast had_last
        exact hmb _ had_last.2.1 (mem_insert_of_mem (mem_singleton_self v)) hlast
      let C := abComp G' col a b u
      let col' := swapColor C a b col
      have hcol' : Proper5 G' col' := swapColor_proper hG'simp hcol hab u
      have h01' : ∀ f ∈ G', col' f = 0 ∨ col' f = 1 := by
        intro f hf; unfold col' swapColor
        split_ifs
        · exact hb01
        · exact ha01
        · exact h01 f hf
      have hmu' : Missing G' col' u b := by
        intro f hf huf hcb
        have hsub : f ⊆ C := by
          intro y hy
          by_cases hyu : y = u
          · exact hyu ▸ mem_abComp_self G' col a b u
          · have heq : f = ({u, y} : B) := edge_eq_of_mem (hG'simp f hf) huf hy (Ne.symm hyu)
            dsimp only [col', swapColor] at hcb
            by_cases hcond : f ⊆ C ∧ (col f = a ∨ col f = b)
            · exact hcond.1 hy
            · rw [if_neg hcond] at hcb
              exact abComp_closed (mem_abComp_self G' col a b u) ⟨Ne.symm hyu, heq ▸ hf, Or.inr (heq ▸ hcb)⟩
        dsimp only [col', swapColor] at hcb
        by_cases hcond : f ⊆ C ∧ (col f = a ∨ col f = b)
        · rw [if_pos hcond] at hcb
          by_cases hfa : col f = a
          · exact hma f hf huf hfa
          · rw [if_neg hfa] at hcb; exact hab hcb
        · rw [if_neg hcond] at hcb
          exact hcond ⟨hsub, Or.inr hcb⟩
      have hmv' : Missing G' col' v b := (swapColor_missing_out hv_not b).mpr hmb
      exact extend col' hcol' h01' b hb01 hmu' hmv'

-- ============================================================
-- Section 6: Computable Checker & Tables (outside noncomputable)
-- ============================================================
end

private def popc12 (x : Nat) : Nat :=
  let a := (x &&& 0x555) + ((x >>> 1) &&& 0x555)
  let b := (a &&& 0x333) + ((a >>> 2) &&& 0x333)
  let c := (b &&& 0x0f0f) + ((b >>> 4) &&& 0x0f0f)
  (c &&& 0x00ff) + (c >>> 8)

private def get12 (m v : Nat) : Nat := (m >>> (v * 12)) &&& 0xfff
private def get5  (m v : Nat) : Nat := (m >>> (v * 5)) &&& 0x1f
private def get4  (m v : Nat) : Nat := (m >>> (v * 4)) &&& 0xf

private def set4 (m v val : Nat) : Nat :=
  let sh := v * 4
  let cur := (m >>> sh) &&& 0xf
  (m - (cur <<< sh)) ||| ((val &&& 0xf) <<< sh)

private def or5  (m v bit : Nat) : Nat := m ||| ((bit &&& 0x1f) <<< (v * 5))
private def or12 (m u v : Nat) : Nat := m ||| (1 <<< (u * 12 + v)) ||| (1 <<< (v * 12 + u))

private structure BS where
  words : List Nat
  cur : Nat
  rem : Nat

private def mkBS (ws : List Nat) : BS := ⟨ws, 0, 0⟩

private def readBits (bs : BS) (n : Nat) : Nat × BS :=
  if n <= bs.rem then
    let mask := (1 <<< n) - 1
    (bs.cur &&& mask, ⟨bs.words, bs.cur >>> n, bs.rem - n⟩)
  else
    match bs.words with
    | [] => (0, bs)
    | w :: rest =>
      let lo := bs.cur &&& ((1 <<< bs.rem) - 1)
      let need := n - bs.rem
      let hi := w &&& ((1 <<< need) - 1)
      (lo ||| (hi <<< bs.rem), ⟨rest, w >>> need, 60 - need⟩)

private def bitsForNe : Nat → Nat
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 10 | 5 => 12 | 6 => 14 | 7 => 17
  | 8 => 19 | 9 => 21 | 10 => 24 | 11 => 26 | 12 => 28 | 13 => 31 | 14 => 33
  | 15 => 35 | 16 => 38 | 17 => 40 | 18 => 42 | 19 => 45 | 20 => 47 | 21 => 49
  | 22 => 52 | 23 => 54 | 24 => 56 | 25 => 59 | 26 => 61 | 27 => 63 | 28 => 66
  | 29 => 68 | 30 => 70 | 31 => 73 | 32 => 75 | 33 => 77 | 34 => 80 | _ => 82

private def readColVal (bs : BS) (ne : Nat) : Nat × BS :=
  let nb := bitsForNe ne
  if nb <= 60 then readBits bs nb
  else
    let (lo, b1) := readBits bs 60
    let (hi, b2) := readBits b1 (nb - 60)
    (lo ||| (hi <<< 60), b2)

private def getOv54 : Nat → Nat
  | 0 => 0xf00f00f07307307c07c
  | 1 => 0x2701b03c1470c70c71781b81b8
  | 2 => 0x3601b02d1471870c71781b80f8
  | 3 => 0x20741901e01f01f01f3e03e05e05e06e0
  | 4 => 0x1b01702d01f01f11e6e05e03e06e07c0
  | 5 => 0x3414a441a20f40f20f10f1f02f01f04f0
  | 6 => 0x3214d040e20f20f40f20f1f01f01f04f0
  | 7 => 0x33044548a10f20f40f40f1f02f01f02f0
  | 8 => 0x36049140e20f40f40f20f1f01f01f02f0
  | 9 => 0x26149101e20f40f40f30e1f01f01f06e0
  | 10 => 0x2b0d103620f20f50d30e4f01f05d06e0
  | 11 => 0x2b0d103620f20f50e30d4f01f05e06d0
  | 12 => 0x270590b210f20f50e30d2f04f05e06d0
  | 13 => 0x3505a0a310f20f50d60e2f04f03d05e0
  | 14 => 0x2709307820f10f50e30d1f04f06e06d0
  | 15 => 0x1709307820f10f10f70c1f04f06e06e0
  | 16 => 0x21548307820f10f10f50e1f04f02f06e0
  | 17 => 0x6c03309310f40f60d30e4f04f03d03e0
  | 18 => 0x5c03309310f40f20f70c4f04f03e03e0
  | 19 => 0x25442309910f40f20f50e1f04f02f03e0
  | 20 => 0x26141c09310f40f40f30e2f02f01f05e0
  | 21 => 0x20747009910f20f20f30e1f04f04f05e0
  | 22 => 0x2164290d110f10f20f50e2f04f04f03e0
  | 23 => 0x2709a07120f10f50e30d2f04f06e05d0
  | 24 => 0x3a0550a310f20f50d60e4f02f05d03e0
  | 25 => 0x23144c09310f20f40f50e2f02f01f05e0
  | 26 => 0x29146401b40f20f20f50e1f02f01f05e0
  | 27 => 0x20b4540b110f20f10f30e4f02f04f05e0
  | 28 => 0x2134540a910f20f10f60e1f02f04f05e0
  | 29 => 0x21340d0f010f10f10f50e2f02f04f06e0
  | 30 => 0x3302b0d410f10f60e50d2f01f06e06d0
  | 31 => 0x2701b0f010f10f50e30d2f04f06e06d0
  | 32 => 0x330470b810f20f50e50d1f02f06e06d0
  | 33 => 0x330590a610f20f50e60d2f01f05e06d0
  | 34 => 0x330590a610f20f50d60e2f01f05d06e0
  | 35 => 0xd102e03340f40f30d50e2f02f03d05e0
  | 36 => 0xd102e03340f40f30e50d2f02f03e05d0
  | 37 => 0x330f000f20f20f60e60d1f01f05e05d0
  | 38 => 0x3303c0c310f10f60d60e2f02f05d05e0
  | 39 => 0x25141c0a310f40f10f60e2f02f01f05e0
  | 40 => 0x3c0530a310f20f50d60e4f04f03d03e0
  | 41 => 0xe101b03540f40f50e30e2f01f02f07c0
  | 42 => 0x7109601b20f40f40f70c1f02f03e05e0
  | 43 => 0x27041908710f40f40f60e2f01f01f03e0
  | 44 => 0x330590a510f20f50e60e2f01f04f07c0
  | 45 => 0x2314190c610f10f40f60e2f01f01f06e0
  | 46 => 0x23145108e10f20f40f60e1f01f01f06e0
  | 47 => 0x330330cc10f10f60d60e1f01f06d06e0
  | 48 => 0xb107100f40f20f60e60e1f01f01f07c0
  | 49 => 0x2134e001d20f20f20f50e1f01f04f05e0
  | 50 => 0x703901f01f01f21e3e03e05e05e07c0
  | 51 => 0x20c41301f01f01f01f3e05e05e03e03e0
  | 52 => 0x2901701f01f01f41e3e05e03e03e07c0
  | 53 => 0x2101f01f01f01f41e3e03e03e03e07c0
  | _ => 0



private def getCanonH5 : Nat → Nat × Nat × Nat × Nat × List Nat
  | 0 => (4, 2, 2, 0x300300c00c, [0x2310, 0x3201, 0x2301, 0x1032, 0x132, 0x1023, 0x123])
  | 1 => (5, 3, 2, 0x7007018018018, [0x34210, 0x43120, 0x43201, 0x43012, 0x43021, 0x43102, 0x34120, 0x34201, 0x34012, 0x34021, 0x34102])
  | 2 => (6, 4, 2, 0xf00f030030030030, [0x453210, 0x542310, 0x543120, 0x541230, 0x543201, 0x543012, 0x540213, 0x541320, 0x542130, 0x543021, 0x540231, 0x543102, 0x540312, 0x541203, 0x542013, 0x452310, 0x453120, 0x451230, 0x453201, 0x542301, 0x540321, 0x542031, 0x541302, 0x453012, 0x541032, 0x540132, 0x542103, 0x450213, 0x541023, 0x540123, 0x451320, 0x452130])
  | 3 => (6, 3, 3, 0x6005003030028018, [0x534120, 0x453201, 0x345012, 0x435021, 0x354102, 0x210543, 0x201453, 0x120534, 0x102354, 0x21435, 0x12345])
  | 4 => (6, 3, 3, 0x6005007038028018, [0x453201])
  | 5 => (6, 3, 3, 0x6007007038038018, [0x534210, 0x543120, 0x534120])
  | 6 => (6, 3, 3, 0x7007007038038038, [0x453210, 0x534210, 0x345210, 0x543120, 0x543201, 0x543012, 0x354210, 0x435210, 0x543021, 0x543102, 0x453120, 0x534120, 0x345120, 0x453201, 0x534201, 0x345201, 0x453012, 0x534012, 0x345012, 0x354120, 0x435120, 0x354201, 0x435201, 0x453021, 0x534021, 0x345021, 0x453102, 0x534102, 0x345102, 0x354012, 0x435012, 0x354021])
  | 7 => (7, 5, 2, 0x1f01f060060060060060, [0x5643210, 0x6534210, 0x6542310, 0x6523410, 0x6543120, 0x6541230, 0x6513240, 0x6543201, 0x6543012, 0x6540213, 0x6503214, 0x6524310, 0x6532410, 0x6541320, 0x6513420, 0x6542130, 0x6514230, 0x6523140, 0x6531240, 0x6543021, 0x6540231, 0x6503241, 0x6543102, 0x6540312, 0x6503412, 0x6541203, 0x6542013, 0x6504213, 0x6513204, 0x6523014, 0x6530214, 0x5634210])
  | 8 => (7, 4, 3, 0xc00300f050050030030, [0x6542310, 0x6543201, 0x6542301, 0x5641032, 0x5640132, 0x5641023, 0x5640123])
  | 9 => (7, 4, 3, 0xc00b007060050030030, [0x6543201, 0x6452310, 0x6452301])
  | 10 => (7, 4, 3, 0xc00b00f070050030030, [0x6543201])
  | 11 => (7, 4, 3, 0xc00f00f070070030030, [0x6453210, 0x6542310, 0x6543201, 0x6452310, 0x6453201, 0x6542301, 0x6452301])
  | 12 => (7, 4, 3, 0xe00d00b070060050030, [0x6453120, 0x5643201, 0x4563012, 0x5463021, 0x4653102])
  | 13 => (7, 4, 3, 0xe00d00f070070050030, [0x6542310, 0x5643201, 0x5642301])
  | 14 => (7, 4, 3, 0xe00f00f070070070030, [0x6453210, 0x6542310, 0x6543120, 0x6541230, 0x6541320, 0x6542130, 0x6452310, 0x6453120, 0x6451230, 0x6451320, 0x6452130])
  | 15 => (7, 4, 3, 0xf00f00f070070070070, [0x5643210, 0x6453210, 0x4563210, 0x6542310, 0x6543120, 0x6541230, 0x6543201, 0x6543012, 0x6540213, 0x4653210, 0x5463210, 0x6541320, 0x6542130, 0x6543021, 0x6540231, 0x6543102, 0x6540312, 0x6541203, 0x6542013, 0x5642310, 0x6452310, 0x4562310, 0x5643120, 0x6453120, 0x4563120, 0x5641230, 0x6451230, 0x4561230, 0x5643201, 0x6453201, 0x4563201, 0x6542301])
  | 16 => (8, 5, 3, 0x1801f01f0e00e0060060060, [0x75643210, 0x76534210, 0x76543120, 0x76543201, 0x76543012, 0x76543021, 0x76543102, 0x75634210, 0x75643120, 0x76534120, 0x75643201, 0x76534201, 0x75643012, 0x76534012, 0x75643021, 0x76534021, 0x75643102, 0x76534102, 0x75634120, 0x75634201, 0x75634012, 0x75634021, 0x75634102])
  | 17 => (8, 5, 3, 0x1c01b01f0e00e00a0060060, [0x76534210, 0x76543201, 0x76534201])
  | 18 => (8, 5, 3, 0x1c01f01f0e00e00e0060060, [0x75643210, 0x76534210, 0x76542310, 0x76523410, 0x76543201, 0x76524310, 0x76532410, 0x75634210, 0x75642310, 0x75623410, 0x75643201, 0x76534201, 0x76542301, 0x76523401, 0x75624310, 0x75632410, 0x76524301, 0x76532401, 0x75634201, 0x75642301, 0x75623401, 0x75624301, 0x75632401])
  | 19 => (8, 5, 3, 0x1e01d01b0e00e00c00a0060, [0x76534210, 0x75643120, 0x67543201, 0x56743012, 0x75634120, 0x67534201, 0x65743021, 0x57643102, 0x56734012, 0x65734021, 0x57634102])
  | 20 => (8, 5, 3, 0x1e01d01f0e00e00e00a0060, [0x76534210, 0x76542310, 0x76523410, 0x76524310, 0x76532410, 0x67543201, 0x67534201, 0x67542301, 0x67523401, 0x67524301, 0x67532401])
  | 21 => (8, 5, 3, 0x1e01f01f0e00e00e00e0060, [0x75643210, 0x76534210, 0x76542310, 0x76523410, 0x76543120, 0x76541230, 0x76513240, 0x76524310, 0x76532410, 0x76541320, 0x76513420, 0x76542130, 0x76514230, 0x76523140, 0x76531240, 0x75634210, 0x75642310, 0x75623410, 0x75643120, 0x76534120, 0x76514320, 0x76531420, 0x76524130, 0x75641230, 0x76521430, 0x76512430, 0x76532140, 0x75613240, 0x76521340, 0x76512340, 0x75624310, 0x75632410])
  | 22 => (8, 5, 3, 0x1f01f01f0e00e00e00e00e0, [0x67543210, 0x75643210, 0x56743210, 0x76534210, 0x76542310, 0x76523410, 0x76543120, 0x76541230, 0x76513240, 0x76543201, 0x76543012, 0x76540213, 0x76503214, 0x57643210, 0x65743210, 0x76524310, 0x76532410, 0x76541320, 0x76513420, 0x76542130, 0x76514230, 0x76523140, 0x76531240, 0x76543021, 0x76540231, 0x76503241, 0x76543102, 0x76540312, 0x76503412, 0x76541203, 0x76542013, 0x76504213])
  | 23 => (8, 4, 4, 0xc00c00f00f0f00f0030030, [0x67543210, 0x76453210, 0x76542310, 0x76543201, 0x67453210, 0x67542310, 0x76452310, 0x67543201, 0x76453201, 0x76542301, 0x67452310, 0x67453201, 0x67542301, 0x76452301, 0x67452301])
  | 24 => (8, 4, 4, 0xc00e00d00f0f00f0050030, [0x76542310, 0x75643201, 0x75642301])
  | 25 => (8, 4, 4, 0xc00a00f00f0f00b0070030, [0x76453210, 0x67543120, 0x67453120])
  | 26 => (8, 4, 4, 0xc00e00b00f0f00d0070030, [])
  | 27 => (8, 4, 4, 0xc00e00f00f0f00f0070030, [0x76453210, 0x76542310, 0x76452310])
  | 28 => (8, 4, 4, 0xe00e00d00d0f00f00c0030, [0x67543210, 0x76453210, 0x76542310, 0x67453210, 0x67542310, 0x76452310, 0x67452310, 0x54763201, 0x45763201, 0x54673201, 0x45673201, 0x54762301, 0x45762301, 0x54672301, 0x45672301])
  | 29 => (8, 4, 4, 0xe00e00d00b0f00e00d0030, [0x67543210, 0x76453120, 0x67453120])
  | 30 => (8, 4, 4, 0xe00e00d00f0f00f00d0030, [0x67543210, 0x76542310, 0x67542310])
  | 31 => (8, 4, 4, 0xe00e00f00f0f00f00f0030, [0x67543210, 0x76453210, 0x76542310, 0x76543120, 0x76541230, 0x76541320, 0x76542130, 0x67453210, 0x67542310, 0x76452310, 0x67543120, 0x76453120, 0x67541230, 0x76451230, 0x67541320, 0x76451320, 0x67542130, 0x76452130, 0x67452310, 0x67453120, 0x67451230, 0x67451320, 0x67452130])
  | 32 => (8, 4, 4, 0xe00e00900f0f00d00d0030, [0x67543210, 0x76543120, 0x67543120])
  | 33 => (8, 4, 4, 0xc00300f00f0b00b0070070, [0x76453210, 0x76542310, 0x76543201, 0x76452310, 0x76453201, 0x76542301, 0x76452301, 0x67541032, 0x67540132, 0x67541023, 0x67540123, 0x67451032, 0x67450132, 0x67451023, 0x67450123])
  | 34 => (8, 4, 4, 0xc00b00700f0d00b0070070, [0x76543201, 0x75642310, 0x75642301])
  | 35 => (8, 4, 4, 0xc00b00f00f0f00b0070070, [0x76453210, 0x76543201, 0x76453201])
  | 36 => (8, 4, 4, 0xc00f00f00f0f00f0070070, [0x75643210, 0x76453210, 0x74563210, 0x76542310, 0x76543201, 0x74653210, 0x75463210, 0x75642310, 0x76452310, 0x74562310, 0x75643201, 0x76453201, 0x74563201, 0x76542301, 0x74652310, 0x75462310, 0x74653201, 0x75463201, 0x75642301, 0x76452301, 0x74562301, 0x74652301, 0x75462301])
  | 37 => (8, 4, 4, 0xe00d00b0070e00d00b0070, [0x76452310, 0x75643120, 0x74561230, 0x67543201, 0x56743012, 0x46570213, 0x75461320, 0x74652130, 0x65743021, 0x64570231, 0x57643102, 0x56470312, 0x47561203, 0x46752013, 0x67452301, 0x65470321, 0x64752031, 0x57461302, 0x54761032, 0x54670132, 0x47652103, 0x45761023, 0x45670123, 0x32107654, 0x32016754, 0x31207564, 0x31025764, 0x30216574, 0x30125674, 0x23107645, 0x23016745, 0x21307465])
  | 38 => (8, 4, 4, 0xe00d00b00f0f00d00b0070, [0x75643120, 0x67543201, 0x56743012, 0x65743021, 0x57643102])
  | 39 => (8, 4, 4, 0xe00d00f00f0f00f00b0070, [0x76453210, 0x76542310, 0x76452310, 0x67543201, 0x67453201, 0x67542301, 0x67452301])
  | 40 => (8, 4, 4, 0xe00f00f00f0f00f00f0070, [0x75643210, 0x76453210, 0x74563210, 0x76542310, 0x76543120, 0x76541230, 0x74653210, 0x75463210, 0x76541320, 0x76542130, 0x75642310, 0x76452310, 0x74562310, 0x75643120, 0x76453120, 0x74563120, 0x75641230, 0x76451230, 0x74561230, 0x74652310, 0x75462310, 0x74653120, 0x75463120, 0x75641320, 0x76451320, 0x74561320, 0x75642130, 0x76452130, 0x74562130, 0x74651230, 0x75461230, 0x74651320])
  | 41 => (8, 4, 4, 0xf00f00f00f0f00f00f00f0, [0x67543210, 0x75643210, 0x56743210, 0x76453210, 0x74563210, 0x46573210, 0x76542310, 0x76543120, 0x76541230, 0x76543201, 0x76543012, 0x76540213, 0x57643210, 0x65743210, 0x74653210, 0x46753210, 0x75463210, 0x47563210, 0x56473210, 0x64573210, 0x76541320, 0x76542130, 0x76543021, 0x76540231, 0x76543102, 0x76540312, 0x76541203, 0x76542013, 0x67453210, 0x47653210, 0x64753210, 0x57463210])
  | 42 => (9, 5, 4, 0x1c01e01f01f1e01e01e00e0060, [0x875643210, 0x876534210, 0x876542310, 0x876523410, 0x876524310, 0x876532410, 0x875634210, 0x875642310, 0x875623410, 0x875624310, 0x875632410])
  | 43 => (9, 5, 4, 0x1e01e01d01f1e01e01e01a0060, [0x786543210, 0x876534210, 0x876542310, 0x876523410, 0x876524310, 0x876532410, 0x786534210, 0x786542310, 0x786523410, 0x786524310, 0x786532410])
  | 44 => (9, 5, 4, 0x1e01e01f01f1e01e01e01e0060, [0x786543210, 0x875643210, 0x876534210, 0x876542310, 0x876523410, 0x876543120, 0x876541230, 0x876513240, 0x876524310, 0x876532410, 0x876541320, 0x876513420, 0x876542130, 0x876514230, 0x876523140, 0x876531240, 0x785643210, 0x786534210, 0x875634210, 0x786542310, 0x875642310, 0x786523410, 0x875623410, 0x786543120, 0x875643120, 0x876534120, 0x876514320, 0x876531420, 0x876524130, 0x786541230, 0x875641230, 0x876521430])
  | 45 => (9, 5, 4, 0x1801f01f01f1e01e00e00e00e0, [0x867543210, 0x875643210, 0x856743210, 0x876534210, 0x876543120, 0x876543201, 0x876543012, 0x857643210, 0x865743210, 0x876543021, 0x876543102, 0x867534210, 0x875634210, 0x856734210, 0x867543120, 0x875643120, 0x856743120, 0x876534120, 0x867543201, 0x875643201, 0x856743201, 0x876534201, 0x867543012, 0x875643012, 0x856743012, 0x876534012, 0x857634210, 0x865734210, 0x857643120, 0x865743120, 0x857643201, 0x865743201])
  | 46 => (9, 5, 4, 0x1c01b01f01f1e01e01600e00e0, [0x875643210, 0x876534210, 0x876543201, 0x875634210, 0x875643201, 0x876534201, 0x875634201])
  | 47 => (9, 5, 4, 0x1c01f01f01f1e01e01e00e00e0, [0x867543210, 0x875643210, 0x856743210, 0x876534210, 0x876542310, 0x876523410, 0x876543201, 0x857643210, 0x865743210, 0x876524310, 0x876532410, 0x867534210, 0x875634210, 0x856734210, 0x867542310, 0x875642310, 0x856742310, 0x867523410, 0x875623410, 0x856723410, 0x867543201, 0x875643201, 0x856743201, 0x876534201, 0x876542301, 0x876523401, 0x857634210, 0x865734210, 0x857642310, 0x865742310, 0x867524310, 0x875624310])
  | 48 => (9, 5, 4, 0x1e01d01b01f1e01e01a01600e0, [0x876534210, 0x867543120, 0x786543201, 0x678543012, 0x867534120, 0x786534201, 0x768543021, 0x687543102, 0x678534012, 0x768534021, 0x687534102])
  | 49 => (9, 5, 4, 0x1e01d01f01f1e01e01e01600e0, [0x875643210, 0x876534210, 0x876542310, 0x876523410, 0x876524310, 0x876532410, 0x875634210, 0x875642310, 0x875623410, 0x786543201, 0x875624310, 0x875632410, 0x785643201, 0x786534201, 0x786542301, 0x786523401, 0x786524301, 0x786532401, 0x785634201, 0x785642301, 0x785623401, 0x785624301, 0x785632401])
  | 50 => (9, 5, 4, 0x1e01f01f01f1e01e01e01e00e0, [0x867543210, 0x875643210, 0x856743210, 0x876534210, 0x876542310, 0x876523410, 0x876543120, 0x876541230, 0x876513240, 0x857643210, 0x865743210, 0x876524310, 0x876532410, 0x876541320, 0x876513420, 0x876542130, 0x876514230, 0x876523140, 0x876531240, 0x867534210, 0x875634210, 0x856734210, 0x867542310, 0x875642310, 0x856742310, 0x867523410, 0x875623410, 0x856723410, 0x867543120, 0x875643120, 0x856743120, 0x876534120])
  | 51 => (9, 5, 4, 0x1f01f01f01f1e01e01e01e01e0, [0x786543210, 0x867543210, 0x678543210, 0x875643210, 0x856743210, 0x576843210, 0x876534210, 0x876542310, 0x876523410, 0x876543120, 0x876541230, 0x876513240, 0x876543201, 0x876543012, 0x876540213, 0x876503214, 0x687543210, 0x768543210, 0x857643210, 0x578643210, 0x865743210, 0x586743210, 0x675843210, 0x756843210, 0x876524310, 0x876532410, 0x876541320, 0x876513420, 0x876542130, 0x876514230, 0x876523140, 0x876531240])
  | 52 => (10, 5, 5, 0x1c01e01e01f01f3e03e03e01e0060, [0x9786543210, 0x9875643210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876524310, 0x9876532410, 0x9785643210, 0x9786534210, 0x9875634210, 0x9786542310, 0x9875642310, 0x9786523410, 0x9875623410, 0x9786524310, 0x9875624310, 0x9786532410, 0x9875632410, 0x9785634210, 0x9785642310, 0x9785623410, 0x9785624310, 0x9785632410])
  | 53 => (10, 5, 5, 0x1e01e01e01d01f3e03e03e03a0060, [0x8976543210, 0x9786543210, 0x7896543210, 0x9876534210, 0x9876542310, 0x9876523410, 0x7986543210, 0x8796543210, 0x9876524310, 0x9876532410, 0x8976534210, 0x9786534210, 0x7896534210, 0x8976542310, 0x9786542310, 0x7896542310, 0x8976523410, 0x9786523410, 0x7896523410, 0x7986534210, 0x8796534210, 0x7986542310, 0x8796542310, 0x8976524310, 0x9786524310, 0x7896524310, 0x8976532410, 0x9786532410, 0x7896532410, 0x7986523410, 0x8796523410, 0x7986524310])
  | 54 => (10, 5, 5, 0x1e01e01e01f01f3e03e03e03e0060, [0x8976543210, 0x9786543210, 0x7896543210, 0x9875643210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876543120, 0x9876541230, 0x9876513240, 0x7986543210, 0x8796543210, 0x9876524310, 0x9876532410, 0x9876541320, 0x9876513420, 0x9876542130, 0x9876514230, 0x9876523140, 0x9876531240, 0x8975643210, 0x9785643210, 0x7895643210, 0x8976534210, 0x9786534210, 0x7896534210, 0x9875634210, 0x8976542310, 0x9786542310, 0x7896542310, 0x9875642310, 0x8976523410])
  | 55 => (10, 5, 5, 0x1c01c01f01f01f3e03e03e00e00e0, [0x8976543210, 0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876543201, 0x9857643210, 0x9865743210, 0x9876524310, 0x9876532410, 0x8967543210, 0x8975643210, 0x8956743210, 0x8976534210, 0x9867534210, 0x9875634210, 0x9856734210, 0x8976542310, 0x9867542310, 0x9875642310, 0x9856742310, 0x8976523410, 0x9867523410, 0x9875623410, 0x9856723410, 0x8976543201, 0x9867543201, 0x9875643201, 0x9856743201, 0x9876534201])
  | 56 => (10, 5, 5, 0x1c01e01d01f01f3e03e03e01600e0, [0x9875643210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876524310, 0x9876532410, 0x9875634210, 0x9875642310, 0x9875623410, 0x9786543201, 0x9875624310, 0x9875632410, 0x9785643201, 0x9786534201, 0x9786542301, 0x9786523401, 0x9786524301, 0x9786532401, 0x9785634201, 0x9785642301, 0x9785623401, 0x9785624301, 0x9785632401])
  | 57 => (10, 5, 5, 0x1801e01f01f01f3e03e01e01e00e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9876543120, 0x9857643210, 0x9865743210, 0x9867534210, 0x9875634210, 0x9856734210, 0x9867543120, 0x9875643120, 0x9856743120, 0x9876534120, 0x9857634210, 0x9865734210, 0x9857643120, 0x9865743120, 0x9867534120, 0x9875634120, 0x9856734120, 0x9857634120, 0x9865734120])
  | 58 => (10, 5, 5, 0x1c01a01f01f01f3e03e02e01e00e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9857643210, 0x9865743210, 0x9867534210, 0x9875634210, 0x9856734210, 0x8976543120, 0x9857634210, 0x9865734210, 0x8967543120, 0x8975643120, 0x8956743120, 0x8976534120, 0x8957643120, 0x8965743120, 0x8967534120, 0x8975634120, 0x8956734120, 0x8957634120, 0x8965734120])
  | 59 => (10, 5, 5, 0x1c01e01b01f01f3e03e03601e00e0, [0x9875643210, 0x9876534210, 0x9875634210])
  | 60 => (10, 5, 5, 0x1c01e01f01f01f3e03e03e01e00e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9857643210, 0x9865743210, 0x9876524310, 0x9876532410, 0x9867534210, 0x9875634210, 0x9856734210, 0x9867542310, 0x9875642310, 0x9856742310, 0x9867523410, 0x9875623410, 0x9856723410, 0x9857634210, 0x9865734210, 0x9857642310, 0x9865742310, 0x9867524310, 0x9875624310, 0x9856724310, 0x9867532410, 0x9875632410, 0x9856732410, 0x9857623410, 0x9865723410, 0x9857624310])
  | 61 => (10, 5, 5, 0x1e01e01d01d01f3e03e03e03200e0, [0x8976543210, 0x9867543210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876524310, 0x9876532410, 0x8967543210, 0x8976534210, 0x9867534210, 0x8976542310, 0x9867542310, 0x8976523410, 0x9867523410, 0x8976524310, 0x9867524310, 0x8976532410, 0x9867532410, 0x8967534210, 0x8967542310, 0x8967523410, 0x7698543201, 0x6798543201, 0x7689543201, 0x6789543201, 0x8967524310, 0x8967532410, 0x7698534201, 0x6798534201, 0x7689534201, 0x6789534201, 0x7698542301])
  | 62 => (10, 5, 5, 0x1e01e01d01b01f3e03e03a03600e0, [0x8976543210, 0x9876534210, 0x8976534210, 0x9867543120, 0x8967543120, 0x9867534120, 0x8967534120])
  | 63 => (10, 5, 5, 0x1e01e01d01f01f3e03e03e03600e0, [0x8976543210, 0x9875643210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876524310, 0x9876532410, 0x8975643210, 0x8976534210, 0x9875634210, 0x8976542310, 0x9875642310, 0x8976523410, 0x9875623410, 0x8976524310, 0x9875624310, 0x8976532410, 0x9875632410, 0x8975634210, 0x8975642310, 0x8975623410, 0x8975624310, 0x8975632410])
  | 64 => (10, 5, 5, 0x1e01e01f01f01f3e03e03e03e00e0, [0x8976543210, 0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876543120, 0x9876541230, 0x9876513240, 0x9857643210, 0x9865743210, 0x9876524310, 0x9876532410, 0x9876541320, 0x9876513420, 0x9876542130, 0x9876514230, 0x9876523140, 0x9876531240, 0x8967543210, 0x8975643210, 0x8956743210, 0x8976534210, 0x9867534210, 0x9875634210, 0x9856734210, 0x8976542310, 0x9867542310, 0x9875642310, 0x9856742310, 0x8976523410])
  | 65 => (10, 5, 5, 0x1801701f01f01f3e02e01e01e01e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876543120, 0x9876543201, 0x9876543012, 0x9857643210, 0x9865743210, 0x9876543021, 0x9876543102, 0x9867543120, 0x9875643120, 0x9856743120, 0x9867543201, 0x9875643201, 0x9856743201, 0x9867543012, 0x9875643012, 0x9856743012, 0x9857643120, 0x9865743120, 0x9857643201, 0x9865743201, 0x9867543021, 0x9875643021, 0x9856743021, 0x9867543102, 0x9875643102, 0x9856743102, 0x9857643012, 0x9865743012, 0x9857643021])
  | 66 => (10, 5, 5, 0x1801f01f01f01f3e03e01e01e01e0, [0x9786543210, 0x9867543210, 0x9678543210, 0x9875643210, 0x9856743210, 0x9576843210, 0x9876534210, 0x9876543120, 0x9876543201, 0x9876543012, 0x9687543210, 0x9768543210, 0x9857643210, 0x9578643210, 0x9865743210, 0x9586743210, 0x9675843210, 0x9756843210, 0x9876543021, 0x9876543102, 0x9785643210, 0x9587643210, 0x9758643210, 0x9685743210, 0x9658743210, 0x9568743210, 0x9765843210, 0x9657843210, 0x9567843210, 0x9786534210, 0x9867534210, 0x9678534210])
  | 67 => (10, 5, 5, 0x1e01e01901f01f3e03e03603600e0, [0x8976543210, 0x9875643210, 0x9876534210, 0x9876543120, 0x8975643210, 0x8976534210, 0x9875634210, 0x8976543120, 0x9875643120, 0x9876534120, 0x8975634210, 0x8975643120, 0x8976534120, 0x9875634120, 0x8975634120])
  | 68 => (10, 5, 5, 0x1c01301f01f01f3e02e02e01e01e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876542310, 0x9876543201, 0x9857643210, 0x9865743210, 0x9867542310, 0x9875642310, 0x9856742310, 0x9867543201, 0x9875643201, 0x9856743201, 0x9876542301, 0x9857642310, 0x9865742310, 0x9857643201, 0x9865743201, 0x9867542301, 0x9875642301, 0x9856742301, 0x8976541032, 0x8976540132, 0x8976541023, 0x8976540123, 0x9857642301, 0x9865742301, 0x8967541032, 0x8975641032, 0x8956741032, 0x8967540132, 0x8975640132])
  | 69 => (10, 5, 5, 0x1c01b01701f01f3e03602e01e01e0, [0x9875643210, 0x9876543201, 0x9786542310, 0x9875643201, 0x9785642310, 0x9786542301, 0x9785642301])
  | 70 => (10, 5, 5, 0x1c01b01f01f01f3e03e02e01e01e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9876543201, 0x9857643210, 0x9865743210, 0x9867534210, 0x9875634210, 0x9856734210, 0x9867543201, 0x9875643201, 0x9856743201, 0x9876534201, 0x9857634210, 0x9865734210, 0x9857643201, 0x9865743201, 0x9867534201, 0x9875634201, 0x9856734201, 0x9857634201, 0x9865734201])
  | 71 => (10, 5, 5, 0x1c01f01f01f01f3e03e03e01e01e0, [0x9786543210, 0x9867543210, 0x9678543210, 0x9875643210, 0x9856743210, 0x9576843210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876543201, 0x9687543210, 0x9768543210, 0x9857643210, 0x9578643210, 0x9865743210, 0x9586743210, 0x9675843210, 0x9756843210, 0x9876524310, 0x9876532410, 0x9785643210, 0x9587643210, 0x9758643210, 0x9685743210, 0x9658743210, 0x9568743210, 0x9765843210, 0x9657843210, 0x9567843210, 0x9786534210, 0x9867534210, 0x9678534210])
  | 72 => (10, 5, 5, 0x1e01d01b01701f3e03a03602e01e0, [0x9867542310, 0x9786543120, 0x9678541230, 0x8976543201, 0x7896543012, 0x6879540213, 0x9768541320, 0x9687542130, 0x8796543021, 0x8679540231, 0x7986543102, 0x7869540312, 0x6978541203, 0x6897542013, 0x8967542301, 0x8769540321, 0x8697542031, 0x7968541302, 0x7698541032, 0x7689540132, 0x6987542103, 0x6798541023, 0x6789540123])
  | 73 => (10, 5, 5, 0x1e01d01b01f01f3e03e03602e01e0, [0x9875643210, 0x9876534210, 0x9875634210, 0x9786543120, 0x8976543201, 0x7896543012, 0x9785643120, 0x9786534120, 0x8975643201, 0x8976534201, 0x8796543021, 0x7986543102, 0x7895643012, 0x7896534012, 0x9785634120, 0x8975634201, 0x8795643021, 0x8796534021, 0x7985643102, 0x7986534102, 0x7895634012, 0x8795634021, 0x7985634102])
  | 74 => (10, 5, 5, 0x1e01d01f01f01f3e03e03e02e01e0, [0x9867543210, 0x9875643210, 0x9856743210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9857643210, 0x9865743210, 0x9876524310, 0x9876532410, 0x9867534210, 0x9875634210, 0x9856734210, 0x9867542310, 0x9875642310, 0x9856742310, 0x9867523410, 0x9875623410, 0x9856723410, 0x8976543201, 0x9857634210, 0x9865734210, 0x9857642310, 0x9865742310, 0x9867524310, 0x9875624310, 0x9856724310, 0x9867532410, 0x9875632410, 0x9856732410, 0x9857623410, 0x9865723410])
  | 75 => (10, 5, 5, 0x1e01f01f01f01f3e03e03e03e01e0, [0x9786543210, 0x9867543210, 0x9678543210, 0x9875643210, 0x9856743210, 0x9576843210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876543120, 0x9876541230, 0x9876513240, 0x9687543210, 0x9768543210, 0x9857643210, 0x9578643210, 0x9865743210, 0x9586743210, 0x9675843210, 0x9756843210, 0x9876524310, 0x9876532410, 0x9876541320, 0x9876513420, 0x9876542130, 0x9876514230, 0x9876523140, 0x9876531240, 0x9785643210, 0x9587643210, 0x9758643210, 0x9685743210])
  | 76 => (10, 5, 5, 0x1f01f01f01f01f3e03e03e03e03e0, [0x8976543210, 0x9786543210, 0x7896543210, 0x9867543210, 0x9678543210, 0x6879543210, 0x9875643210, 0x9856743210, 0x9576843210, 0x5876943210, 0x9876534210, 0x9876542310, 0x9876523410, 0x9876543120, 0x9876541230, 0x9876513240, 0x9876543201, 0x9876543012, 0x9876540213, 0x9876503214, 0x7986543210, 0x8796543210, 0x9687543210, 0x6897543210, 0x9768543210, 0x6978543210, 0x7869543210, 0x8679543210, 0x9857643210, 0x9578643210, 0x5879643210, 0x9865743210])
  | _ => (0, 0, 0, 0, [])

private def cids0 : List Nat := [0, 4, 9, 15, 22, 25, 27, 33, 36, 43, 45, 49, 50, 52, 53, 54, 55, 57, 65, 66, 67, 70, 76]
private def cids1 : List Nat := [5, 7, 8, 11, 16, 19, 24, 28, 31, 32, 35, 38, 40, 47, 61, 71, 72, 73, 74]
private def cids2 : List Nat := [1, 2, 6, 10, 12, 23, 30, 34, 37, 46, 48, 51, 56, 60, 63, 69, 75]
private def cids3 : List Nat := [3, 13, 14, 17, 18, 20, 21, 26, 29, 39, 41, 42, 44, 58, 59, 62, 64, 68]

private def raw92Table : List (Nat × Nat × Nat × List Nat × Nat × Nat) := [
  (4, 2, 2, [3, 3], 0, 0x3210),
  (5, 3, 2, [3, 3, 3], 1, 0x43210),
  (6, 4, 2, [3, 3, 3, 3], 2, 0x543210),
  (6, 3, 3, [7, 7, 7], 6, 0x543210),
  (6, 3, 3, [7, 7, 3], 5, 0x543021),
  (6, 3, 3, [7, 5, 3], 4, 0x453102),
  (6, 3, 3, [6, 5, 3], 3, 0x345210),
  (7, 5, 2, [3, 3, 3, 3, 3], 7, 0x6543210),
  (7, 4, 3, [7, 7, 7, 7], 15, 0x6543210),
  (7, 4, 3, [7, 7, 7, 3], 14, 0x6540321),
  (7, 4, 3, [7, 7, 5, 3], 13, 0x5641032),
  (7, 4, 3, [7, 7, 3, 3], 11, 0x6541032),
  (7, 4, 3, [7, 6, 5, 3], 12, 0x4562103),
  (7, 4, 3, [7, 5, 3, 3], 10, 0x6541023),
  (7, 4, 3, [6, 5, 3, 3], 9, 0x6451032),
  (7, 4, 3, [5, 5, 3, 3], 8, 0x5643210),
  (8, 5, 3, [7, 7, 7, 7, 7], 22, 0x76543210),
  (8, 5, 3, [7, 7, 7, 7, 3], 21, 0x76504321),
  (8, 5, 3, [7, 7, 7, 5, 3], 20, 0x67510432),
  (8, 5, 3, [7, 7, 7, 3, 3], 18, 0x76510432),
  (8, 5, 3, [7, 7, 6, 5, 3], 19, 0x56721043),
  (8, 5, 3, [7, 7, 5, 3, 3], 17, 0x76510243),
  (8, 5, 3, [7, 7, 3, 3, 3], 16, 0x76521043),
  (8, 4, 4, [15, 15, 15, 15], 41, 0x76543210),
  (8, 4, 4, [15, 15, 15, 7], 40, 0x76540321),
  (8, 4, 4, [15, 15, 15, 3], 31, 0x76540321),
  (8, 4, 4, [15, 15, 13, 3], 30, 0x76540132),
  (8, 4, 4, [15, 15, 12, 3], 28, 0x54761032),
  (8, 4, 4, [15, 15, 11, 7], 39, 0x67541032),
  (8, 4, 4, [15, 15, 11, 5], 30, 0x75640132),
  (8, 4, 4, [15, 15, 10, 5], 28, 0x57461032),
  (8, 4, 4, [15, 15, 9, 7], 30, 0x57641032),
  (8, 4, 4, [15, 15, 9, 6], 28, 0x57641032),
  (8, 4, 4, [15, 15, 7, 7], 31, 0x3217654),
  (8, 4, 4, [15, 15, 7, 3], 27, 0x76540132),
  (8, 4, 4, [15, 15, 5, 3], 24, 0x75641032),
  (8, 4, 4, [15, 15, 3, 3], 23, 0x76541032),
  (8, 4, 4, [15, 14, 13, 3], 29, 0x76450213),
  (8, 4, 4, [15, 14, 11, 5], 29, 0x74650213),
  (8, 4, 4, [15, 14, 9, 7], 29, 0x47652013),
  (8, 4, 4, [15, 13, 11, 7], 38, 0x56742103),
  (8, 4, 4, [15, 13, 11, 6], 29, 0x74560213),
  (8, 4, 4, [15, 13, 10, 7], 29, 0x47562013),
  (8, 4, 4, [15, 13, 7, 3], 26, 0x76540123),
  (8, 4, 4, [15, 12, 11, 7], 29, 0x45762103),
  (8, 4, 4, [15, 11, 7, 7], 30, 0x1327654),
  (8, 4, 4, [15, 11, 7, 5], 26, 0x75640123),
  (8, 4, 4, [15, 11, 7, 3], 24, 0x1327654),
  (8, 4, 4, [15, 9, 7, 7], 32, 0x57642103),
  (8, 4, 4, [14, 13, 11, 7], 37, 0x45673210),
  (8, 4, 4, [13, 11, 7, 7], 29, 0x1237654),
  (8, 4, 4, [11, 11, 7, 7], 28, 0x1327654),
  (9, 5, 4, [15, 15, 15, 15, 15], 51, 0x876543210),
  (9, 5, 4, [15, 15, 15, 15, 7], 50, 0x876504321),
  (9, 5, 4, [15, 15, 15, 15, 3], 44, 0x876504321),
  (9, 5, 4, [15, 15, 15, 13, 3], 43, 0x876501432),
  (9, 5, 4, [15, 15, 15, 11, 7], 49, 0x786510432),
  (9, 5, 4, [15, 15, 15, 11, 5], 43, 0x867501432),
  (9, 5, 4, [15, 15, 15, 9, 7], 43, 0x687510432),
  (9, 5, 4, [15, 15, 15, 7, 7], 47, 0x876510432),
  (9, 5, 4, [15, 15, 15, 7, 3], 42, 0x876501432),
  (9, 5, 4, [15, 15, 13, 11, 7], 48, 0x678521043),
  (9, 5, 4, [15, 15, 11, 7, 7], 46, 0x876510243),
  (9, 5, 4, [15, 15, 7, 7, 7], 45, 0x876521043),
  (10, 5, 5, [31, 31, 31, 31, 15], 75, 0x9876504321),
  (10, 5, 5, [31, 31, 31, 31, 7], 64, 0x9876504321),
  (10, 5, 5, [31, 31, 31, 27, 7], 63, 0x9876501432),
  (10, 5, 5, [31, 31, 31, 25, 7], 61, 0x7698510432),
  (10, 5, 5, [31, 31, 31, 23, 15], 74, 0x8976510432),
  (10, 5, 5, [31, 31, 31, 23, 11], 63, 0x9786501432),
  (10, 5, 5, [31, 31, 31, 21, 11], 61, 0x7968510432),
  (10, 5, 5, [31, 31, 31, 19, 15], 63, 0x7986510432),
  (10, 5, 5, [31, 31, 31, 19, 13], 61, 0x7986510432),
  (10, 5, 5, [31, 31, 31, 15, 15], 64, 0x432198765),
  (10, 5, 5, [31, 31, 31, 15, 7], 60, 0x9876501432),
  (10, 5, 5, [31, 31, 31, 11, 7], 56, 0x9786510432),
  (10, 5, 5, [31, 31, 31, 7, 7], 55, 0x9876510432),
  (10, 5, 5, [31, 31, 29, 27, 7], 62, 0x9867502143),
  (10, 5, 5, [31, 31, 29, 23, 11], 62, 0x9687502143),
  (10, 5, 5, [31, 31, 29, 19, 15], 62, 0x6987520143),
  (10, 5, 5, [31, 31, 27, 23, 15], 73, 0x7896521043),
  (10, 5, 5, [31, 31, 27, 23, 13], 62, 0x9678502143),
  (10, 5, 5, [31, 31, 27, 21, 15], 62, 0x6978520143),
  (10, 5, 5, [31, 31, 27, 15, 7], 59, 0x9876501243),
  (10, 5, 5, [31, 31, 25, 23, 15], 62, 0x6798521043),
  (10, 5, 5, [31, 31, 23, 15, 15], 63, 0x143298765),
  (10, 5, 5, [31, 31, 23, 15, 11], 59, 0x9786501243),
  (10, 5, 5, [31, 31, 23, 15, 7], 56, 0x143298765),
  (10, 5, 5, [31, 31, 19, 15, 15], 67, 0x7986521043),
  (10, 5, 5, [31, 29, 27, 23, 15], 72, 0x6789532104),
  (10, 5, 5, [31, 27, 23, 15, 15], 62, 0x124398765),
  (10, 5, 5, [31, 23, 23, 15, 15], 61, 0x143298765)
]

private def checkDirectCol (mode s nw wS5 : Nat) (edges : List (Nat × Nat)) (bs : BS) : Bool × BS :=
  let (colVal, bs') := readColVal bs edges.length
  let rec go : List (Nat × Nat) → Nat → Nat → Option Nat
    | [], _, used => some used
    | (u, v) :: es, cv, used =>
      let c := cv % 5
      let cb := 1 <<< c
      if ((get5 used u ||| get5 used v) &&& cb) != 0 then none
      else go es (cv / 5) (or5 (or5 used u cb) v cb)
  match go edges colVal 0 with
  | none => (false, bs')
  | some used =>
    if mode == 2 then (true, bs')
    else
      let rec chkW : Nat → Bool
        | 0 => true
        | i + 1 =>
          let d := get4 wS5 i
          let uw := get5 used (s + i)
          let ok := if d == 2 || d == 3 then (if mode == 0 then (uw &&& 0x18) == 0x18 else (uw &&& 0x03) == 0) else true
          ok && chkW i
      (chkW nw, bs')

private def dch0_goE5 : List (Nat × Nat) → Nat → Nat → Option (Nat × Nat)
  | [], cv, used => some (cv, used)
  | (u, v) :: es, cv, used =>
    let c := cv % 5; let cb := 1 <<< c
    if ((get5 used u ||| get5 used v) &&& cb) != 0 then none
    else dch0_goE5 es (cv / 5) (or5 (or5 used u cb) v cb)

private def dch0_goU (m wi : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, c0, u0 => some (c0, u0)
  | rem + 1, u, c0, u0 =>
    if (m &&& (1 <<< u)) != 0 then
      let c := c0 % 5; let cb := 1 <<< c
      if ((get5 u0 u ||| get5 u0 wi) &&& cb) != 0 then none
      else dch0_goU m wi rem (u + 1) (c0 / 5) (or5 (or5 u0 u cb) wi cb)
    else dch0_goU m wi rem (u + 1) c0 u0

private def dch0_goW (s : Nat) : Nat → List Nat → Nat → Nat → Option Nat
  | _, [], _, used => some used
  | i, m :: ms, cv, used =>
    match dch0_goU m (s + i) s 0 cv used with
    | none => none
    | some (cv2, used2) => dch0_goW s (i + 1) ms cv2 used2

private def dch0_chkW (mode s wS5 used : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let d := get4 wS5 i; let uw := get5 used (s + i)
    let ok := if d == 2 || d == 3 then (if mode == 0 then (uw &&& 0x18) == 0x18 else (uw &&& 0x03) == 0) else true
    ok && dch0_chkW mode s wS5 used i

private def checkDirectColH0 (mode s nw wS5 : Nat) (e5 : List (Nat × Nat)) (wMasks : List Nat) (bs : BS) : Bool × BS :=
  let rec cntW : List Nat → Nat → Nat | [], acc => acc | m :: ms, acc => cntW ms (acc + popc12 m)
  let ne := e5.length + cntW wMasks 0
  let (colVal, bs') := readColVal bs ne
  match dch0_goE5 e5 colVal 0 with
  | none => (false, bs')
  | some (cv1, used1) =>
    match dch0_goW s 0 wMasks cv1 used1 with
    | none => (false, bs')
    | some used => (dch0_chkW mode s wS5 used nw, bs')

private def checkBipW_goJ (s sideMask adjI si : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let ok := if (adjI &&& (1 <<< (s + j))) != 0 then ((sideMask >>> j) &&& 1) != si else true
    ok && checkBipW_goJ s sideMask adjI si j

private def checkBipW (adj s nw sideMask : Nat) : Bool :=
  let rec goI : Nat → Bool
    | 0 => true
    | i + 1 =>
      checkBipW_goJ s sideMask (get12 adj (s + i)) ((sideMask >>> i) &&& 1) i && goI i
  goI nw

private def checkIso_goV (perm48 au tpu : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => let pv := get4 perm48 v; (((au &&& (1 <<< v)) != 0) == ((tpu &&& (1 <<< pv)) != 0)) && checkIso_goV perm48 au tpu v

private def checkIso (adj gi perm48 : Nat) : Bool :=
  if gi < 54 then
    let tadj := getOv54 gi
    let rec chkBij : Nat → Nat → Bool
      | 0, seen => seen == 0xfff
      | u + 1, seen => let pu := get4 perm48 u; if pu >= 12 then false else chkBij u (seen ||| (1 <<< pu))
    if !chkBij 12 0 then false
    else
      let rec goU : Nat → Bool
        | 0 => true
        | u + 1 =>
          checkIso_goV perm48 (get12 adj u) (get12 tadj (get4 perm48 u)) u && goU u
      goU 12
  else false

private def cntEdgesAvoiding (adj drop : Nat) : Nat :=
  let rec goU : Nat → Nat → Nat
    | 0, acc => acc
    | u + 1, acc =>
      if u == drop then goU u acc
      else goU u (acc + popc12 (get12 adj u &&& ((1 <<< u) - 1) &&& (0xfff - (1 <<< drop))))
  goU 12 0

private def edgesOfAdj_goV (au u : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, a2 => a2
  | v + 1, a2 => if v > u && (au &&& (1 <<< v)) != 0 then edgesOfAdj_goV au u v ((u, v) :: a2) else edgesOfAdj_goV au u v a2

private def edgesOfAdj (adj n : Nat) : List (Nat × Nat) :=
  let rec goU : Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, acc => acc
    | u + 1, acc => goU u (edgesOfAdj_goV (get12 adj u) u n acc)
  goU n []

private def applyAutMask (s p m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | u + 1, acc => if (m &&& (1 <<< u)) != 0 then go u (acc ||| (1 <<< get4 p u)) else go u acc
  go s 0

private def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x >= y then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def lexLt : List Nat → List Nat → Bool
  | [], _ => false
  | _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x > y then false else lexLt xs ys

private def getListAt : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => getListAt xs k

private def checkLeafH (s nw : Nat) (m3 : Bool) (adj : Nat) (bs : BS) : Bool × BS :=
  let (tag, bs1) := readBits bs 2
  if tag == 0 then
    let (bm, bs2) := readBits bs1 nw
    (m3 && checkBipW adj s nw bm, bs2)
  else if tag == 1 then
    checkDirectCol 2 s nw 0 (edgesOfAdj adj (s + nw)) bs1
  else if tag == 2 then
    let (drop, bs2) := readBits bs1 4
    let cnt := cntEdgesAvoiding adj drop
    let degD := popc12 (get12 adj drop)
    ((drop < 12 && ((cnt > 25 && degD > 0) || cnt > 26)), bs2)
  else
    let (gi, bs2) := readBits bs1 6
    let (p0, bs3) := readBits bs2 24
    let (p1, bs4) := readBits bs3 24
    (checkIso adj gi (p0 ||| (p1 <<< 24)), bs4)

private def wcf_buildWS5 : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | i, m :: ms, acc => wcf_buildWS5 (i + 1) ms (set4 acc i (popc12 m))

private def wcf_buildW_goU (s deg54 i m : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, a, md => (a, md)
  | u + 1, a, md =>
    if (m &&& (1 <<< u)) != 0 then wcf_buildW_goU s deg54 i m u (or12 a u (s + i)) (max md (6 - get4 deg54 u))
    else wcf_buildW_goU s deg54 i m u a md

private def wcf_buildW (s deg54 : Nat) : Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], adj, wMinD => (adj, wMinD)
  | i, m :: ms, adj, wMinD =>
    let (adj', md) := wcf_buildW_goU s deg54 i m s adj 2
    wcf_buildW s deg54 (i + 1) ms adj' (set4 wMinD i md)

private def wcf_mkPairs_goJ (wS5 i : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, a2 => a2
  | j + 1, a2 =>
    if j > i && get4 wS5 i < 4 && get4 wS5 j < 4 then wcf_mkPairs_goJ wS5 i j ((i, j) :: a2)
    else wcf_mkPairs_goJ wS5 i j a2

private def wcf_mkPairs (nw wS5 : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | i + 1, acc => wcf_mkPairs nw wS5 i (wcf_mkPairs_goJ wS5 i nw acc)

private def wcf_chkD (wDeg wMinD : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => let d := get4 wDeg i; (d >= get4 wMinD i && d <= 4) && wcf_chkD wDeg wMinD i

private def wcf_dfsWW (s nw wS5 wMinD : Nat) (m3 : Bool) (wpairs : List (Nat × Nat)) :
    List (Nat × Nat) → Nat → Nat → BS → Bool × BS
  | [], adj, wDeg, b =>
    if !wcf_chkD wDeg wMinD nw then (true, b)
    else
      let okVAL := wpairs.all fun (i, j) =>
        if (get12 adj (s + i) &&& (1 <<< (s + j))) != 0 then
          get4 wS5 i >= 6 - get4 wDeg j && get4 wS5 j >= 6 - get4 wDeg i
        else true
      if !okVAL then (true, b)
      else checkLeafH s nw m3 adj b
  | (i, j) :: rest, adj, wDeg, b =>
    let (ok1, b1) := wcf_dfsWW s nw wS5 wMinD m3 wpairs rest adj wDeg b
    if !ok1 then (false, b1)
    else
      let di := get4 wDeg i; let dj := get4 wDeg j
      if di < 4 && dj < 4 then
        wcf_dfsWW s nw wS5 wMinD m3 wpairs rest (or12 adj (s + i) (s + j)) (set4 (set4 wDeg i (di + 1)) j (dj + 1)) b1
      else (true, b1)

private def checkWConfigFast (s nw adj5 deg54 : Nat) (e5 : List (Nat × Nat)) (auts : List Nat) (wMasks : List Nat) (bs : BS) : Bool × BS :=
  let (tag, bs1) := readBits bs 2
  if tag == 0 then
    let (pi, bs2) := readBits bs1 5
    match getListAt auts pi with
    | none => (false, bs2)
    | some p => (lexLt (sortDesc (wMasks.map (applyAutMask s p))) wMasks, bs2)
  else
    let wS5 := wcf_buildWS5 0 wMasks 0
    if tag == 1 then checkDirectColH0 0 s nw wS5 e5 wMasks bs1
    else
      let (m3ok, m3, bs2) :=
        if tag == 2 then
          let (ok, b1) := checkDirectColH0 1 s nw wS5 e5 wMasks bs1
          (ok, true, b1)
        else (true, false, bs1)
      if !m3ok then (false, bs2)
      else
        let (adj0, wMinD) := wcf_buildW s deg54 0 wMasks adj5 0
        let wpairs := wcf_mkPairs nw wS5 nw []
        wcf_dfsWW s nw wS5 wMinD m3 wpairs wpairs adj0 wS5 bs2

private def bvm_getMD (deg54 m : Nat) : Nat → Nat → Nat
  | 0, md => md
  | u + 1, md => if (m &&& (1 <<< u)) != 0 then bvm_getMD deg54 m u (max md (6 - get4 deg54 u)) else bvm_getMD deg54 m u md

private def buildValidMasks (s nw deg54 avail0 : Nat) : List (Nat × Nat) :=
  let rec go : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, _, acc => acc
    | fuel + 1, m, acc =>
      if m == 0 then acc
      else
        let nextM := (m - 1) &&& avail0
        let pc := popc12 m
        if pc < 2 || pc > 4 then go fuel nextM acc
        else
          if pc + nw - 1 < bvm_getMD deg54 m s 2 then go fuel nextM acc
          else go fuel nextM ((m, pc) :: acc)
  (go 1025 avail0 []).reverse

private def forCands (f : Nat → Nat → List (Nat × Nat) → BS → Bool × BS) :
    List (Nat × Nat) → BS → Bool × BS
  | [], b => (true, b)
  | (m, pc) :: rest, b =>
    let (ok, b1) := f m pc ((m, pc) :: rest) b
    if !ok then (false, b1) else forCands f rest b1

private def com_initDeg (adj5 : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, d4, n4, tot => (d4, n4, tot)
  | u + 1, d4, n4, tot => let d := popc12 (get12 adj5 u); com_initDeg adj5 u (set4 d4 u d) (set4 n4 u (5 - d)) (tot + (5 - d))

private def com_calcAvail0 (need0 : Nat) : Nat → Nat → Nat
  | 0, av => av
  | u + 1, av => com_calcAvail0 need0 u (if get4 need0 u > 0 then av ||| (1 <<< u) else av)

private def com_decNeed : Nat → Nat → Nat → Nat
  | 0, _, rn => rn
  | u + 1, m, rn => if (m &&& (1 <<< u)) != 0 then com_decNeed u m (set4 rn u (get4 rn u - 1)) else com_decNeed u m rn

private def com_calcAvail (remW1 remNeed : Nat) : Nat → Nat → Bool × Nat
  | 0, av => (true, av)
  | u + 1, av => let rn := get4 remNeed u; if rn > remW1 then (false, 0) else com_calcAvail remW1 remNeed u (if rn > 0 then av ||| (1 <<< u) else av)

private def com_dfsW (s nw adj5 deg54 : Nat) (e5 : List (Nat × Nat)) (auts : List Nat) :
    Nat → List (Nat × Nat) → Nat → Nat → List Nat → BS → Bool × BS
  | 0, _, remTot, _, revW, b0 =>
    if remTot != 0 then (true, b0)
    else checkWConfigFast s nw adj5 deg54 e5 auts revW.reverse b0
  | remW + 1, cands, remTot, remNeed, revW, b0 =>
    if remTot > 4 * (remW + 1) || remTot < 2 * (remW + 1) then (true, b0)
    else
      let (okAv, avail) := com_calcAvail (remW + 1) remNeed s 0
      if !okAv then (true, b0)
      else
        forCands (fun m pc tail b1 =>
          if (m &&& avail) != m || remTot < pc || remTot - pc > 4 * remW || remTot - pc < 2 * remW then (true, b1)
          else com_dfsW s nw adj5 deg54 e5 auts remW tail (remTot - pc) (com_decNeed s m remNeed) (m :: revW) b1) cands b0

private def checkOneM0 (s nw adj5 m0 : Nat) (auts : List Nat) (ws : List Nat) : Bool :=
  let (deg54, need0, tot0) := com_initDeg adj5 s 0 0 0
  let e5 := edgesOfAdj adj5 s
  let allMasks := (buildValidMasks s nw deg54 (com_calcAvail0 need0 s 0)).dropWhile (fun (m, _) => m > m0)
  let pc0 := popc12 m0
  (com_dfsW s nw adj5 deg54 e5 auts (nw - 1) allMasks (tot0 - pc0) (com_decNeed s m0 need0) [m0] (mkBS ws)).1

private def checkIsoS_goV (p48 au tpu : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => let pv := get4 p48 v; (((au &&& (1 <<< v)) != 0) == ((tpu &&& (1 <<< pv)) != 0)) && checkIsoS_goV p48 au tpu v

private def checkIsoS (s adj1 adj2 p48 : Nat) : Bool :=
  let rec chkBij : Nat → Nat → Bool
    | 0, seen => seen == (1 <<< s) - 1
    | u + 1, seen => let pu := get4 p48 u; if pu >= s then false else chkBij u (seen ||| (1 <<< pu))
  if !chkBij s 0 then false
  else
    let rec goU : Nat → Bool
      | 0 => true
      | u + 1 =>
        checkIsoS_goV p48 (get12 adj1 u) (get12 adj2 (get4 p48 u)) u && goU u
    goU s

private def adjOfRows_goC (a i m : Nat) : Nat → Nat → Nat
  | 0, a0 => a0
  | j + 1, a0 => if (m &&& (1 <<< j)) != 0 then adjOfRows_goC a i m j (or12 a0 i (a + j)) else adjOfRows_goC a i m j a0

private def adjOfRows (a b : Nat) (rows : List Nat) : Nat :=
  let rec goR : Nat → List Nat → Nat → Nat
    | _, [], acc => acc
    | i, m :: rs, acc => goR (i + 1) rs (adjOfRows_goC a i m b acc)
  goR 0 rows 0

private def checkRaw92Entry (e : Nat × Nat × Nat × List Nat × Nat × Nat) : Bool :=
  let (s, a, b, rows, cid, p48) := e
  if cid >= 77 then false
  else
    let (cs, _, _, cadj, _) := getCanonH5 cid
    cs == s && checkIsoS s (adjOfRows a b rows) cadj p48

private def checkAutsValid : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | cid + 1 =>
      let (s, _, _, adj, auts) := getCanonH5 cid
      auts.all (fun p => checkIsoS s adj adj p) && go cid
  go 77

private def forRows (f : Nat → List Nat → Bool) : List Nat → Bool
  | [] => true
  | m :: rest => f m (m :: rest) && forRows f rest

private def car_mkValidRows (loD : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | m + 1, acc => let pc := popc12 m; car_mkValidRows loD m (if pc >= loD && pc <= 5 then m :: acc else acc)

private def car_chkC (b loD cdeg : Nat) : Nat → Bool
  | 0 => true
  | col + 1 =>
    let d := get4 cdeg col
    let okOrd := if col + 1 < b then d >= get4 cdeg (col + 1) else true
    (d >= loD && d <= 5 && okOrd) && car_chkC b loD cdeg col

private def car_chkNwC (cdeg nw : Nat) : Nat → Bool
  | 0 => true
  | col + 1 => (5 - get4 cdeg col <= nw) && car_chkNwC cdeg nw col

private def car_anyNw (b cdeg totNeed : Nat) : Nat → Bool
  | 0 => false
  | nw1 + 1 =>
    let nw := nw1 + 1
    ((2 * nw <= totNeed && totNeed <= 4 * nw && car_chkNwC cdeg nw b)) || car_anyNw b cdeg totNeed nw1

private def car_updC (loD rem m : Nat) : Nat → Nat → Bool × Nat
  | 0, cd => (true, cd)
  | col + 1, cd =>
    let nd := get4 cd col + ((m >>> col) &&& 1)
    if nd > 5 || nd + rem < loD then (false, 0)
    else car_updC loD rem m col (set4 cd col nd)

private def car_dfs (s a b nwMax loD : Nat) : Nat → List Nat → List Nat → Nat → Nat → Bool
  | 0, _, revR, cdeg, totE =>
    if !car_chkC b loD cdeg b then true
    else
      let totNeed := 5 * s - 2 * totE
      if !car_anyNw b cdeg totNeed nwMax then true
      else
        let rows := revR.reverse
        raw92Table.any fun (s', a', b', r', _, _) => s' == s && a' == a && b' == b && r' == rows
  | rem + 1, cands, revR, cdeg, totE =>
    forRows (fun m tail =>
      let (okC, cdeg') := car_updC loD rem m b cdeg
      if !okC then true
      else car_dfs s a b nwMax loD rem tail (m :: revR) cdeg' (totE + popc12 m)) cands

private def car_loopB (s nwMax loD : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let b := 2 + j
    if 2 * b > s then car_loopB s nwMax loD j
    else
      let a := s - b
      let vrows := (car_mkValidRows loD (1 <<< b) []).reverse
      car_dfs s a b nwMax loD a vrows [] 0 0 && car_loopB s nwMax loD j

private def car_loopS : Nat → Bool
  | 0 => true
  | k + 1 =>
    let s := 4 + k; let nwMax := 12 - s; let loD := max 2 (5 - nwMax)
    car_loopB s nwMax loD (s / 2) && car_loopS k

private def checkAllRawCovered : Bool := car_loopS 7

private def ccv_goV (s adj u au : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let euv := (au &&& (1 <<< v)) != 0
    let evu := (get12 adj v &&& (1 <<< u)) != 0
    let okV := if v == u then !euv else if v < s then euv == evu else !euv
    okV && ccv_goV s adj u au v

private def ccv_goU (s adj : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    let au := get12 adj u
    let okU := if u < s then ccv_goV s adj u au 12 else au == 0
    okU && ccv_goU s adj u

private def checkCanonValid : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | cid + 1 =>
      let (s, _, _, adj, _) := getCanonH5 cid
      (4 <= s && s <= 10 && ccv_goU s adj 12) && go cid
  go 77

private def checkCidEmpty (cid : Nat) (nonemptyKeys : List (Nat × Nat)) : Bool :=
  let (s, _, _, adj5, auts) := getCanonH5 cid
  let (deg54, need0, tot0) := com_initDeg adj5 s 0 0 0
  let avail0 := com_calcAvail0 need0 s 0
  let rec goNw : Nat → Bool
    | 0 => true
    | nw1 + 1 =>
      let nw := nw1 + 1
      let okNw :=
        if 2 * nw <= tot0 && tot0 <= 4 * nw && (List.range s).all (fun u => get4 need0 u <= nw) then
          (buildValidMasks s nw deg54 avail0).all fun (m0, pc0) =>
            let dec := com_decNeed s m0 need0
            if 2 * nw1 <= tot0 - pc0 && tot0 - pc0 <= 4 * nw1 && (List.range s).all (fun u => get4 dec u <= nw1) then
              if nonemptyKeys.any (fun (nw', m0') => nw' == nw && m0' == m0) then true
              else checkOneM0 s nw adj5 m0 auts []
            else true
        else true
      okNw && goNw nw1
  goNw (12 - s)

private def adjOfEdgeList (es : List (Nat × Nat)) : Nat :=
  es.foldl (fun acc (u, v) => or12 acc u v) 0

private def checkOv54Match : Bool :=
  let rec go : Nat → List (Nat × List (Nat × Nat)) → Bool
    | _, [] => true
    | i, g :: gs => (getOv54 i == adjOfEdgeList g.2) && go (i + 1) gs
  overfull54.length == 54 && go 0 overfull54

private def checkCidsCovered : Bool :=
  let allC := cids0 ++ cids1 ++ cids2 ++ cids3
  let rec go : Nat → Bool
    | 0 => true
    | cid + 1 => allC.elem cid && go cid
  go 77

set_option maxHeartbeats 0 in
private lemma t_raw92 : raw92Table.all checkRaw92Entry = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma t_auts : checkAutsValid = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma t_cov92 : checkAllRawCovered = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma t_canon_valid : checkCanonValid = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma t_ov54_match : checkOv54Match = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma t_cids_cov : checkCidsCovered = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma t_valid_ov54 : overfull54.all (fun x => x.2.all fun (u, v) => u < 12 && v < 12 && u != v) = true := by decide +kernel


-- ============================================================
-- Section 7A: Bitmask Lemmas & Leaf Soundness (magic2, magic3, c5, overfull11, iso54)
-- ============================================================
noncomputable section

private def hasEdge (adj u v : Nat) : Bool := (get12 adj u &&& (1 <<< v)) != 0

private def AdjOfGraph (H : S) (adj : Nat) : Prop :=
  ∀ u v : V, (({u, v} : B) ∈ H) ↔ hasEdge adj u.val v.val = true

private lemma testBit_and_shift_one (m v : Nat) :
    ((m &&& (1 <<< v)) != 0) = m.testBit v := by
  cases h : m.testBit v
  · rw [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hkv : k = v
    · subst hkv; simp [h]
    · have h2 : (decide (v ≤ k) && (1 : Nat).testBit (k - v)) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have hsub : k - v = 0 := by
          cases hd : k - v with
          | zero => rfl
          | succ d => rw [hd] at ht; simp [Nat.testBit_succ] at ht
        exact hkv (by omega)
      rw [h2, Bool.and_false]
  · simp only [bne_iff_ne, ne_eq]
    intro hz
    have := congrArg (fun t => Nat.testBit t v) hz
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at this
    simp [h] at this

private lemma popc12_split_aux : ∀ a : Fin 64, ∀ b : Fin 64,
    popc12 (a.val + b.val * 64) =
      (Finset.univ.filter fun i : Fin 6 => (a.val.testBit i.val)).card +
      (Finset.univ.filter fun i : Fin 6 => (b.val.testBit i.val)).card := by
  decide +kernel

private lemma popc12_eq_card {x : Nat} (hx : x < 4096) :
    popc12 x = (Finset.univ.filter fun v : V => (x &&& (1 <<< v.val)) != 0).card := by
  have ha : x % 64 < 64 := Nat.mod_lt _ (by omega)
  have hb : x / 64 < 64 := Nat.div_lt_of_lt_mul (by omega)
  have hx_eq : x = (x % 64) + (x / 64) * 64 := by omega
  have hsp := popc12_split_aux ⟨x % 64, ha⟩ ⟨x / 64, hb⟩
  rw [← hx_eq] at hsp
  rw [hsp]
  let S1 : Finset V := Finset.univ.filter fun v : V => v.val < 6 ∧ x.testBit v.val = true
  let S2 : Finset V := Finset.univ.filter fun v : V => 6 ≤ v.val ∧ x.testBit v.val = true
  have hunion : (Finset.univ.filter fun v : V => (x &&& (1 <<< v.val)) != 0) = S1 ∪ S2 := by
    ext v; simp only [S1, S2, mem_filter, mem_union, mem_univ, true_and, testBit_and_shift_one]
    by_cases hlt : v.val < 6 <;> simp [hlt, show ¬ (v.val < 6) → 6 ≤ v.val by omega, show v.val < 6 → ¬ (6 ≤ v.val) by omega]
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]; intro v hv1 hv2
    have h1 := (mem_filter.mp hv1).2.1; have h2 := (mem_filter.mp hv2).2.1; omega
  rw [hunion, card_union_of_disjoint hdisj]
  have hc1 : (Finset.univ.filter fun i : Fin 6 => (x % 64).testBit i.val).card = S1.card := by
    refine Finset.card_bij (fun (i : Fin 6) _ => (⟨i.val, by omega⟩ : V)) ?_ ?_ ?_
    · intro i hi
      have hti : (x % 64).testBit i.val = true := (mem_filter.mp hi).2
      have htb : x.testBit i.val = (x % 64).testBit i.val := by
        have := Nat.testBit_mod_two_pow x 6 i.val
        simpa [i.isLt] using this.symm
      exact mem_filter.mpr ⟨mem_univ _, i.isLt, htb.trans hti⟩
    · intro i1 _ i2 _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro v hv
      rcases (mem_filter.mp hv).2 with ⟨hlt, htv⟩
      refine ⟨⟨v.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
      have := Nat.testBit_mod_two_pow x 6 v.val
      simpa [hlt, htv] using this
  have hc2 : (Finset.univ.filter fun i : Fin 6 => (x / 64).testBit i.val).card = S2.card := by
    refine Finset.card_bij (fun (i : Fin 6) _ => (⟨i.val + 6, by omega⟩ : V)) ?_ ?_ ?_
    · intro i hi
      have hti : (x / 64).testBit i.val = true := (mem_filter.mp hi).2
      have htb : x.testBit (i.val + 6) = (x / 64).testBit i.val := by
        have := Nat.testBit_div_two_pow (x := x) (n := 6) (i := i.val)
        simpa [Nat.add_comm] using this.symm
      exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, htb.trans hti⟩
    · intro i1 _ i2 _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · intro v hv
      rcases (mem_filter.mp hv).2 with ⟨hge, htv⟩
      refine ⟨⟨v.val - 6, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
      have := Nat.testBit_div_two_pow (x := x) (n := 6) (i := v.val - 6)
      have heq : v.val - 6 + 6 = v.val := by omega
      rw [heq] at this; exact this.trans htv
  rw [hc1, hc2]

private lemma get12_lt (m v : Nat) : get12 m v < 4096 := by
  unfold get12
  have h : (m >>> (v * 12)) &&& 0xfff ≤ 0xfff := Nat.and_le_right
  omega

private lemma hasEdge_testBit (adj u v : Nat) (hv : v < 12) :
    hasEdge adj u v = adj.testBit (u * 12 + v) := by
  unfold hasEdge get12
  rw [testBit_and_shift_one, Nat.testBit_and, Nat.testBit_shiftRight]
  have h1 : ∀ k : Fin 12, (0xfff : Nat).testBit k.val = true := by decide
  rw [h1 ⟨v, hv⟩, Bool.and_true]

private lemma hasEdge_or12 {adj u v x y : Nat} (hu : u < 12) (hv : v < 12) (hx : x < 12) (hy : y < 12) :
    hasEdge (or12 adj u v) x y =
      (hasEdge adj x y || (x == u && y == v) || (x == v && y == u)) := by
  rw [hasEdge_testBit _ _ _ hy, hasEdge_testBit _ _ _ hy]
  unfold or12
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have h1 : ∀ a b c d : Nat, a < 12 → b < 12 → c < 12 → d < 12 →
      (((c * 12 + d ≤ a * 12 + b) ∧ (1 : Nat).testBit (a * 12 + b - (c * 12 + d)) = true) ↔ (a = c ∧ b = d)) := by
    intro a b c d ha hb hc hd
    constructor
    · rintro ⟨hge, htb⟩
      have h0 : a * 12 + b - (c * 12 + d) = 0 := by
        cases h : a * 12 + b - (c * 12 + d) with
        | zero => rfl
        | succ k => rw [h] at htb; simp [Nat.testBit_succ] at htb
      omega
    · rintro ⟨rfl, rfl⟩; simp
  by_cases h1e : x = u ∧ y = v
  · rcases h1e with ⟨rfl, rfl⟩; simp
  · by_cases h2e : x = v ∧ y = u
    · rcases h2e with ⟨rfl, rfl⟩; simp
    · have hf1 : (decide (u * 12 + v ≤ x * 12 + y) && (1 : Nat).testBit (x * 12 + y - (u * 12 + v))) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact h1e ((h1 x y u v hx hy hu hv).mp ht)
      have hf2 : (decide (v * 12 + u ≤ x * 12 + y) && (1 : Nat).testBit (x * 12 + y - (v * 12 + u))) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact h2e ((h1 x y v u hx hy hv hu).mp ht)
      rw [hf1, hf2]
      have hb1 : (x == u && y == v) = false := by
        apply Bool.eq_false_iff.mpr; intro ht; simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact h1e ht
      have hb2 : (x == v && y == u) = false := by
        apply Bool.eq_false_iff.mpr; intro ht; simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact h2e ht
      rw [hb1, hb2, Bool.or_false, Bool.or_false]

private lemma get5_bit_or5 (m u c x d : Nat) (hc : c < 5) (hd : d < 5) :
    ((get5 (or5 m u (1 <<< c)) x &&& (1 <<< d)) != 0) =
      (((get5 m x &&& (1 <<< d)) != 0) || (x == u && d == c)) := by
  rw [testBit_and_shift_one, testBit_and_shift_one]
  unfold get5 or5
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or]
  have h1f : ∀ k : Fin 5, (0x1f : Nat).testBit k.val = true := by decide
  rw [h1f ⟨d, hd⟩, Bool.and_true, Bool.and_true]
  have hbit : (((1 <<< c) &&& 0x1f) <<< (u * 5)).testBit (x * 5 + d) = (x == u && d == c) := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases heq : x = u ∧ d = c
    · rcases heq with ⟨rfl, rfl⟩
      simp [h1f ⟨d, hd⟩]
    · have hf : (x == u && d == c) = false := by
        apply Bool.eq_false_iff.mpr; intro ht; simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact heq ht
      rw [hf]; apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have hsub : x * 5 + d - u * 5 - c = 0 := by
        cases h : x * 5 + d - u * 5 - c with
        | zero => rfl
        | succ k => rw [h] at ht; simp [Nat.testBit_succ] at ht
      have hge1 : u * 5 ≤ x * 5 + d := ht.1
      have hge2 : c ≤ x * 5 + d - u * 5 := ht.2.1.1
      exact heq (by omega)
  rw [hbit]

private lemma get4_eq_div_mod (m v : Nat) : get4 m v = (m / 2 ^ (v * 4)) % 16 := by
  unfold get4
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

private lemma get4_set4 (m v val x : Nat) (hval : val < 16) :
    get4 (set4 m v val) x = if x = v then val else get4 m x := by
  have hval_and : val &&& 0xf = val := by
    rw [Nat.and_two_pow_sub_one_eq_mod val 4]; exact Nat.mod_eq_of_lt hval
  -- Express set4 m v val cleanly as arithmetic using disjointness of bit ranges!
  let q := m / 2 ^ (v * 4)
  let r := m % 2 ^ (v * 4)
  have hm_eq : m = q * 2 ^ (v * 4) + r := (Nat.div_add_mod' m (2 ^ (v * 4))).symm
  have hcur_eq : ((m >>> (v * 4)) &&& 0xf) <<< (v * 4) = (q % 16) * 2 ^ (v * 4) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod q 4]
  have hdiff : m - ((m >>> (v * 4)) &&& 0xf) <<< (v * 4) = (q / 16) * 2 ^ (v * 4 + 4) + r := by
    rw [hcur_eq, hm_eq]
    have hq : q = (q / 16) * 16 + q % 16 := (Nat.div_add_mod' q 16).symm
    have hp : 2 ^ (v * 4 + 4) = 16 * 2 ^ (v * 4) := by rw [Nat.pow_add]; ring
    rw [hp]
    have : q * 2 ^ (v * 4) = (q / 16) * (16 * 2 ^ (v * 4)) + (q % 16) * 2 ^ (v * 4) := by
      conv_lhs => rw [hq]
      ring
    omega
  have hset_eq : set4 m v val = ((q / 16) * 16 + val) * 2 ^ (v * 4) + r := by
    dsimp only [set4]; rw [hdiff, hval_and]
    -- Show ((q/16)*2^(v*4+4) + r) ||| (val <<< (v*4)) = ((q/16)*16 + val)*2^(v*4) + r!
    -- Since the two operands have disjoint bits, a ||| b = a + b!
    have hdisj : ((q / 16) * 2 ^ (v * 4 + 4) + r) &&& (val <<< (v * 4)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hk1 : k < v * 4
      · simp [show ¬ (v * 4 ≤ k) by omega]
      · by_cases hk2 : k < v * 4 + 4
        · have h1 : ((q / 16) * 2 ^ (v * 4 + 4) + r).testBit k = false := by
            have hrlt : r < 2 ^ k := lt_of_lt_of_le (Nat.mod_lt m (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) (by omega))
            have hp : 2 ^ (v * 4 + 4) = 2 ^ k * 2 ^ (v * 4 + 4 - k) := by rw [← Nat.pow_add]; congr 1; omega
            have hdiv : ((q / 16) * 2 ^ (v * 4 + 4) + r) / 2 ^ k = (q / 16) * 2 ^ (v * 4 + 4 - k) := by
              rw [hp, show (q / 16) * (2 ^ k * 2 ^ (v * 4 + 4 - k)) = 2 ^ k * ((q / 16) * 2 ^ (v * 4 + 4 - k)) by ring,
                  Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hrlt, Nat.add_zero]
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
            have hev : 2 ∣ 2 ^ (v * 4 + 4 - k) := dvd_pow_self 2 (by omega)
            rcases hev with ⟨c1, hc1⟩; rw [hc1]
            have hm0 : ((q / 16) * (2 * c1)) % 2 = 0 := by rw [show (q / 16) * (2 * c1) = 2 * ((q / 16) * c1) by ring]; exact Nat.mul_mod_right 2 _
            simp [hm0]
          rw [h1, Bool.false_and]
        · have hz : val.testBit (k - v * 4) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ k - v * 4)))
          rw [hz, Bool.and_false, Bool.and_false]
    have hor_add : ∀ a b : Nat, a &&& b = 0 → a ||| b = a + b := by
      intro a
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro b hab
        by_cases ha : a = 0
        · subst ha; simp
        · have hab_div : (a / 2) &&& (b / 2) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
            have hz : (a &&& b).testBit (k + 1) = false := by rw [hab, Nat.zero_testBit]
            rwa [Nat.testBit_and] at hz
          have ih_ab : (a / 2) ||| (b / 2) = a / 2 + b / 2 := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2) hab_div
          have hbit0 : (a &&& b).testBit 0 = false := by rw [hab, Nat.zero_testBit]
          rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hbit0
          have hmod0 : a % 2 = 0 ∨ b % 2 = 0 := by
            by_cases h1 : a % 2 = 1
            · right
              by_cases h2 : b % 2 = 1
              · simp [h1, h2] at hbit0
              · omega
            · left; omega
          have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
          have hmod_or : (a ||| b) % 2 = a % 2 + b % 2 := by
            have h0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
            rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
            have hlt : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
            have ha2lt : a % 2 < 2 := Nat.mod_lt _ (by omega)
            have hb2lt : b % 2 < 2 := Nat.mod_lt _ (by omega)
            rcases hmod0 with h1 | h2
            · cases h3 : (a ||| b) % 2 <;> cases h4 : b % 2 <;> simp_all <;> omega
            · cases h3 : (a ||| b) % 2 <;> cases h4 : a % 2 <;> simp_all <;> omega
          have := Nat.div_add_mod (a ||| b) 2
          rw [hdiv_or, ih_ab, hmod_or] at this
          omega
    rw [hor_add _ _ hdisj, Nat.shiftLeft_eq]
    have hp : 2 ^ (v * 4 + 4) = 16 * 2 ^ (v * 4) := by rw [Nat.pow_add]; ring
    rw [hp]; ring
  rw [get4_eq_div_mod, get4_eq_div_mod, hset_eq]
  have hrlt : r < 2 ^ (v * 4) := Nat.mod_lt m (Nat.two_pow_pos _)
  by_cases hxv : x = v
  · subst hxv; rw [if_pos rfl]
    rw [Nat.mul_comm ((q / 16) * 16 + val) (2 ^ (x * 4)), Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hrlt, Nat.add_zero]
    have : ((q / 16) * 16 + val) % 16 = val := by omega
    exact this
  · rw [if_neg hxv]
    by_cases hlt : x < v
    · have hp : 2 ^ (v * 4) = 2 ^ (x * 4) * (16 * 2 ^ ((v - x - 1) * 4)) := by
        have : (16 : Nat) = 2 ^ 4 := rfl
        rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hd1 : (((q / 16) * 16 + val) * 2 ^ (v * 4) + r) / 2 ^ (x * 4) =
          ((q / 16) * 16 + val) * (16 * 2 ^ ((v - x - 1) * 4)) + r / 2 ^ (x * 4) := by
        rw [hp, show ((q / 16) * 16 + val) * (2 ^ (x * 4) * (16 * 2 ^ ((v - x - 1) * 4))) =
            2 ^ (x * 4) * (((q / 16) * 16 + val) * (16 * 2 ^ ((v - x - 1) * 4))) by ring,
            Nat.mul_add_div (Nat.two_pow_pos _)]
      have hd2 : m / 2 ^ (x * 4) = q * (16 * 2 ^ ((v - x - 1) * 4)) + r / 2 ^ (x * 4) := by
        conv_lhs => rw [hm_eq, hp]
        rw [show q * (2 ^ (x * 4) * (16 * 2 ^ ((v - x - 1) * 4))) =
            2 ^ (x * 4) * (q * (16 * 2 ^ ((v - x - 1) * 4))) by ring,
            Nat.mul_add_div (Nat.two_pow_pos _)]
      rw [hd1, hd2]
      have h1 : (((q / 16) * 16 + val) * (16 * 2 ^ ((v - x - 1) * 4)) + r / 2 ^ (x * 4)) % 16 = (r / 2 ^ (x * 4)) % 16 := by
        rw [show ((q / 16) * 16 + val) * (16 * 2 ^ ((v - x - 1) * 4)) = 16 * (((q / 16) * 16 + val) * 2 ^ ((v - x - 1) * 4)) by ring]
        exact Nat.mul_add_mod 16 _ _
      have h2 : (q * (16 * 2 ^ ((v - x - 1) * 4)) + r / 2 ^ (x * 4)) % 16 = (r / 2 ^ (x * 4)) % 16 := by
        rw [show q * (16 * 2 ^ ((v - x - 1) * 4)) = 16 * (q * 2 ^ ((v - x - 1) * 4)) by ring]
        exact Nat.mul_add_mod 16 _ _
      rw [h1, h2]
    · have hgt : v < x := by omega
      have hp : 2 ^ (x * 4) = 2 ^ (v * 4) * (16 * 2 ^ ((x - v - 1) * 4)) := by
        have : (16 : Nat) = 2 ^ 4 := rfl
        rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hd1 : (((q / 16) * 16 + val) * 2 ^ (v * 4) + r) / 2 ^ (x * 4) =
          (q / 16) / 2 ^ ((x - v - 1) * 4) := by
        rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm ((q / 16) * 16 + val) (2 ^ (v * 4)),
            Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hrlt, Nat.add_zero,
            ← Nat.div_div_eq_div_mul]
        congr 1; omega
      have hd2 : m / 2 ^ (x * 4) = (q / 16) / 2 ^ ((x - v - 1) * 4) := by
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [hd1, hd2]

-- Soundness of checkDirectCol.go (general edge list coloring)
private lemma directCol_go_sound :
    ∀ (es : List (Nat × Nat)) (cv used0 : Nat),
      (∀ p ∈ es, p.1 < 12 ∧ p.2 < 12 ∧ p.1 ≠ p.2) →
      ∀ (col0 : B → Fin 5) (G0 : S),
      Proper5 G0 col0 →
      (∀ u : V, ∀ c : Fin 5, (∃ e ∈ G0, u ∈ e ∧ col0 e = c) → ((get5 used0 u.val &&& (1 <<< c.val)) != 0) = true) →
      ∀ used1 : Nat,
      checkDirectCol.go es cv used0 = some used1 →
      ∃ col1 : B → Fin 5,
        let G1 : S := G0 ∪ (es.foldl (fun acc p => insert ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅)
        Proper5 G1 col1 ∧
        (∀ e ∈ G0, col1 e = col0 e) ∧
        (∀ u : V, ∀ c : Fin 5, (∃ e ∈ G1, u ∈ e ∧ col1 e = c) → ((get5 used1 u.val &&& (1 <<< c.val)) != 0) = true) := by
  intro es
  induction es with
  | nil =>
    intro cv used0 _ col0 G0 hcol0 hused0 used1 hgo
    simp only [checkDirectCol.go, Option.some.injEq] at hgo
    subst hgo
    refine ⟨col0, by simpa using hcol0, fun _ _ => rfl, fun u c h => hused0 u c (by simpa using h)⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro cv used0 hvalid col0 G0 hcol0 hused0 used1 hgo
    have hpu := hvalid (u, v) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < 12 ∧ q.2 < 12 ∧ q.1 ≠ q.2 := fun q hq => hvalid q (List.mem_cons_of_mem _ hq)
    simp only [checkDirectCol.go] at hgo
    by_cases hconf : ((get5 used0 u ||| get5 used0 v) &&& (1 <<< (cv % 5))) != 0
    · rw [if_pos hconf] at hgo; exact absurd hgo (by simp)
    · rw [if_neg hconf] at hgo
      let c : Fin 5 := ⟨cv % 5, Nat.mod_lt _ (by omega)⟩
      let uV : V := ⟨u, hpu.1⟩
      let vV : V := ⟨v, hpu.2.1⟩
      let e0 : B := {uV, vV}
      let G0' := insert e0 G0
      let col0' : B → Fin 5 := fun e => if e ∈ G0 then col0 e else c
      have hzero : ((get5 used0 u ||| get5 used0 v) &&& (1 <<< c.val)) = 0 := by simpa [c] using hconf
      rw [Nat.and_or_distrib_right] at hzero
      have hnot_u : ((get5 used0 u &&& (1 <<< c.val)) != 0) = false := by
        rw [testBit_and_shift_one]
        have htb : ((get5 used0 u &&& 1 <<< c.val) ||| (get5 used0 v &&& 1 <<< c.val)).testBit c.val = false := by rw [hzero, Nat.zero_testBit]
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at htb
        have h1 := htb.1; rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h1; simpa using h1
      have hnot_v : ((get5 used0 v &&& (1 <<< c.val)) != 0) = false := by
        rw [testBit_and_shift_one]
        have htb : ((get5 used0 u &&& 1 <<< c.val) ||| (get5 used0 v &&& 1 <<< c.val)).testBit c.val = false := by rw [hzero, Nat.zero_testBit]
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at htb
        have h2 := htb.2; rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h2; simpa using h2
      have hcol0' : Proper5 G0' col0' := by
        intro e1 he1 e2 he2 hne hmeet
        by_cases h1 : e1 ∈ G0
        · by_cases h2 : e2 ∈ G0
          · simp only [col0', h1, h2, ↓reduceIte]; exact hcol0 e1 h1 e2 h2 hne hmeet
          · have he2eq : e2 = e0 := (mem_insert.mp he2).resolve_right h2
            subst he2eq; simp only [col0', h1, h2, ↓reduceIte]; intro hceq
            obtain ⟨x, hx⟩ := hmeet
            have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
            simp only [e0, mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact absurd (hused0 uV c ⟨e1, h1, hx1, hceq⟩) (by simpa [uV] using hnot_u)
            · exact absurd (hused0 vV c ⟨e1, h1, hx1, hceq⟩) (by simpa [vV] using hnot_v)
        · have he1eq : e1 = e0 := (mem_insert.mp he1).resolve_right h1
          subst he1eq
          by_cases h2 : e2 ∈ G0
          · simp only [col0', h1, h2, ↓reduceIte]; intro hceq
            obtain ⟨x, hx⟩ := hmeet
            have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
            simp only [e0, mem_insert, mem_singleton] at hx1
            rcases hx1 with rfl | rfl
            · exact absurd (hused0 uV c ⟨e2, h2, hx2, hceq.symm⟩) (by simpa [uV] using hnot_u)
            · exact absurd (hused0 vV c ⟨e2, h2, hx2, hceq.symm⟩) (by simpa [vV] using hnot_v)
          · exact absurd ((mem_insert.mp he2).resolve_right h2).symm hne
      let used0' := or5 (or5 used0 u (1 <<< c.val)) v (1 <<< c.val)
      have hused0' : ∀ x : V, ∀ d : Fin 5, (∃ e ∈ G0', x ∈ e ∧ col0' e = d) →
          ((get5 used0' x.val &&& (1 <<< d.val)) != 0) = true := by
        intro x d ⟨e, he, hxe, hce⟩
        dsimp only [used0']
        rw [get5_bit_or5 _ _ _ _ _ c.isLt d.isLt, get5_bit_or5 _ _ _ _ _ c.isLt d.isLt]
        by_cases heG0 : e ∈ G0
        · simp only [col0', heG0, ↓reduceIte] at hce
          rw [hused0 x d ⟨e, heG0, hxe, hce⟩]; simp
        · have heq : e = e0 := (mem_insert.mp he).resolve_right heG0
          subst heq; simp only [col0', heG0, ↓reduceIte] at hce; subst hce
          simp only [e0, mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl <;> simp [uV, vV]
      obtain ⟨col1, hcol1, hagree, hused1⟩ := ih (cv / 5) used0' hrest col0' G0' hcol0' hused0' used1 hgo
      have hfold_eq : ∀ (ls : List (Nat × Nat)) (A : S),
          ls.foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) A =
          A ∪ ls.foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ := by
        intro ls; induction ls with
        | nil => intro A; simp
        | cons q qs ihq => intro A; simp only [List.foldl_cons]; rw [ihq, ihq (insert _ ∅)]; ext z; simp [or_left_comm]
      have hGeq : G0' ∪ rest.foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ =
          G0 ∪ ((u, v) :: rest).foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ := by
        simp only [List.foldl_cons]; rw [hfold_eq rest (insert _ ∅)]
        have huM : (⟨u % 12, Nat.mod_lt _ (by omega)⟩ : V) = uV := Fin.ext (Nat.mod_eq_of_lt hpu.1)
        have hvM : (⟨v % 12, Nat.mod_lt _ (by omega)⟩ : V) = vV := Fin.ext (Nat.mod_eq_of_lt hpu.2.1)
        rw [huM, hvM]; ext z; simp only [G0', e0, mem_union, mem_insert, notMem_empty, or_false]; tauto
      rw [hGeq] at hcol1 hused1
      refine ⟨col1, hcol1, fun e he => ?_, hused1⟩
      rw [hagree e (mem_insert_of_mem he)]; simp [col0', he]


-- Helper: edgesOfAdj adj n lists every edge {u, v} with u < v < n and hasEdge adj u v = true!
private lemma edgesOfAdj_mem_spec (adj n : Nat) (hn : n ≤ 12) :
    (∀ p ∈ edgesOfAdj adj n, p.1 < n ∧ p.2 < n ∧ p.1 < p.2 ∧ hasEdge adj p.1 p.2 = true) ∧
    (∀ u v : Nat, u < v → v < n → hasEdge adj u v = true → (u, v) ∈ edgesOfAdj adj n) := by
  have hgoV : ∀ (u k : Nat) (acc : List (Nat × Nat)),
      (∀ p ∈ edgesOfAdj_goV (get12 adj u) u k acc, p ∈ acc ∨ (p.1 = u ∧ p.2 < k ∧ u < p.2 ∧ hasEdge adj u p.2 = true)) ∧
      (∀ p ∈ acc, p ∈ edgesOfAdj_goV (get12 adj u) u k acc) ∧
      (∀ v : Nat, u < v → v < k → hasEdge adj u v = true → (u, v) ∈ edgesOfAdj_goV (get12 adj u) u k acc) := by
    intro u k
    induction k with
    | zero => intro acc; exact ⟨fun p hp => Or.inl hp, fun p hp => hp, fun _ _ hv _ => by omega⟩
    | succ j ih =>
      intro acc
      simp only [edgesOfAdj_goV]
      by_cases hc : j > u ∧ (get12 adj u &&& (1 <<< j)) != 0
      · have hcond : (decide (j > u) && ((get12 adj u &&& (1 <<< j)) != 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
        rw [if_pos hcond]
        have ⟨h1, h2, h3⟩ := ih ((u, j) :: acc)
        refine ⟨fun p hp => ?_, fun p hp => h2 p (List.mem_cons_of_mem _ hp), fun v huv hvj he => ?_⟩
        · rcases h1 p hp with hacc | hnew
          · rcases List.mem_cons.mp hacc with rfl | hrest
            · exact Or.inr ⟨rfl, Nat.lt_succ_self j, hc.1, hc.2⟩
            · exact Or.inl hrest
          · exact Or.inr ⟨hnew.1, Nat.lt_succ_of_lt hnew.2.1, hnew.2.2⟩
        · by_cases hv : v = j
          · subst hv; exact h2 (u, v) (List.mem_cons_self ..)
          · exact h3 v huv (by omega) he
      · have hcond : (decide (j > u) && ((get12 adj u &&& (1 <<< j)) != 0)) = false := by
          apply Bool.eq_false_iff.mpr; intro ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hc ht
        rw [if_neg (by simp [hcond])]
        have ⟨h1, h2, h3⟩ := ih acc
        refine ⟨fun p hp => ?_, h2, fun v huv hvj he => ?_⟩
        · rcases h1 p hp with hacc | hnew
          · exact Or.inl hacc
          · exact Or.inr ⟨hnew.1, Nat.lt_succ_of_lt hnew.2.1, hnew.2.2⟩
        · by_cases hv : v = j
          · subst hv; exact False.elim (hc ⟨huv, he⟩)
          · exact h3 v huv (by omega) he
  have hgoU : ∀ (k : Nat) (acc : List (Nat × Nat)),
      (∀ p ∈ edgesOfAdj.goU adj n k acc, p ∈ acc ∨ (p.1 < k ∧ p.2 < n ∧ p.1 < p.2 ∧ hasEdge adj p.1 p.2 = true)) ∧
      (∀ p ∈ acc, p ∈ edgesOfAdj.goU adj n k acc) ∧
      (∀ u v : Nat, u < v → v < n → u < k → hasEdge adj u v = true → (u, v) ∈ edgesOfAdj.goU adj n k acc) := by
    intro k
    induction k with
    | zero => intro acc; exact ⟨fun p hp => Or.inl hp, fun p hp => hp, fun _ _ _ _ hu _ => by omega⟩
    | succ i ih =>
      intro acc
      simp only [edgesOfAdj.goU]
      have ⟨hv1, hv2, hv3⟩ := hgoV i n acc
      have ⟨hu1, hu2, hu3⟩ := ih (edgesOfAdj_goV (get12 adj i) i n acc)
      refine ⟨fun p hp => ?_, fun p hp => hu2 p (hv2 p hp), fun u v huv hvn hui he => ?_⟩
      · rcases hu1 p hp with hacc | hnew
        · rcases hv1 p hacc with h0 | h1
          · exact Or.inl h0
          · exact Or.inr ⟨h1.1 ▸ Nat.lt_succ_self i, h1.2.1, h1.1 ▸ h1.2.2.1, h1.1 ▸ h1.2.2.2⟩
        · exact Or.inr ⟨Nat.lt_succ_of_lt hnew.1, hnew.2⟩
      · by_cases hu : u = i
        · subst hu; exact hu2 (u, v) (hv3 v huv hvn he)
        · exact hu3 u v huv hvn (by omega) he
  have ⟨ha, _, hc⟩ := hgoU n []
  exact ⟨fun p hp => (ha p hp).resolve_left (by simp), fun u v huv hvn he => hc u v huv hvn (by omega) he⟩

private lemma foldl_edges_eq {H : S} {adj n : Nat} (hsimp : IsSimpleGraph H) (hn : n ≤ 12)
    (hadj : AdjOfGraph H adj) (hvert : ∀ e ∈ H, ∀ x ∈ e, x.val < n) :
    (edgesOfAdj adj n).foldl
      (fun acc p => insert ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ = H := by
  have ⟨h1, h2⟩ := edgesOfAdj_mem_spec adj n hn
  have hmem : ∀ (ls : List (Nat × Nat)) (A : S) (e : B),
      e ∈ ls.foldl (fun acc p => insert ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) A ↔
      e ∈ A ∨ ∃ p ∈ ls, e = ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) := by
    intro ls; induction ls with
    | nil => intro A e; simp
    | cons q qs ih =>
      intro A e; simp only [List.foldl_cons, ih, mem_insert, List.mem_cons]
      constructor
      · rintro ((rfl | hA) | ⟨p, hp, rfl⟩)
        · exact Or.inr ⟨q, Or.inl rfl, rfl⟩
        · exact Or.inl hA
        · exact Or.inr ⟨p, Or.inr hp, rfl⟩
      · rintro (hA | ⟨p, rfl | hp, rfl⟩)
        · exact Or.inl (Or.inr hA)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨p, hp, rfl⟩
  ext e
  rw [hmem, show (e ∈ (∅ : S)) ↔ False by simp, false_or]
  constructor
  · rintro ⟨⟨u, v⟩, hp, rfl⟩
    have hv := h1 (u, v) hp
    have hu12 : u < 12 := by omega
    have hv12 : v < 12 := by omega
    have huM : (⟨u % 12, Nat.mod_lt _ (by omega)⟩ : V) = ⟨u, hu12⟩ := Fin.ext (Nat.mod_eq_of_lt hu12)
    have hvM : (⟨v % 12, Nat.mod_lt _ (by omega)⟩ : V) = ⟨v, hv12⟩ := Fin.ext (Nat.mod_eq_of_lt hv12)
    rw [huM, hvM]
    exact (hadj ⟨u, hu12⟩ ⟨v, hv12⟩).mpr hv.2.2.2
  · intro heH
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hsimp e heH)
    have hun : u.val < n := hvert _ heH u (mem_insert_self _ _)
    have hvn : v.val < n := hvert _ heH v (by simp)
    by_cases hlt : u.val < v.val
    · refine ⟨(u.val, v.val), h2 u.val v.val hlt hvn ((hadj u v).mp heH), ?_⟩
      have huM : (⟨u.val % 12, Nat.mod_lt _ (by omega)⟩ : V) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have hvM : (⟨v.val % 12, Nat.mod_lt _ (by omega)⟩ : V) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      rw [huM, hvM]
    · have hgt : v.val < u.val := by have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
      refine ⟨(v.val, u.val), h2 v.val u.val hgt hun ((hadj v u).mp (E19H4Absorb7Pd9.pair_comm u v ▸ heH)), ?_⟩
      have huM : (⟨u.val % 12, Nat.mod_lt _ (by omega)⟩ : V) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have hvM : (⟨v.val % 12, Nat.mod_lt _ (by omega)⟩ : V) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      rw [huM, hvM, E19H4Absorb7Pd9.pair_comm u v]

-- Soundness of tag = 1 in checkLeafH: direct 5-edge-coloring of H!
private lemma checkDirectCol_mode2_sound {H : S} {adj n s nw : Nat} {bs bs' : BS}
    (hsimp : IsSimpleGraph H) (hn : n ≤ 12) (hadj : AdjOfGraph H adj)
    (hvert : ∀ e ∈ H, ∀ x ∈ e, x.val < n)
    (hok : checkDirectCol 2 s nw 0 (edgesOfAdj adj n) bs = (true, bs')) :
    FiveEdgeColorable H := by
  unfold checkDirectCol at hok
  dsimp only at hok
  cases hgo : checkDirectCol.go (edgesOfAdj adj n) (readColVal bs (edgesOfAdj adj n).length).1 0 with
  | none => rw [hgo] at hok; simp at hok
  | some used1 =>
    have ⟨hspec, _⟩ := edgesOfAdj_mem_spec adj n hn
    have hvalid : ∀ p ∈ edgesOfAdj adj n, p.1 < 12 ∧ p.2 < 12 ∧ p.1 ≠ p.2 := fun p hp => by
      have := hspec p hp; exact ⟨by omega, by omega, by omega⟩
    obtain ⟨col1, hcol1, _, _⟩ := directCol_go_sound (edgesOfAdj adj n) _ 0 hvalid (fun _ => 0) ∅
      (fun _ h => (notMem_empty _ h).elim) (fun _ _ ⟨_, h, _, _⟩ => (notMem_empty _ h).elim) used1 hgo
    rw [empty_union, foldl_edges_eq hsimp hn hadj hvert] at hcol1
    exact ⟨col1, hcol1⟩

-- Soundness of checkBipW: provides a proper 2-coloring of H[W]!
private lemma checkBipW_sound {H : S} {adj s nw sideMask : Nat}
    (hsimp : IsSimpleGraph H) (hsnw : s + nw ≤ 12) (hadj : AdjOfGraph H adj)
    (hok : checkBipW adj s nw sideMask = true) :
    ∃ side : V → Bool, ∀ u v : V, s ≤ u.val → u.val < s + nw → s ≤ v.val → v.val < s + nw →
      ({u, v} : B) ∈ H → side u ≠ side v := by
  let side : V → Bool := fun x => ((sideMask >>> (x.val - s)) &&& 1) != 0
  refine ⟨side, ?_⟩
  have hgoJ : ∀ i j : Nat, checkBipW_goJ s sideMask (get12 adj (s + i)) ((sideMask >>> i) &&& 1) j = true →
      ∀ j' < j, hasEdge adj (s + i) (s + j') = true →
        ((sideMask >>> j') &&& 1) ≠ ((sideMask >>> i) &&& 1) := by
    intro i j
    induction j with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro h j' hj' he
      simp only [checkBipW_goJ, Bool.and_eq_true] at h
      by_cases hjk : j' = k
      · subst hjk
        have h1 := h.1
        unfold hasEdge at he
        rw [if_pos he] at h1
        simpa using h1
      · exact ih h.2 j' (by omega) he
  have hgoI : ∀ k : Nat, checkBipW.goI adj s sideMask k = true →
      ∀ i < k, ∀ j < i, hasEdge adj (s + i) (s + j) = true →
        ((sideMask >>> j) &&& 1) ≠ ((sideMask >>> i) &&& 1) := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro h i hi j hj he
      simp only [checkBipW.goI, Bool.and_eq_true] at h
      by_cases him : i = m
      · subst him; exact hgoJ i i h.1 j hj he
      · exact ih h.2 i (by omega) j hj he
  have hpair := hgoI nw hok
  intro u v hus hun hvs hvn huv
  have he : hasEdge adj u.val v.val = true := (hadj u v).mp huv
  have he' : hasEdge adj v.val u.val = true := (hadj v u).mp (E19H4Absorb7Pd9.pair_comm u v ▸ huv)
  have hne : u.val ≠ v.val := fun hEq => pair_card_two_ne (hsimp _ huv) (Fin.ext hEq)
  by_cases hlt : u.val < v.val
  · have hne1 := hpair (v.val - s) (by omega) (u.val - s) (by omega)
      (by rwa [show s + (v.val - s) = v.val by omega, show s + (u.val - s) = u.val by omega])
    intro hseq
    simp only [side] at hseq
    have hb1 : (sideMask >>> (u.val - s)) &&& 1 < 2 := by
      have : (sideMask >>> (u.val - s)) &&& 1 ≤ 1 := Nat.and_le_right; omega
    have hb2 : (sideMask >>> (v.val - s)) &&& 1 < 2 := by
      have : (sideMask >>> (v.val - s)) &&& 1 ≤ 1 := Nat.and_le_right; omega
    have hEq' : (sideMask >>> (u.val - s)) &&& 1 = (sideMask >>> (v.val - s)) &&& 1 := by
      cases h1 : (sideMask >>> (u.val - s)) &&& 1 <;> cases h2 : (sideMask >>> (v.val - s)) &&& 1 <;> simp_all <;> omega
    exact hne1 hEq'
  · have hgt : v.val < u.val := by omega
    have hne1 := hpair (u.val - s) (by omega) (v.val - s) (by omega)
      (by rwa [show s + (u.val - s) = u.val by omega, show s + (v.val - s) = v.val by omega])
    intro hseq; simp only [side] at hseq
    have hb1 : (sideMask >>> (u.val - s)) &&& 1 < 2 := by
      have : (sideMask >>> (u.val - s)) &&& 1 ≤ 1 := Nat.and_le_right; omega
    have hb2 : (sideMask >>> (v.val - s)) &&& 1 < 2 := by
      have : (sideMask >>> (v.val - s)) &&& 1 ≤ 1 := Nat.and_le_right; omega
    have hEq' : (sideMask >>> (v.val - s)) &&& 1 = (sideMask >>> (u.val - s)) &&& 1 := by
      cases h1 : (sideMask >>> (u.val - s)) &&& 1 <;> cases h2 : (sideMask >>> (v.val - s)) &&& 1 <;> simp_all <;> omega
    exact hne1 hEq'

-- Soundness of tag = 2 in checkLeafH: overfull-11 criticality contradiction!
private lemma cntEdgesAvoiding_eq {H : S} {adj drop : Nat} (hsimp : IsSimpleGraph H)
    (hadj : AdjOfGraph H adj) (hdrop : drop < 12) :
    cntEdgesAvoiding adj drop = (H.filter fun e => (⟨drop, hdrop⟩ : V) ∉ e).card := by
  let dV : V := ⟨drop, hdrop⟩
  have hgoU : ∀ k : Nat, k ≤ 12 → ∀ acc : Nat,
      cntEdgesAvoiding.goU adj drop k acc =
      acc + (Finset.univ.filter fun p : V × V =>
        p.1.val < k ∧ p.2.val < p.1.val ∧ p.1 ≠ dV ∧ p.2 ≠ dV ∧ ({p.1, p.2} : B) ∈ H).card := by
    intro k
    induction k with
    | zero =>
      intro _ acc
      simp [cntEdgesAvoiding.goU]
    | succ u ih =>
      intro hu12 acc
      simp only [cntEdgesAvoiding.goU]
      by_cases hud : u = drop
      · rw [if_pos (by simp [hud]), ih (by omega)]
        congr 2; ext p; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, h2, h3, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩
          have hne : p.1.val ≠ u := fun h => h3 (Fin.ext (by dsimp [dV]; omega))
          exact ⟨by omega, h2, h3, h4, h5⟩
      · rw [if_neg (by simp [hud]), ih (by omega)]
        have hu12' : u < 12 := by omega
        if hdummy : True then
        · let uV : V := ⟨u, hu12'⟩
          let mask := get12 adj u &&& ((1 <<< u) - 1) &&& (0xfff - (1 <<< drop))
          have hmlt : mask < 4096 := by
            have h1 : mask ≤ get12 adj u := (Nat.and_le_left).trans Nat.and_le_left
            have h2 := get12_lt adj u; omega
          have hpc := popc12_eq_card hmlt
          -- Split the filter on p.1.val < u + 1 into p.1.val < u and p.1.val = u!
          let Slt := Finset.univ.filter fun p : V × V => p.1.val < u ∧ p.2.val < p.1.val ∧ p.1 ≠ dV ∧ p.2 ≠ dV ∧ ({p.1, p.2} : B) ∈ H
          let Seq := Finset.univ.filter fun p : V × V => p.1.val = u ∧ p.2.val < p.1.val ∧ p.1 ≠ dV ∧ p.2 ≠ dV ∧ ({p.1, p.2} : B) ∈ H
          have hsplit : (Finset.univ.filter fun p : V × V => p.1.val < u + 1 ∧ p.2.val < p.1.val ∧ p.1 ≠ dV ∧ p.2 ≠ dV ∧ ({p.1, p.2} : B) ∈ H) = Slt ∪ Seq := by
            ext p; simp only [Slt, Seq, mem_filter, mem_union, mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, h3, h4, h5⟩
              by_cases hlt : p.1.val < u
              · exact Or.inl ⟨hlt, h2, h3, h4, h5⟩
              · exact Or.inr ⟨by omega, h2, h3, h4, h5⟩
            · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
              · exact ⟨by omega, h2, h3, h4, h5⟩
              · exact ⟨by omega, h2, h3, h4, h5⟩
          have hdisj : Disjoint Slt Seq := by
            rw [disjoint_left]; intro p hp1 hp2
            have h1 := (mem_filter.mp hp1).2.1; have h2 := (mem_filter.mp hp2).2.1; omega
          rw [hsplit, card_union_of_disjoint hdisj]
          have hbij : (Finset.univ.filter fun v : V => (mask &&& (1 <<< v.val)) != 0).card = Seq.card := by
            refine Finset.card_bij (fun (v : V) _ => (uV, v)) ?_ ?_ ?_
            · intro v hv
              have htb : mask.testBit v.val = true := by
                have := (mem_filter.mp hv).2; rwa [testBit_and_shift_one] at this
              dsimp only [mask] at htb
              rw [Nat.testBit_and, Nat.testBit_and] at htb
              simp only [Bool.and_eq_true] at htb
              have he : hasEdge adj u v.val = true := by
                unfold hasEdge; rw [testBit_and_shift_one]; exact htb.1.1
              have hlt : v.val < u := by
                have h2 := htb.1.2
                rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] at h2
                simpa using h2
              have hnd : v ≠ dV := by
                intro hEq; subst hEq
                have h3 := htb.2
                have hz : (0xfff - (1 <<< drop)).testBit drop = false := by
                  have : ∀ d : Fin 12, (0xfff - (1 <<< d.val)).testBit d.val = false := by decide
                  exact this ⟨drop, hdrop⟩
                rw [hz] at h3; exact absurd h3 (by decide)
              exact mem_filter.mpr ⟨mem_univ _, rfl, hlt, fun h => hud (congrArg Fin.val h), hnd, (hadj uV v).mpr he⟩
            · intro v1 _ v2 _ hEq; exact (Prod.mk.inj hEq).2
            · intro p hp
              rcases (mem_filter.mp hp).2 with ⟨hp1, hp2, _, hnd, heH⟩
              refine ⟨p.2, mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext (Fin.ext hp1.symm) rfl⟩
              rw [testBit_and_shift_one]
              dsimp only [mask]; rw [Nat.testBit_and, Nat.testBit_and]
              simp only [Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · have he := (hadj uV p.2).mp (by rwa [show uV = p.1 from Fin.ext hp1.symm])
                unfold hasEdge at he; rwa [testBit_and_shift_one] at he
              · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [show p.2.val < u by omega]
              · have hne : p.2.val ≠ drop := fun h => hnd (Fin.ext h)
                have hbit : ∀ d v : Fin 12, v.val ≠ d.val → (0xfff - (1 <<< d.val)).testBit v.val = true := by decide
                exact hbit ⟨drop, hdrop⟩ p.2 hne
          change acc + popc12 mask + Slt.card = acc + (Slt.card + Seq.card)
          rw [hpc, hbij]; omega
        else exact absurd trivial hdummy
  have h12 := hgoU 12 (by omega) 0
  rw [Nat.zero_add] at h12
  change cntEdgesAvoiding.goU adj drop 12 0 = _
  rw [h12]
  refine Finset.card_bij (fun (p : V × V) _ => ({p.1, p.2} : B)) ?_ ?_ ?_
  · intro p hp
    rcases (mem_filter.mp hp).2 with ⟨_, _, hnd1, hnd2, heH⟩
    refine mem_filter.mpr ⟨heH, fun hd => ?_⟩
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h1 | h2
    · exact hnd1 h1.symm
    · exact hnd2 h2.symm
  · intro p1 hp1 p2 hp2 hEq
    have hlt1 := (mem_filter.mp hp1).2.2.1
    have hlt2 := (mem_filter.mp hp2).2.2.1
    have hm1 : p1.1 ∈ ({p2.1, p2.2} : B) := hEq ▸ mem_insert_self _ _
    have hm2 : p1.2 ∈ ({p2.1, p2.2} : B) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact False.elim (by have := congrArg Fin.val (h11.trans h21.symm); omega)
    · exact Prod.ext h11 h22
    · exact False.elim (by have := congrArg Fin.val h12; have := congrArg Fin.val h21; omega)
    · exact False.elim (by have := congrArg Fin.val (h12.trans h22.symm); omega)
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hnd⟩
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hsimp e heH)
    have hu_nd : u ≠ dV := fun h => hnd (show dV ∈ ({u, v} : B) by rw [← h]; exact mem_insert_self u {v})
    have hv_nd : v ≠ dV := fun h => hnd (show dV ∈ ({u, v} : B) by rw [← h]; exact mem_insert_of_mem (mem_singleton_self v))
    by_cases hlt : v.val < u.val
    · exact ⟨(u, v), mem_filter.mpr ⟨mem_univ _, u.isLt, hlt, hu_nd, hv_nd, heH⟩, rfl⟩
    · have hgt : u.val < v.val := by have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
      exact ⟨(v, u), mem_filter.mpr ⟨mem_univ _, v.isLt, hgt, hv_nd, hu_nd, E19H4Absorb7Pd9.pair_comm u v ▸ heH⟩, E19H4Absorb7Pd9.pair_comm v u⟩

-- Soundness of checkIso (tag = 3 in checkLeafH): H is isomorphic to overfull54[gi]!
private lemma checkIso_sound {H : S} {adj gi perm48 : Nat}
    (hsimp : IsSimpleGraph H) (hadj : AdjOfGraph H adj)
    (hok : checkIso adj gi perm48 = true) :
    ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
      ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  unfold checkIso at hok
  by_cases hgi : gi < 54
  · rw [if_pos hgi] at hok
    -- Extract chkBij and goU!
    by_cases hbij : checkIso.chkBij perm48 12 0 = true
    · rw [hbij] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      -- Prove perm48 defines a bijection on Fin 12!
      have hchk : ∀ k seen : Nat, checkIso.chkBij perm48 k seen = true →
          (∀ u < k, get4 perm48 u < 12) ∧
          (∀ y : Nat, y < 12 → (seen.testBit y = true ∨ ∃ u < k, get4 perm48 u = y)) := by
        intro k
        induction k with
        | zero =>
          intro seen hs
          simp only [checkIso.chkBij, beq_iff_eq] at hs
          refine ⟨fun _ h => by omega, fun y hy => Or.inl ?_⟩
          rw [hs]
          have : ∀ i : Fin 12, (0xfff : Nat).testBit i.val = true := by decide
          exact this ⟨y, hy⟩
        | succ m ih =>
          intro seen hs
          simp only [checkIso.chkBij] at hs
          by_cases hge : get4 perm48 m ≥ 12
          · rw [if_pos (by simpa using hge)] at hs; exact absurd hs (by decide)
          · rw [if_neg (by simpa using hge)] at hs
            have ⟨h1, h2⟩ := ih (seen ||| (1 <<< get4 perm48 m)) hs
            refine ⟨fun u hu => ?_, fun y hy => ?_⟩
            · by_cases hum : u = m
              · subst hum; omega
              · exact h1 u (by omega)
            · rcases h2 y hy with htb | ⟨u, hu, heq⟩
              · rw [Nat.testBit_or, Nat.testBit_shiftLeft] at htb
                rcases Bool.or_eq_true_iff.mp htb with hs' | hb
                · exact Or.inl hs'
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                  have hsub : y - get4 perm48 m = 0 := by
                    cases hd : y - get4 perm48 m with
                    | zero => rfl
                    | succ d => rw [hd] at hb; simp [Nat.testBit_succ] at hb
                  exact Or.inr ⟨m, Nat.lt_succ_self m, by omega⟩
              · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, heq⟩
      have ⟨hlt12, hsurj⟩ := hchk 12 0 hbij
      let f : V → V := fun u => ⟨get4 perm48 u.val, hlt12 u.val u.isLt⟩
      have hf_surj : Function.Surjective f := by
        intro y
        rcases hsurj y.val y.isLt with hz | ⟨u, hu, heq⟩
        · rw [Nat.zero_testBit] at hz; exact absurd hz (by decide)
        · exact ⟨⟨u, hu⟩, Fin.ext heq⟩
      let σ : Equiv.Perm V := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
      -- Now extract edge preservation from goU!
      have hgoV : ∀ (u k : Nat),
          checkIso_goV perm48 (get12 adj u) (get12 (getOv54 gi) (get4 perm48 u)) k = true →
          ∀ v < k, hasEdge adj u v = hasEdge (getOv54 gi) (get4 perm48 u) (get4 perm48 v) := by
        intro u k
        induction k with
        | zero => intro _ _ h; omega
        | succ j ih =>
          intro h v hv
          simp only [checkIso_goV, Bool.and_eq_true, beq_iff_eq] at h
          by_cases hvj : v = j
          · subst hvj; exact h.1
          · exact ih h.2 v (by omega)
      have hgoU : ∀ k : Nat, checkIso.goU adj perm48 (getOv54 gi) k = true →
          ∀ u < k, ∀ v < u, hasEdge adj u v = hasEdge (getOv54 gi) (get4 perm48 u) (get4 perm48 v) := by
        intro k
        induction k with
        | zero => intro _ _ h; omega
        | succ i ih =>
          intro h u hu v hv
          simp only [checkIso.goU, Bool.and_eq_true] at h
          by_cases hui : u = i
          · subst hui; exact hgoV u u h.1 v hv
          · exact ih h.2 u (by omega) v hv
      have hedge := hgoU 12 hok
      -- Connect getOv54 gi to overfull54[gi] via t_ov54_match!
      have hmatch := t_ov54_match
      unfold checkOv54Match at hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      have hlen54 : overfull54.length = 54 := hmatch.1
      have hgoM : ∀ (k : Nat) (ls : List (Nat × List (Nat × Nat))),
          checkOv54Match.go k ls = true →
          ∀ (i : Nat) (hi : i < ls.length), getOv54 (k + i) = adjOfEdgeList (ls[i]'hi).2 := by
        intro k ls
        induction ls generalizing k with
        | nil => intro _ _ hi; simp at hi
        | cons x xs ih =>
          intro h i hi
          simp only [checkOv54Match.go, Bool.and_eq_true, beq_iff_eq] at h
          cases i with
          | zero => simpa using h.1
          | succ j =>
            have hj : j < xs.length := by simpa using hi
            have := ih (k + 1) h.2 j hj
            rwa [show k + 1 + j = k + (j + 1) by omega] at this
      have hi_lt : gi < overfull54.length := by omega
      let g := overfull54[gi]'hi_lt
      have hg_adj : getOv54 gi = adjOfEdgeList g.2 := by
        simpa using hgoM 0 overfull54 hmatch.2 gi hi_lt
      -- Show adjOfEdgeList g.2 matches graphOfEdges g.2!
      have hadj_g : AdjOfGraph (graphOfEdges g.2) (adjOfEdgeList g.2) := by
        -- Prove for any list es of pairs in 0..11 with u ≠ v? Wait: check overfull54 has valid pairs!
        have hvalid_ov := t_valid_ov54
        have hg_val : ∀ p ∈ g.2, p.1 < 12 ∧ p.2 < 12 ∧ p.1 ≠ p.2 := by
          have hg_mem : g ∈ overfull54 := List.getElem_mem hi_lt
          have h1 := List.all_eq_true.mp hvalid_ov g hg_mem
          intro p hp
          have h2 := List.all_eq_true.mp h1 p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
          exact ⟨h2.1.1, h2.1.2, h2.2⟩
        have hfold : ∀ (es : List (Nat × Nat)) (acc : Nat),
            (∀ p ∈ es, p.1 < 12 ∧ p.2 < 12 ∧ p.1 ≠ p.2) →
            ∀ u v : V, hasEdge (es.foldl (fun a (x, y) => or12 a x y) acc) u.val v.val = true ↔
              hasEdge acc u.val v.val = true ∨ ∃ p ∈ es, (u.val = p.1 ∧ v.val = p.2) ∨ (u.val = p.2 ∧ v.val = p.1) := by
          intro es; induction es with
          | nil => intro acc _ u v; simp
          | cons q qs ih =>
            intro acc hvs u v
            have hq := hvs q (List.mem_cons_self ..)
            simp only [List.foldl_cons, ih _ (fun p hp => hvs p (List.mem_cons_of_mem _ hp)),
              hasEdge_or12 hq.1 hq.2.1 u.isLt v.isLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_cons]
            constructor
            · rintro (((ha | h1) | h2) | ⟨p, hp, hpuv⟩)
              · exact Or.inl ha
              · exact Or.inr ⟨q, Or.inl rfl, Or.inl h1⟩
              · exact Or.inr ⟨q, Or.inl rfl, Or.inr h2⟩
              · exact Or.inr ⟨p, Or.inr hp, hpuv⟩
            · rintro (ha | ⟨p, rfl | hp, h1 | h2⟩)
              · exact Or.inl (Or.inl (Or.inl ha))
              · exact Or.inl (Or.inl (Or.inr h1))
              · exact Or.inl (Or.inr h2)
              · exact Or.inr ⟨p, hp, Or.inl h1⟩
              · exact Or.inr ⟨p, hp, Or.inr h2⟩
        intro u v
        unfold adjOfEdgeList
        rw [hfold g.2 0 hg_val u v]
        have hz : hasEdge 0 u.val v.val = false := by
          rw [hasEdge_testBit _ _ _ v.isLt, Nat.zero_testBit]
        rw [hz]; simp only [Bool.false_eq_true, false_or]
        unfold graphOfEdges edgeBlock
        simp only [List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨⟨a, b⟩, hab, heq⟩
          have hv := hg_val (a, b) hab
          simp only [hv.1, hv.2.1, dite_true] at heq
          refine ⟨(a, b), hab, ?_⟩
          have hu_in : u ∈ ({⟨a, hv.1⟩, ⟨b, hv.2.1⟩} : B) := heq.symm ▸ mem_insert_self _ _
          have hv_in : v ∈ ({⟨a, hv.1⟩, ⟨b, hv.2.1⟩} : B) := heq.symm ▸ by simp
          have hne_ab : (⟨a, hv.1⟩ : V) ≠ ⟨b, hv.2.1⟩ := fun h => hv.2.2 (congrArg Fin.val h)
          have hne_uv : u ≠ v := by
            intro hEq; subst hEq
            have hc1 : ({u, u} : B).card = 1 := by simp
            have hc2 : ({⟨a, hv.1⟩, ⟨b, hv.2.1⟩} : B).card = 2 := card_pair hne_ab
            rw [heq] at hc2; omega
          simp only [mem_insert, mem_singleton] at hu_in hv_in
          rcases hu_in with h1 | h1 <;> rcases hv_in with h2 | h2
          · exact False.elim (hne_uv (h1.trans h2.symm))
          · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · exact False.elim (hne_uv (h1.trans h2.symm))
        · rintro ⟨⟨a, b⟩, hab, h1 | h2⟩
          · have hv := hg_val (a, b) hab
            refine ⟨(a, b), hab, ?_⟩
            simp only [hv.1, hv.2.1, dite_true]
            have ha : (⟨a, hv.1⟩ : V) = u := Fin.ext h1.1.symm
            have hb : (⟨b, hv.2.1⟩ : V) = v := Fin.ext h1.2.symm
            rw [ha, hb]
          · have hv := hg_val (a, b) hab
            refine ⟨(a, b), hab, ?_⟩
            simp only [hv.1, hv.2.1, dite_true]
            have ha : (⟨a, hv.1⟩ : V) = v := Fin.ext h2.2.symm
            have hb : (⟨b, hv.2.1⟩ : V) = u := Fin.ext h2.1.symm
            rw [ha, hb, E19H4Absorb7Pd9.pair_comm]
      refine ⟨g, List.getElem_mem hi_lt, σ, fun u v => ?_⟩
      by_cases huv : u = v
      · subst huv
        have hnr : ({σ u, σ u} : B) ∉ graphOfEdges g.2 := by
          intro hm
          unfold graphOfEdges edgeBlock at hm
          simp only [List.mem_toFinset, List.mem_map] at hm
          rcases hm with ⟨⟨a, b⟩, hab, heq⟩
          have hvalid_ov := t_valid_ov54
          have h1 := List.all_eq_true.mp hvalid_ov g (List.getElem_mem hi_lt)
          have h2 := List.all_eq_true.mp h1 (a, b) hab
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
          simp only [h2.1.1, h2.1.2, dite_true] at heq
          have hne_ab : (⟨a, h2.1.1⟩ : V) ≠ ⟨b, h2.1.2⟩ := fun h => h2.2 (congrArg Fin.val h)
          have hc1 : ({σ u, σ u} : B).card = 1 := by simp
          have hc2 : ({⟨a, h2.1.1⟩, ⟨b, h2.1.2⟩} : B).card = 2 := card_pair hne_ab
          rw [heq] at hc2; omega
        have hnl : ({u, u} : B) ∉ H := fun hm => pair_card_two_ne (hsimp _ hm) rfl
        exact ⟨fun h => (hnl h).elim, fun h => (hnr h).elim⟩
      · rw [hadj u v, hadj_g (σ u) (σ v), ← hg_adj]
        have hσu : (σ u).val = get4 perm48 u.val := rfl
        have hσv : (σ v).val = get4 perm48 v.val := rfl
        rw [hσu, hσv]
        by_cases hlt : v.val < u.val
        · rw [hedge u.val u.isLt v.val hlt]
        · have hgt : u.val < v.val := by have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
          have hsym1 : hasEdge adj u.val v.val = hasEdge adj v.val u.val := by
            cases h1 : hasEdge adj u.val v.val <;> cases h2 : hasEdge adj v.val u.val
            · rfl
            · exact False.elim (by have := (hadj v u).mpr h2; rw [E19H4Absorb7Pd9.pair_comm] at this; have := (hadj u v).mp this; rw [h1] at this; exact absurd this (by decide))
            · exact False.elim (by have := (hadj u v).mpr h1; rw [E19H4Absorb7Pd9.pair_comm] at this; have := (hadj v u).mp this; rw [h2] at this; exact absurd this (by decide))
            · rfl
          have hsym2 : hasEdge (getOv54 gi) (get4 perm48 u.val) (get4 perm48 v.val) =
              hasEdge (getOv54 gi) (get4 perm48 v.val) (get4 perm48 u.val) := by
            rw [hg_adj, ← hσu, ← hσv]
            cases h1 : hasEdge (adjOfEdgeList g.2) (σ u).val (σ v).val <;> cases h2 : hasEdge (adjOfEdgeList g.2) (σ v).val (σ u).val
            · rfl
            · exact False.elim (by have := (hadj_g (σ v) (σ u)).mpr h2; rw [E19H4Absorb7Pd9.pair_comm] at this; have := (hadj_g (σ u) (σ v)).mp this; rw [h1] at this; exact absurd this (by decide))
            · exact False.elim (by have := (hadj_g (σ u) (σ v)).mpr h1; rw [E19H4Absorb7Pd9.pair_comm] at this; have := (hadj_g (σ v) (σ u)).mp this; rw [h2] at this; exact absurd this (by decide))
            · rfl
          rw [hsym1, hsym2, hedge v.val v.isLt u.val hgt]
    · simp [hbij] at hok
  · rw [if_neg hgi] at hok; exact absurd hok (by decide)



-- ============================================================
-- Section 7B Part 1: Soundness of checkDirectColH0, checkLeafH, checkWConfigFast, checkOneM0
-- ============================================================

private def UsedExact (G : S) (col : B → Fin 5) (used : Nat) : Prop :=
  ∀ x : V, ∀ c : Fin 5, ((get5 used x.val &&& (1 <<< c.val)) != 0) = true ↔ ∃ e ∈ G, x ∈ e ∧ col e = c

private lemma add_edge_col_step {G0 : S} {col0 : B → Fin 5} {used0 u v cN : Nat}
    (hu : u < 12) (hv : v < 12) (huv : u ≠ v) (hcN : cN < 5)
    (hcol0 : Proper5 G0 col0) (hused0 : UsedExact G0 col0 used0)
    (hnew : ({⟨u, hu⟩, ⟨v, hv⟩} : B) ∉ G0)
    (hconf : (((get5 used0 u ||| get5 used0 v) &&& (1 <<< cN)) != 0) = false) :
    let e0 : B := {⟨u, hu⟩, ⟨v, hv⟩}
    let c : Fin 5 := ⟨cN, hcN⟩
    let G0' := insert e0 G0
    let col0' : B → Fin 5 := fun e => if e ∈ G0 then col0 e else c
    let used0' := or5 (or5 used0 u (1 <<< cN)) v (1 <<< cN)
    Proper5 G0' col0' ∧ UsedExact G0' col0' used0' := by
  intro e0 c G0' col0' used0'
  let uV : V := ⟨u, hu⟩
  let vV : V := ⟨v, hv⟩
  have hzero : ((get5 used0 u ||| get5 used0 v) &&& (1 <<< cN)) = 0 := by simpa using hconf
  rw [Nat.and_or_distrib_right] at hzero
  have hnot_u : ((get5 used0 u &&& (1 <<< cN)) != 0) = false := by
    rw [testBit_and_shift_one]
    have htb : ((get5 used0 u &&& 1 <<< cN) ||| (get5 used0 v &&& 1 <<< cN)).testBit cN = false := by rw [hzero, Nat.zero_testBit]
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at htb
    have h1 := htb.1; rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h1; simpa using h1
  have hnot_v : ((get5 used0 v &&& (1 <<< cN)) != 0) = false := by
    rw [testBit_and_shift_one]
    have htb : ((get5 used0 u &&& 1 <<< cN) ||| (get5 used0 v &&& 1 <<< cN)).testBit cN = false := by rw [hzero, Nat.zero_testBit]
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at htb
    have h2 := htb.2; rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h2; simpa using h2
  refine ⟨?_, ?_⟩
  · intro e1 he1 e2 he2 hne hmeet
    by_cases h1 : e1 ∈ G0
    · by_cases h2 : e2 ∈ G0
      · simp only [col0', h1, h2, ↓reduceIte]; exact hcol0 e1 h1 e2 h2 hne hmeet
      · have he2eq : e2 = e0 := (mem_insert.mp he2).resolve_right h2
        subst he2eq; simp only [col0', h1, h2, ↓reduceIte]; intro hceq
        obtain ⟨x, hx⟩ := hmeet
        have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
        simp only [e0, mem_insert, mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact absurd ((hused0 uV c).mpr ⟨e1, h1, hx1, hceq⟩) (by simpa [uV, c] using hnot_u)
        · exact absurd ((hused0 vV c).mpr ⟨e1, h1, hx1, hceq⟩) (by simpa [vV, c] using hnot_v)
    · have he1eq : e1 = e0 := (mem_insert.mp he1).resolve_right h1
      subst he1eq
      by_cases h2 : e2 ∈ G0
      · simp only [col0', h1, h2, ↓reduceIte]; intro hceq
        obtain ⟨x, hx⟩ := hmeet
        have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
        simp only [e0, mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact absurd ((hused0 uV c).mpr ⟨e2, h2, hx2, hceq.symm⟩) (by simpa [uV, c] using hnot_u)
        · exact absurd ((hused0 vV c).mpr ⟨e2, h2, hx2, hceq.symm⟩) (by simpa [vV, c] using hnot_v)
      · exact absurd ((mem_insert.mp he2).resolve_right h2).symm hne
  · intro x d
    dsimp only [used0']
    rw [get5_bit_or5 _ _ _ _ _ hcN d.isLt, get5_bit_or5 _ _ _ _ _ hcN d.isLt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ((h0 | ⟨hxu, hdc⟩) | ⟨hxv, hdc⟩)
      · obtain ⟨e, he, hxe, hce⟩ := (hused0 x d).mp h0
        exact ⟨e, mem_insert_of_mem he, hxe, by simp [col0', he, hce]⟩
      · refine ⟨e0, mem_insert_self _ _, ?_, ?_⟩
        · have hx : x = uV := Fin.ext hxu; subst hx; exact mem_insert_self _ _
        · dsimp only [col0', e0]; rw [if_neg hnew]; exact Fin.ext hdc.symm
      · refine ⟨e0, mem_insert_self _ _, ?_, ?_⟩
        · have hx : x = vV := Fin.ext hxv; subst hx; exact mem_insert_of_mem (mem_singleton_self _)
        · dsimp only [col0', e0]; rw [if_neg hnew]; exact Fin.ext hdc.symm
    · rintro ⟨e, he, hxe, hce⟩
      by_cases heG0 : e ∈ G0
      · simp only [col0', heG0, ↓reduceIte] at hce
        exact Or.inl (Or.inl ((hused0 x d).mpr ⟨e, heG0, hxe, hce⟩))
      · have he0 : e = e0 := (mem_insert.mp he).resolve_right heG0
        subst he0; dsimp only [col0', e0] at hce; rw [if_neg hnew] at hce
        have hdc : d.val = cN := congrArg Fin.val hce.symm
        simp only [e0, mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inl (Or.inr ⟨rfl, hdc⟩)
        · exact Or.inr ⟨rfl, hdc⟩

private lemma dch0_goE5_sound :
    ∀ (es : List (Nat × Nat)) (cv used0 : Nat) (G0 : S) (col0 : B → Fin 5),
      (∀ p ∈ es, p.1 < 12 ∧ p.2 < 12 ∧ p.1 < p.2) →
      es.Nodup →
      (∀ p ∈ es, ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) ∉ G0) →
      Proper5 G0 col0 → UsedExact G0 col0 used0 →
      ∀ cv1 used1, dch0_goE5 es cv used0 = some (cv1, used1) →
      ∃ col1 : B → Fin 5,
        let G1 : S := G0 ∪ (es.foldl (fun acc p => insert ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅)
        Proper5 G1 col1 ∧ UsedExact G1 col1 used1 := by
  intro es
  induction es with
  | nil =>
    intro cv used0 G0 col0 _ _ _ hcol0 hused0 cv1 used1 hgo
    simp only [dch0_goE5, Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨rfl, rfl⟩
    exact ⟨col0, by simpa using hcol0, by simpa [UsedExact] using hused0⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro cv used0 G0 col0 hval hnd hfresh hcol0 hused0 cv1 used1 hgo
    have hp := hval (u, v) (List.mem_cons_self ..)
    simp only [dch0_goE5] at hgo
    by_cases hconf : ((get5 used0 u ||| get5 used0 v) &&& (1 <<< (cv % 5))) != 0
    · rw [if_pos hconf] at hgo; exact absurd hgo (by simp)
    · rw [if_neg hconf] at hgo
      have hconfF : (((get5 used0 u ||| get5 used0 v) &&& (1 <<< (cv % 5))) != 0) = false := Bool.eq_false_iff.mpr hconf
      have he0_eq : ({⟨u % 12, Nat.mod_lt _ (by omega)⟩, ⟨v % 12, Nat.mod_lt _ (by omega)⟩} : B) = {⟨u, hp.1⟩, ⟨v, hp.2.1⟩} := by
        have hu : (⟨u % 12, Nat.mod_lt _ (by omega)⟩ : V) = ⟨u, hp.1⟩ := Fin.ext (Nat.mod_eq_of_lt hp.1)
        have hv : (⟨v % 12, Nat.mod_lt _ (by omega)⟩ : V) = ⟨v, hp.2.1⟩ := Fin.ext (Nat.mod_eq_of_lt hp.2.1)
        rw [hu, hv]
      have hnew0 : ({⟨u, hp.1⟩, ⟨v, hp.2.1⟩} : B) ∉ G0 := he0_eq ▸ hfresh (u, v) (List.mem_cons_self ..)
      have ⟨hcol0', hused0'⟩ := add_edge_col_step hp.1 hp.2.1 (by omega) (Nat.mod_lt cv (by omega)) hcol0 hused0 hnew0 hconfF
      have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hnot_in : (u, v) ∉ rest := (List.nodup_cons.mp hnd).1
      have hfresh' : ∀ q ∈ rest, ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) ∉ insert ({⟨u, hp.1⟩, ⟨v, hp.2.1⟩} : B) G0 := by
        intro q hq hm
        rcases mem_insert.mp hm with heq | hG0
        · have hqv := hval q (List.mem_cons_of_mem _ hq)
          have hq1 : (⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩ : V) = ⟨q.1, hqv.1⟩ := Fin.ext (Nat.mod_eq_of_lt hqv.1)
          have hq2 : (⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩ : V) = ⟨q.2, hqv.2.1⟩ := Fin.ext (Nat.mod_eq_of_lt hqv.2.1)
          rw [hq1, hq2] at heq
          have hm1 : (⟨q.1, hqv.1⟩ : V) ∈ ({⟨u, hp.1⟩, ⟨v, hp.2.1⟩} : B) := heq ▸ mem_insert_self _ _
          have hm2 : (⟨q.2, hqv.2.1⟩ : V) ∈ ({⟨u, hp.1⟩, ⟨v, hp.2.1⟩} : B) := heq ▸ by simp
          simp only [mem_insert, mem_singleton, Fin.ext_iff] at hm1 hm2
          have hquv : q = (u, v) := by
            rcases q with ⟨q1, q2⟩; dsimp at *; rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> try omega
            rfl
          exact hnot_in (hquv ▸ hq)
        · exact hfresh q (List.mem_cons_of_mem _ hq) hG0
      obtain ⟨col1, hcol1, hused1⟩ := ih (cv / 5) _ _ _ (fun q hq => hval q (List.mem_cons_of_mem _ hq)) hnd_r hfresh' hcol0' hused0' cv1 used1 hgo
      have hfold_eq :
          insert ({⟨u, hp.1⟩, ⟨v, hp.2.1⟩} : B) G0 ∪
            rest.foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ =
          G0 ∪ ((u, v) :: rest).foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ := by
        have hfl : ∀ (ls : List (Nat × Nat)) (A : S),
            ls.foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) A =
            A ∪ ls.foldl (fun acc q => insert ({⟨q.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨q.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ := by
          intro ls; induction ls with
          | nil => intro A; simp
          | cons q qs ih2 =>
            intro A; simp only [List.foldl_cons, ih2 (insert _ A), ih2 (insert _ ∅)]
            ext x; simp only [mem_union, mem_insert, notMem_empty, or_false]; tauto
        simp only [List.foldl_cons]
        rw [hfl rest (insert _ ∅), he0_eq]
        ext x; simp only [mem_union, mem_insert, notMem_empty, or_false]; tauto
      rw [hfold_eq] at hcol1 hused1
      exact ⟨col1, hcol1, hused1⟩

private lemma edgesOfAdj_nodup (adj n : Nat) : (edgesOfAdj adj n).Nodup := by
  have hgoV : ∀ (au u k : Nat) (acc : List (Nat × Nat)),
      acc.Nodup → (∀ p ∈ acc, p.1 = u → k ≤ p.2) →
      (edgesOfAdj_goV au u k acc).Nodup ∧
      (∀ p ∈ edgesOfAdj_goV au u k acc, p ∈ acc ∨ (p.1 = u ∧ p.2 < k)) := by
    intro au u k
    induction k with
    | zero => intro acc hnd _; exact ⟨hnd, fun _ hp => Or.inl hp⟩
    | succ j ih =>
      intro acc hnd hgt
      simp only [edgesOfAdj_goV]
      split_ifs with hc
      · have hnot : (u, j) ∉ acc := fun hm => by have := hgt (u, j) hm rfl; omega
        have ⟨h1, h2⟩ := ih ((u, j) :: acc) (List.nodup_cons.mpr ⟨hnot, hnd⟩) (fun p hp hp1 => by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact le_rfl
          · have := hgt p hr hp1; omega)
        refine ⟨h1, fun p hp => ?_⟩
        rcases h2 p hp with hm | hlt
        · rcases List.mem_cons.mp hm with rfl | hr
          · exact Or.inr ⟨rfl, Nat.lt_succ_self j⟩
          · exact Or.inl hr
        · exact Or.inr ⟨hlt.1, Nat.lt_succ_of_lt hlt.2⟩
      · have ⟨h1, h2⟩ := ih acc hnd (fun p hp hp1 => by have := hgt p hp hp1; omega)
        exact ⟨h1, fun p hp => (h2 p hp).imp_right fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩
  have hgoU : ∀ (k : Nat) (acc : List (Nat × Nat)),
      acc.Nodup → (∀ p ∈ acc, k ≤ p.1) →
      (edgesOfAdj.goU adj n k acc).Nodup := by
    intro k
    induction k with
    | zero => intro acc hnd _; exact hnd
    | succ i ih =>
      intro acc hnd hgt
      simp only [edgesOfAdj.goU]
      have ⟨hv1, hv2⟩ := hgoV (get12 adj i) i n acc hnd (fun p hp hp1 => by have := hgt p hp; omega)
      exact ih _ hv1 (fun p hp => by
        rcases hv2 p hp with hr | ⟨h1, _⟩
        · have := hgt p hr; omega
        · omega)
  exact hgoU n [] List.nodup_nil (by simp)

private lemma dch0_goU_sound (m wi : Nat) (hwi : wi < 12) :
    ∀ (rem u cv0 used0 : Nat) (G0 : S) (col0 : B → Fin 5),
      u + rem ≤ wi →
      (∀ e ∈ G0, ∀ a : V, a.val ≥ u → a.val < u + rem → ({a, ⟨wi, hwi⟩} : B) ≠ e) →
      Proper5 G0 col0 → UsedExact G0 col0 used0 →
      ∀ cv1 used1, dch0_goU m wi rem u cv0 used0 = some (cv1, used1) →
      ∃ col1 : B → Fin 5,
        let G1 : S := G0 ∪ (Finset.univ.filter fun a : V => u ≤ a.val ∧ a.val < u + rem ∧ (m &&& (1 <<< a.val)) != 0).image (fun a => ({a, ⟨wi, hwi⟩} : B))
        Proper5 G1 col1 ∧ UsedExact G1 col1 used1 := by
  intro rem
  induction rem with
  | zero =>
    intro u cv0 used0 G0 col0 _ _ hcol0 hused0 cv1 used1 hgo
    simp only [dch0_goU, Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨rfl, rfl⟩
    have hemp : (Finset.univ.filter fun a : V => u ≤ a.val ∧ a.val < u + 0 ∧ (m &&& (1 <<< a.val)) != 0) = ∅ := by ext a; simp; omega
    rw [hemp, image_empty, union_empty]
    exact ⟨col0, hcol0, hused0⟩
  | succ r ih =>
    intro u cv0 used0 G0 col0 hle hfresh hcol0 hused0 cv1 used1 hgo
    simp only [dch0_goU] at hgo
    have hu12 : u < 12 := by omega
    by_cases hbit : (m &&& (1 <<< u)) != 0
    · rw [if_pos hbit] at hgo
      by_cases hconf : ((get5 used0 u ||| get5 used0 wi) &&& (1 <<< (cv0 % 5))) != 0
      · rw [if_pos hconf] at hgo; exact absurd hgo (by simp)
      · rw [if_neg hconf] at hgo
        have hconfF : (((get5 used0 u ||| get5 used0 wi) &&& (1 <<< (cv0 % 5))) != 0) = false := Bool.eq_false_iff.mpr hconf
        have hnew0 : ({⟨u, hu12⟩, ⟨wi, hwi⟩} : B) ∉ G0 := fun hm =>
          hfresh _ hm ⟨u, hu12⟩ le_rfl (by dsimp; omega) rfl
        have ⟨hcol0', hused0'⟩ := add_edge_col_step hu12 hwi (by omega) (Nat.mod_lt cv0 (by omega)) hcol0 hused0 hnew0 hconfF
        have hfresh' : ∀ e ∈ insert ({⟨u, hu12⟩, ⟨wi, hwi⟩} : B) G0, ∀ a : V, a.val ≥ u + 1 → a.val < (u + 1) + r → ({a, ⟨wi, hwi⟩} : B) ≠ e := by
          intro e he a ha1 ha2 heq
          rcases mem_insert.mp he with rfl | hG0
          · have hma : a ∈ ({⟨u, hu12⟩, ⟨wi, hwi⟩} : B) := heq ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton, Fin.ext_iff] at hma
            omega
          · exact hfresh e hG0 a (by omega) (by omega) heq
        obtain ⟨col1, hcol1, hused1⟩ := ih (u + 1) (cv0 / 5) _ _ _ (by omega) hfresh' hcol0' hused0' cv1 used1 hgo
        have hGeq : insert ({⟨u, hu12⟩, ⟨wi, hwi⟩} : B) G0 ∪
              (Finset.univ.filter fun a : V => u + 1 ≤ a.val ∧ a.val < u + 1 + r ∧ (m &&& (1 <<< a.val)) != 0).image (fun a => ({a, ⟨wi, hwi⟩} : B)) =
            G0 ∪ (Finset.univ.filter fun a : V => u ≤ a.val ∧ a.val < u + (r + 1) ∧ (m &&& (1 <<< a.val)) != 0).image (fun a => ({a, ⟨wi, hwi⟩} : B)) := by
          ext e; simp only [mem_union, mem_insert, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ((rfl | hG0) | ⟨a, ⟨h1, h2, h3⟩, rfl⟩)
            · exact Or.inr ⟨⟨u, hu12⟩, ⟨le_rfl, by dsimp; omega, hbit⟩, rfl⟩
            · exact Or.inl hG0
            · exact Or.inr ⟨a, ⟨by omega, by omega, h3⟩, rfl⟩
          · rintro (hG0 | ⟨a, ⟨h1, h2, h3⟩, rfl⟩)
            · exact Or.inl (Or.inr hG0)
            · by_cases hau : a.val = u
              · exact Or.inl (Or.inl (by have hEq : a = ⟨u, hu12⟩ := Fin.ext hau; rw [hEq]))
              · exact Or.inr ⟨a, ⟨by omega, by omega, h3⟩, rfl⟩
        rw [hGeq] at hcol1 hused1
        exact ⟨col1, hcol1, hused1⟩
    · rw [if_neg hbit] at hgo
      obtain ⟨col1, hcol1, hused1⟩ := ih (u + 1) cv0 used0 G0 col0 (by omega)
        (fun e he a ha1 ha2 => hfresh e he a (by omega) (by omega)) hcol0 hused0 cv1 used1 hgo
      have hGeq : G0 ∪ (Finset.univ.filter fun a : V => u + 1 ≤ a.val ∧ a.val < u + 1 + r ∧ (m &&& (1 <<< a.val)) != 0).image (fun a => ({a, ⟨wi, hwi⟩} : B)) =
          G0 ∪ (Finset.univ.filter fun a : V => u ≤ a.val ∧ a.val < u + (r + 1) ∧ (m &&& (1 <<< a.val)) != 0).image (fun a => ({a, ⟨wi, hwi⟩} : B)) := by
        ext e; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro (hG0 | ⟨a, ⟨h1, h2, h3⟩, rfl⟩)
          · exact Or.inl hG0
          · exact Or.inr ⟨a, ⟨by omega, by omega, h3⟩, rfl⟩
        · rintro (hG0 | ⟨a, ⟨h1, h2, h3⟩, rfl⟩)
          · exact Or.inl hG0
          · have hne : a.val ≠ u := fun h => hbit (h ▸ h3)
            exact Or.inr ⟨a, ⟨by omega, by omega, h3⟩, rfl⟩
      rw [hGeq] at hcol1 hused1
      exact ⟨col1, hcol1, hused1⟩

private lemma dch0_goW_sound (s : Nat) :
    ∀ (ms : List Nat) (i cv0 used0 : Nat) (G0 : S) (col0 : B → Fin 5),
      s + i + ms.length ≤ 12 →
      (∀ e ∈ G0, ∀ x ∈ e, x.val < s + i) →
      Proper5 G0 col0 → UsedExact G0 col0 used0 →
      ∀ used1, dch0_goW s i ms cv0 used0 = some used1 →
      ∃ col1 : B → Fin 5,
        let G1 : S := G0 ∪ (Finset.univ.filter fun p : V × V =>
          p.1.val < s ∧ s + i ≤ p.2.val ∧ p.2.val < s + i + ms.length ∧
          (((ms.getD (p.2.val - (s + i)) 0) &&& (1 <<< p.1.val)) != 0)).image (fun p => ({p.1, p.2} : B))
        Proper5 G1 col1 ∧ UsedExact G1 col1 used1 := by
  intro ms
  induction ms with
  | nil =>
    intro i cv0 used0 G0 col0 _ _ hcol0 hused0 used1 hgo
    simp only [dch0_goW, Option.some.injEq] at hgo; subst hgo
    have hemp : (Finset.univ.filter fun p : V × V =>
        p.1.val < s ∧ s + i ≤ p.2.val ∧ p.2.val < s + i + ([] : List Nat).length ∧
        (((([] : List Nat).getD (p.2.val - (s + i)) 0) &&& (1 <<< p.1.val)) != 0)) = ∅ := by ext p; simp
    rw [hemp, image_empty, union_empty]
    exact ⟨col0, hcol0, hused0⟩
  | cons m rest ih =>
    intro i cv0 used0 G0 col0 hle hltG0 hcol0 hused0 used1 hgo
    simp only [dch0_goW] at hgo
    cases hU : dch0_goU m (s + i) s 0 cv0 used0 with
    | none => rw [hU] at hgo; exact absurd hgo (by simp)
    | some p2 =>
      rcases p2 with ⟨cv2, used2⟩
      rw [hU] at hgo
      have hsi12 : s + i < 12 := by simp at hle; omega
      have hfresh0 : ∀ e ∈ G0, ∀ a : V, a.val ≥ 0 → a.val < 0 + s → ({a, ⟨s + i, hsi12⟩} : B) ≠ e := by
        intro e he a _ _ heq
        have hmem : (⟨s + i, hsi12⟩ : V) ∈ e := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        have := hltG0 e he _ hmem; dsimp at this; omega
      obtain ⟨col2, hcol2, hused2⟩ := dch0_goU_sound m (s + i) hsi12 s 0 cv0 used0 G0 col0 (by omega) hfresh0 hcol0 hused0 cv2 used2 hU
      let G2 : S := G0 ∪ (Finset.univ.filter fun a : V => 0 ≤ a.val ∧ a.val < 0 + s ∧ (m &&& (1 <<< a.val)) != 0).image (fun a => ({a, ⟨s + i, hsi12⟩} : B))
      have hltG2 : ∀ e ∈ G2, ∀ x ∈ e, x.val < s + (i + 1) := by
        intro e he x hx
        rcases mem_union.mp he with h0 | h1
        · have := hltG0 e h0 x hx; omega
        · rcases mem_image.mp h1 with ⟨a, ha, rfl⟩
          have ha2 := (mem_filter.mp ha).2.2.1
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · omega
          · dsimp; omega
      obtain ⟨col1, hcol1, hused1⟩ := ih (i + 1) cv2 used2 G2 col2 (by simp at hle ⊢; omega) hltG2 hcol2 hused2 used1 hgo
      have hGeq : G2 ∪ (Finset.univ.filter fun p : V × V =>
            p.1.val < s ∧ s + (i + 1) ≤ p.2.val ∧ p.2.val < s + (i + 1) + rest.length ∧
            (((rest.getD (p.2.val - (s + (i + 1))) 0) &&& (1 <<< p.1.val)) != 0)).image (fun p => ({p.1, p.2} : B)) =
          G0 ∪ (Finset.univ.filter fun p : V × V =>
            p.1.val < s ∧ s + i ≤ p.2.val ∧ p.2.val < s + i + (m :: rest).length ∧
            ((((m :: rest).getD (p.2.val - (s + i)) 0) &&& (1 <<< p.1.val)) != 0)).image (fun p => ({p.1, p.2} : B)) := by
        ext e; simp only [G2, mem_union, mem_image, mem_filter, mem_univ, true_and, List.length_cons]
        constructor
        · rintro ((h0 | ⟨a, ⟨_, ha2, ha3⟩, rfl⟩) | ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩)
          · exact Or.inl h0
          · refine Or.inr ⟨(a, ⟨s + i, hsi12⟩), ⟨by dsimp; omega, le_rfl, by dsimp; omega, ?_⟩, rfl⟩
            dsimp; rw [Nat.sub_self]; simpa using ha3
          · refine Or.inr ⟨p, ⟨h1, by omega, by omega, ?_⟩, rfl⟩
            have hsub : p.2.val - (s + i) = (p.2.val - (s + (i + 1))) + 1 := by omega
            rw [hsub]; simpa using h4
        · rintro (h0 | ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩)
          · exact Or.inl (Or.inl h0)
          · by_cases hp2 : p.2.val = s + i
            · refine Or.inl (Or.inr ⟨p.1, ⟨Nat.zero_le _, by omega, ?_⟩, ?_⟩)
              · rw [hp2, Nat.sub_self] at h4; simpa using h4
              · have hp2_eq : (⟨s + i, hsi12⟩ : V) = p.2 := Fin.ext hp2.symm
                rw [hp2_eq]
            · refine Or.inr ⟨p, ⟨h1, by omega, by omega, ?_⟩, rfl⟩
              have hsub : p.2.val - (s + i) = (p.2.val - (s + (i + 1))) + 1 := by omega
              rw [hsub] at h4; simpa using h4
      rw [hGeq] at hcol1 hused1
      exact ⟨col1, hcol1, hused1⟩

private def edgesInS5 (H : S) (s : Nat) : S := H.filter fun e => ∀ x ∈ e, x.val < s
private def edgesNotInW (H : S) (s : Nat) : S := H.filter fun e => ∃ x ∈ e, x.val < s
private def edgesInW (H : S) (s : Nat) : S := H.filter fun e => ∀ x ∈ e, s ≤ x.val

private def MatchesH0 (H : S) (s nw adj5 : Nat) (wMasks : List Nat) : Prop :=
  s + nw ≤ 12 ∧ wMasks.length = nw ∧
  (∀ e ∈ H, ∀ x ∈ e, x.val < s + nw) ∧
  (∀ m ∈ wMasks, m < 4096 ∧ ∀ u : Nat, ((m &&& (1 <<< u)) != 0) = true → u < s) ∧
  AdjOfGraph (edgesInS5 H s) adj5 ∧
  (∀ (u : V) (i : Nat) (hsi : s + i < 12), i < nw → u.val < s →
    (({u, ⟨s + i, hsi⟩} : B) ∈ H ↔ (((wMasks.getD i 0) &&& (1 <<< u.val)) != 0) = true))

private lemma popc12_le_12 {m : Nat} (hm : m < 4096) : popc12 m ≤ 12 := by
  rw [popc12_eq_card hm]
  exact (card_filter_le _ _).trans (by simp [V])

private lemma wcf_buildWS5_get4 :
    ∀ (ms : List Nat) (i0 acc : Nat),
      (∀ m ∈ ms, m < 4096) →
      ∀ j, get4 (wcf_buildWS5 i0 ms acc) j =
        if i0 ≤ j ∧ j < i0 + ms.length then popc12 (ms.getD (j - i0) 0) else get4 acc j := by
  intro ms
  induction ms with
  | nil => intro i0 acc _ j; simp [wcf_buildWS5]
  | cons m rest ih =>
    intro i0 acc hlt j
    simp only [wcf_buildWS5, List.length_cons]
    have hm16 : popc12 m < 16 := lt_of_le_of_lt (popc12_le_12 (hlt m (List.mem_cons_self ..))) (by omega)
    rw [ih (i0 + 1) _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) j, get4_set4 _ _ _ _ hm16]
    by_cases hji : j = i0
    · subst hji
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + rest.length) := by omega
      have h2 : j ≤ j ∧ j < j + (rest.length + 1) := by omega
      rw [if_neg h1, if_pos rfl, if_pos h2, Nat.sub_self]; simp
    · by_cases hgt : i0 + 1 ≤ j ∧ j < i0 + 1 + rest.length
      · have h2 : i0 ≤ j ∧ j < i0 + (rest.length + 1) := by omega
        rw [if_pos hgt, if_pos h2]
        have hsub : j - i0 = (j - (i0 + 1)) + 1 := by omega
        rw [hsub]; simp
      · have h2 : ¬ (i0 ≤ j ∧ j < i0 + (rest.length + 1)) := by omega
        rw [if_neg hgt, if_neg hji, if_neg h2]

private lemma checkDirectColH0_core {H : S} {mode s nw adj5 wS5 : Nat} {wMasks : List Nat} {bs bs' : BS}
    (hsimp : IsSimpleGraph H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hok : checkDirectColH0 mode s nw wS5 (edgesOfAdj adj5 s) wMasks bs = (true, bs')) :
    ∃ col0 : B → Fin 5, Proper5 (edgesNotInW H s) col0 ∧
      ∃ used : Nat, UsedExact (edgesNotInW H s) col0 used ∧ dch0_chkW mode s wS5 used nw = true := by
  unfold checkDirectColH0 at hok; dsimp only at hok
  cases hE5 : dch0_goE5 (edgesOfAdj adj5 s) (readColVal bs _).1 0 with
  | none => rw [hE5] at hok; simp at hok
  | some p1 =>
    rcases p1 with ⟨cv1, used1⟩; rw [hE5] at hok; dsimp only at hok
    cases hW : dch0_goW s 0 wMasks cv1 used1 with
    | none => rw [hW] at hok; simp at hok
    | some used =>
      rw [hW] at hok
      have hchk : dch0_chkW mode s wS5 used nw = true := (Prod.mk.inj hok).1
      rcases hm0 with ⟨hsnw, hlen, hvert, _, hadj5, hwm⟩
      have hspec := (edgesOfAdj_mem_spec adj5 s (by omega)).1
      obtain ⟨col5, hcol5, hused5⟩ := dch0_goE5_sound (edgesOfAdj adj5 s) _ 0 ∅ (fun _ => 0)
        (fun p hp => by have := hspec p hp; exact ⟨by omega, by omega, this.2.2.1⟩)
        (edgesOfAdj_nodup adj5 s) (fun _ _ => by simp)
        (fun _ h => (notMem_empty _ h).elim)
        (fun x c => ⟨fun h => by unfold get5 at h; simp at h, fun ⟨_, h, _, _⟩ => (notMem_empty _ h).elim⟩)
        cv1 used1 hE5
      have hE5_eq : ∅ ∪ (edgesOfAdj adj5 s).foldl
          (fun acc p => insert ({⟨p.1 % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 12, Nat.mod_lt _ (by omega)⟩} : B) acc) ∅ =
          edgesInS5 H s := by
        rw [empty_union]
        exact foldl_edges_eq (fun e he => hsimp e (mem_filter.mp he).1) (by omega) hadj5 (fun e he x hx => (mem_filter.mp he).2 x hx)
      rw [hE5_eq] at hcol5 hused5
      obtain ⟨col0, hcol0, hused0⟩ := dch0_goW_sound s wMasks 0 cv1 used1 (edgesInS5 H s) col5
        (by omega) (fun e he x hx => by have := (mem_filter.mp he).2 x hx; omega) hcol5 hused5 used hW
      have hH0_eq : edgesInS5 H s ∪ (Finset.univ.filter fun p : V × V =>
            p.1.val < s ∧ s + 0 ≤ p.2.val ∧ p.2.val < s + 0 + wMasks.length ∧
            (((wMasks.getD (p.2.val - (s + 0)) 0) &&& (1 <<< p.1.val)) != 0)).image (fun p => ({p.1, p.2} : B)) =
          edgesNotInW H s := by
        ext e; simp only [edgesInS5, edgesNotInW, mem_union, mem_filter, mem_image, mem_univ, true_and, Nat.add_zero, hlen]
        constructor
        · rintro (⟨heH, hall⟩ | ⟨⟨u, w⟩, ⟨hu, hws, hwnw, hbit⟩, rfl⟩)
          · obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (hsimp e heH)
            exact ⟨heH, u, mem_insert_self _ _, hall u (mem_insert_self _ _)⟩
          · dsimp only at hu hws hwnw hbit
            have hw12 : w.val < 12 := w.isLt
            have hw_eq : w = ⟨s + (w.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
            have heH : ({u, w} : B) ∈ H := by
              rw [hw_eq]; exact (hwm u (w.val - s) (by omega) (by omega) hu).mpr hbit
            exact ⟨heH, u, mem_insert_self _ _, hu⟩
        · rintro ⟨heH, x, hxe, hxs⟩
          obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hsimp e heH)
          by_cases hall : ∀ y ∈ ({u, v} : B), y.val < s
          · exact Or.inl ⟨heH, hall⟩
          · push_neg at hall
            obtain ⟨w, hwm2, hws⟩ := hall
            have hwnw : w.val < s + nw := hvert _ heH w hwm2
            have hne_xw : x ≠ w := fun h => by subst h; omega
            have heq : ({u, v} : B) = {x, w} := edge_eq_of_mem (hsimp _ heH) hxe hwm2 hne_xw
            rw [heq]
            have hw_eq : w = ⟨s + (w.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
            have hbit : (((wMasks.getD (w.val - s) 0) &&& (1 <<< x.val)) != 0) = true :=
              (hwm x (w.val - s) (by omega) (by omega) hxs).mp (by rwa [← hw_eq, ← heq])
            exact Or.inr ⟨(x, w), ⟨hxs, hws, hwnw, hbit⟩, rfl⟩
      rw [hH0_eq] at hcol0 hused0
      exact ⟨col0, hcol0, used, hused0, hchk⟩

private lemma dch0_chkW_spec (mode s wS5 used : Nat) :
    ∀ k : Nat, dch0_chkW mode s wS5 used k = true →
      ∀ i < k, (get4 wS5 i = 2 ∨ get4 wS5 i = 3) →
        (mode = 0 → (get5 used (s + i) &&& 0x18) = 0x18) ∧
        (mode ≠ 0 → (get5 used (s + i) &&& 0x03) = 0) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro h i hi hd
    simp only [dch0_chkW, Bool.and_eq_true] at h
    by_cases him : i = m
    · subst him
      have h1 := h.1
      have hcond : (get4 wS5 i == 2 || get4 wS5 i == 3) = true := by
        rcases hd with h2 | h3
        · simp [h2]
        · simp [h3]
      rw [if_pos hcond] at h1
      constructor
      · intro hm0; subst hm0; simpa using h1
      · intro hmne; rw [if_neg (by simp [hmne])] at h1; simpa using h1
    · exact ih h.2 i (by omega) hd

private lemma deg_H_eq_H0_add_HW {H : S} (s : Nat) (x : V) :
    PairDegree H x = PairDegree (edgesNotInW H s) x + PairDegree (edgesInW H s) x := by
  unfold PairDegree edgesNotInW edgesInW
  have hunion : H.filter (fun e => x ∈ e) =
      ((H.filter fun e => ∃ y ∈ e, y.val < s).filter fun e => x ∈ e) ∪
      ((H.filter fun e => ∀ y ∈ e, s ≤ y.val).filter fun e => x ∈ e) := by
    ext e; simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨heH, hxe⟩
      by_cases h : ∃ y ∈ e, y.val < s
      · exact Or.inl ⟨⟨heH, h⟩, hxe⟩
      · push_neg at h; exact Or.inr ⟨⟨heH, h⟩, hxe⟩
    · rintro (⟨⟨heH, _⟩, hxe⟩ | ⟨⟨heH, _⟩, hxe⟩) <;> exact ⟨heH, hxe⟩
  have hdisj : Disjoint ((H.filter fun e => ∃ y ∈ e, y.val < s).filter fun e => x ∈ e)
      ((H.filter fun e => ∀ y ∈ e, s ≤ y.val).filter fun e => x ∈ e) := by
    rw [disjoint_left]; intro e h1 h2
    obtain ⟨y, hye, hys⟩ := (mem_filter.mp (mem_filter.mp h1).1).2
    have hge := (mem_filter.mp (mem_filter.mp h2).1).2 y hye
    omega
  rw [hunion, card_union_of_disjoint hdisj]

private lemma deg_H0_at_W {H : S} {s nw adj5 : Nat} {wMasks : List Nat}
    (hsimp : IsSimpleGraph H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    {i : Nat} (hi : i < nw) :
    PairDegree (edgesNotInW H s) ⟨s + i, by have := hm0.1; omega⟩ = popc12 (wMasks.getD i 0) := by
  rcases hm0 with ⟨hsnw, hlen, hvert, hsub, hadj5, hwm⟩
  let wi : V := ⟨s + i, by omega⟩
  have hi' : i < wMasks.length := by omega
  have hm_eq : wMasks.getD i 0 = wMasks[i]'hi' := by simp [List.getD_eq_getElem?_getD, hi']
  have hm_info := hsub (wMasks.getD i 0) (hm_eq ▸ List.getElem_mem hi')
  have hdnb : PairDegree (edgesNotInW H s) wi = (nb (edgesNotInW H s) wi).card := deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) wi
  rw [hdnb, popc12_eq_card hm_info.1]
  congr 1; ext u
  simp only [nb, edgesNotInW, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨heH, x, hxe, hxs⟩
    have hus : u.val < s := by
      simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · dsimp [wi] at hxs; omega
      · exact hxs
    exact (hwm u i (by omega) hi hus).mp (E19H4Absorb7Pd9.pair_comm wi u ▸ heH)
  · intro hbit
    have hus : u.val < s := hm_info.2 u.val hbit
    have heH : ({wi, u} : B) ∈ H := E19H4Absorb7Pd9.pair_comm u wi ▸ (hwm u i (by omega) hi hus).mpr hbit
    exact ⟨heH, u, mem_insert_of_mem (mem_singleton_self _), hus⟩

-- Magic2 (mode = 0) soundness: checkDirectColH0 0 ... = true -> FiveEdgeColorable H!
private lemma checkDirectColH0_mode0_sound {H : S} {s nw adj5 : Nat} {wMasks : List Nat} {bs bs' : BS}
    (hsimp : IsSimpleGraph H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hdegW : ∀ i : Nat, (hi : i < nw) → PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ 4)
    (hw2 : ∀ m ∈ wMasks, 2 ≤ popc12 m)
    (hok : checkDirectColH0 0 s nw (wcf_buildWS5 0 wMasks 0) (edgesOfAdj adj5 s) wMasks bs = (true, bs')) :
    FiveEdgeColorable H := by
  obtain ⟨col0, hcol0, used, hused0, hchk⟩ := checkDirectColH0_core hsimp hm0 hok
  have hchkS := dch0_chkW_spec 0 s (wcf_buildWS5 0 wMasks 0) used nw hchk
  have hsnw := hm0.1; have hlen := hm0.2.1; have hvert := hm0.2.2.1; have hsub := hm0.2.2.2.1
  let HW := edgesInW H s
  let L : V → Finset (Fin 3) := fun v =>
    Finset.univ.filter fun c : Fin 3 => ∀ e ∈ edgesNotInW H s, v ∈ e → col0 e ≠ Fin.castLE (by omega) c
  have hdegHW : ∀ v : V, PairDegree HW v ≤ 2 := by
    intro v
    by_cases hvW : s ≤ v.val ∧ v.val < s + nw
    · let i := v.val - s
      have hi : i < nw := by omega
      have hveq : v = ⟨s + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have h4 := hdegW i hi
      have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
      have hd0 := deg_H0_at_W hsimp hm0 hi
      have hi' : i < wMasks.length := by omega
      have h2 : 2 ≤ popc12 (wMasks.getD i 0) := hw2 _ (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
      rw [hveq]; dsimp only [HW]; omega
    · have h0 : PairDegree HW v = 0 := by
        unfold PairDegree HW edgesInW; rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        have he1 := mem_filter.mp he; have he2 := mem_filter.mp he1.1
        have hlt := hvert e he2.1 v he1.2; have hge := he2.2 v he1.2; omega
      omega
  have h34_used : ∀ (i : Nat) (hi : i < nw), popc12 (wMasks.getD i 0) = 2 ∨ popc12 (wMasks.getD i 0) = 3 →
      (∃ e ∈ edgesNotInW H s, (⟨s + i, by omega⟩ : V) ∈ e ∧ col0 e = (3 : Fin 5)) ∧
      (∃ e ∈ edgesNotInW H s, (⟨s + i, by omega⟩ : V) ∈ e ∧ col0 e = (4 : Fin 5)) := by
    intro i hi hd
    have hws5 : get4 (wcf_buildWS5 0 wMasks 0) i = popc12 (wMasks.getD i 0) := by
      rw [wcf_buildWS5_get4 wMasks 0 0 (fun m hm => (hsub m hm).1) i]
      simp [hi, hlen]
    have h18 := (hchkS i hi (by rwa [hws5])).1 rfl
    have hbit3 : ((get5 used (s + i) &&& (1 <<< 3)) != 0) = true := by
      rw [testBit_and_shift_one]
      have : (get5 used (s + i) &&& 0x18).testBit 3 = (0x18 : Nat).testBit 3 := congrArg (fun x => x.testBit 3) h18
      rw [Nat.testBit_and] at this
      have ht : (0x18 : Nat).testBit 3 = true := by decide
      rw [ht, Bool.and_true] at this; exact this
    have hbit4 : ((get5 used (s + i) &&& (1 <<< 4)) != 0) = true := by
      rw [testBit_and_shift_one]
      have : (get5 used (s + i) &&& 0x18).testBit 4 = (0x18 : Nat).testBit 4 := congrArg (fun x => x.testBit 4) h18
      rw [Nat.testBit_and] at this
      have ht : (0x18 : Nat).testBit 4 = true := by decide
      rw [ht, Bool.and_true] at this; exact this
    exact ⟨(hused0 ⟨s + i, by omega⟩ 3).mp hbit3, (hused0 ⟨s + i, by omega⟩ 4).mp hbit4⟩
  have hL2 : ∀ v : V, PairDegree HW v = 2 → L v = Finset.univ := by
    intro v hv2
    have hvW : s ≤ v.val ∧ v.val < s + nw := by
      by_contra hno
      have h0 : PairDegree HW v = 0 := by
        unfold PairDegree HW edgesInW; rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he; have he1 := mem_filter.mp he; have he2 := mem_filter.mp he1.1
        have := hvert e he2.1 v he1.2; have := he2.2 v he1.2; omega
      omega
    let i := v.val - s; have hi : i < nw := by omega
    have hveq : v = ⟨s + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hveq] at hv2 ⊢
    have h4 := hdegW i hi
    have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
    have hd0 := deg_H0_at_W hsimp hm0 hi
    have hi' : i < wMasks.length := by omega
    have h2ge : 2 ≤ popc12 (wMasks.getD i 0) := hw2 _ (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
    have hpc2 : popc12 (wMasks.getD i 0) = 2 := by dsimp [HW] at hv2; omega
    obtain ⟨⟨e3, he3, hv3, hc3⟩, ⟨e4, he4, hv4, hc4⟩⟩ := h34_used i hi (Or.inl hpc2)
    have hne34 : e3 ≠ e4 := fun h => by subst h; rw [hc3] at hc4; exact absurd hc4 (by decide)
    have hset : ({e3, e4} : Finset B) = (edgesNotInW H s).filter (fun e => (⟨s + i, by omega⟩ : V) ∈ e) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨he3, hv3⟩
        · exact mem_filter.mpr ⟨he4, hv4⟩
      · rw [card_pair hne34]; change PairDegree (edgesNotInW H s) _ ≤ 2; omega
    ext c; simp only [L, mem_filter, mem_univ, true_and, iff_true]
    intro e he hve
    have hm : e ∈ ({e3, e4} : Finset B) := hset.symm ▸ mem_filter.mpr ⟨he, hve⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hc3]; intro h; have := congrArg Fin.val h; have hc := c.isLt; simp at this; omega
    · rw [hc4]; intro h; have := congrArg Fin.val h; have hc := c.isLt; simp at this; omega
  have hL1 : ∀ v : V, PairDegree HW v = 1 → 2 ≤ (L v).card := by
    intro v hv1
    have hvW : s ≤ v.val ∧ v.val < s + nw := by
      by_contra hno
      have h0 : PairDegree HW v = 0 := by
        unfold PairDegree HW edgesInW; rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he; have he1 := mem_filter.mp he; have he2 := mem_filter.mp he1.1
        have := hvert e he2.1 v he1.2; have := he2.2 v he1.2; omega
      omega
    let i := v.val - s; have hi : i < nw := by omega
    have hveq : v = ⟨s + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hveq] at hv1 ⊢
    have h4 := hdegW i hi
    have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
    have hd0 := deg_H0_at_W hsimp hm0 hi
    have hi' : i < wMasks.length := by omega
    have h2ge : 2 ≤ popc12 (wMasks.getD i 0) := hw2 _ (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
    have hpc23 : popc12 (wMasks.getD i 0) = 2 ∨ popc12 (wMasks.getD i 0) = 3 := by dsimp [HW] at hv1; omega
    obtain ⟨⟨e3, he3, hv3, hc3⟩, ⟨e4, he4, hv4, hc4⟩⟩ := h34_used i hi hpc23
    have hne34 : e3 ≠ e4 := fun h => by subst h; rw [hc3] at hc4; exact absurd hc4 (by decide)
    let inc := (edgesNotInW H s).filter fun e => (⟨s + i, by omega⟩ : V) ∈ e
    let inc012 := inc.filter fun e => (col0 e).val < 3
    have hsub34 : ({e3, e4} : Finset B) ⊆ inc \ inc012 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he3, hv3⟩, fun h => by have := (mem_filter.mp h).2; rw [hc3] at this; simp at this⟩
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he4, hv4⟩, fun h => by have := (mem_filter.mp h).2; rw [hc4] at this; simp at this⟩
    have hcard_inc012 : inc012.card ≤ 1 := by
      have h1 : ({e3, e4} : Finset B).card ≤ (inc \ inc012).card := card_le_card hsub34
      rw [card_pair hne34] at h1
      have h2 : (inc \ inc012).card + inc012.card = inc.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      have h3 : inc.card ≤ 3 := by change PairDegree (edgesNotInW H s) _ ≤ 3; omega
      omega
    have hbad : (Finset.univ \ L ⟨s + i, by omega⟩).card ≤ inc012.card := by
      let f : B → Fin 3 := fun e => if h : (col0 e).val < 3 then ⟨(col0 e).val, h⟩ else 0
      have hsub_img : Finset.univ \ L ⟨s + i, by omega⟩ ⊆ inc012.image f := by
        intro c hc
        have hnotL : c ∉ L ⟨s + i, by omega⟩ := (mem_sdiff.mp hc).2
        simp only [L, mem_filter, mem_univ, true_and, not_forall, Classical.not_not] at hnotL
        obtain ⟨e, he, hve, hce⟩ := hnotL
        have hlt3 : (col0 e).val < 3 := by rw [hce]; exact c.isLt
        refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, hve⟩, hlt3⟩, ?_⟩
        simp only [f, hlt3, dite_true]; apply Fin.ext; dsimp; rw [hce]; rfl
      exact (card_le_card hsub_img).trans card_image_le
    have htot : (Finset.univ \ L ⟨s + i, by omega⟩).card + (L ⟨s + i, by omega⟩).card = 3 := by
      rw [card_sdiff_add_card_eq_card (subset_univ _)]; simp
    omega
  obtain ⟨colW, hcolWL, hcolW⟩ := list_color_deg_le_two HW.card HW L rfl
    (fun e he => hsimp e (mem_filter.mp he).1) hdegHW hL2 hL1
  refine ⟨fun e => if e ∈ edgesNotInW H s then col0 e else Fin.castLE (by omega) (colW e), ?_⟩
  intro e1 he1 e2 he2 hne hmeet
  by_cases h1 : e1 ∈ edgesNotInW H s
  · by_cases h2 : e2 ∈ edgesNotInW H s
    · simp only [h1, h2, ↓reduceIte]; exact hcol0 e1 h1 e2 h2 hne hmeet
    · have h2W : e2 ∈ HW := mem_filter.mpr ⟨he2, fun y hy => by
        by_contra hlt; exact h2 (mem_filter.mpr ⟨he2, y, hy, by omega⟩)⟩
      simp only [h1, h2, ↓reduceIte]
      obtain ⟨v, hv⟩ := hmeet
      have hv1 := (mem_inter.mp hv).1; have hv2 := (mem_inter.mp hv).2
      exact (mem_filter.mp (hcolWL e2 h2W v hv2)).2 e1 h1 hv1
  · have h1W : e1 ∈ HW := mem_filter.mpr ⟨he1, fun y hy => by
      by_contra hlt; exact h1 (mem_filter.mpr ⟨he1, y, hy, by omega⟩)⟩
    by_cases h2 : e2 ∈ edgesNotInW H s
    · simp only [h1, h2, ↓reduceIte]
      obtain ⟨v, hv⟩ := hmeet
      have hv1 := (mem_inter.mp hv).1; have hv2 := (mem_inter.mp hv).2
      exact ((mem_filter.mp (hcolWL e1 h1W v hv1)).2 e2 h2 hv2).symm
    · have h2W : e2 ∈ HW := mem_filter.mpr ⟨he2, fun y hy => by
        by_contra hlt; exact h2 (mem_filter.mpr ⟨he2, y, hy, by omega⟩)⟩
      simp only [h1, h2, ↓reduceIte]; intro hceq
      exact hcolW e1 h1W e2 h2W hne hmeet (Fin.ext (by simpa using congrArg Fin.val hceq))

-- Magic3 (mode = 1) soundness
private def HasM3Col (H : S) (s nw : Nat) (wMasks : List Nat) : Prop :=
  ∃ col0 : B → Fin 5, Proper5 (edgesNotInW H s) col0 ∧
    ∀ v : V, s ≤ v.val → v.val < s + nw →
      (popc12 (wMasks.getD (v.val - s) 0) = 2 ∨ popc12 (wMasks.getD (v.val - s) 0) = 3) →
      ∀ e ∈ edgesNotInW H s, v ∈ e → col0 e ≠ (0 : Fin 5) ∧ col0 e ≠ (1 : Fin 5)

private lemma checkDirectColH0_mode1_sound {H : S} {s nw adj5 : Nat} {wMasks : List Nat} {bs bs' : BS}
    (hsimp : IsSimpleGraph H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hok : checkDirectColH0 1 s nw (wcf_buildWS5 0 wMasks 0) (edgesOfAdj adj5 s) wMasks bs = (true, bs')) :
    HasM3Col H s nw wMasks := by
  obtain ⟨col0, hcol0, used, hused0, hchk⟩ := checkDirectColH0_core hsimp hm0 hok
  have hchkS := dch0_chkW_spec 1 s (wcf_buildWS5 0 wMasks 0) used nw hchk
  have hlen := hm0.2.1; have hsub := hm0.2.2.2.1
  refine ⟨col0, hcol0, fun v hvs hvnw hd e he hve => ?_⟩
  let i := v.val - s; have hi : i < nw := by omega
  have hveq : v.val = s + i := by omega
  have hws5 : get4 (wcf_buildWS5 0 wMasks 0) i = popc12 (wMasks.getD i 0) := by
    rw [wcf_buildWS5_get4 wMasks 0 0 (fun m hm => (hsub m hm).1) i]; simp [hi, hlen]
  have h03 := (hchkS i hi (by rwa [hws5])).2 (by omega)
  constructor
  · intro hc0
    have hbit := (hused0 v 0).mpr ⟨e, he, hve, hc0⟩
    rw [testBit_and_shift_one, hveq] at hbit; dsimp only [Fin.val_zero] at hbit
    have := congrArg (fun x => x.testBit 0) h03
    rw [Nat.testBit_and, hbit, Nat.zero_testBit] at this; exact absurd this (by decide)
  · intro hc1
    have hbit := (hused0 v 1).mpr ⟨e, he, hve, hc1⟩
    rw [testBit_and_shift_one, hveq] at hbit; dsimp only [Fin.val_one] at hbit
    have := congrArg (fun x => x.testBit 1) h03
    rw [Nat.testBit_and, hbit, Nat.zero_testBit] at this; exact absurd this (by decide)

-- Soundness of checkLeafH!
private lemma checkLeafH_sound {H : S} {s nw adj5 adj : Nat} {m3 : Bool} {wMasks : List Nat} {bs bs' : BS}
    (hcrit : FiveCritical H) (hm0 : MatchesH0 H s nw adj5 wMasks) (hadj : AdjOfGraph H adj)
    (hdegW : ∀ i : Nat, (hi : i < nw) → PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ 4)
    (hw2 : ∀ m ∈ wMasks, 2 ≤ popc12 m)
    (hm3 : m3 = true → HasM3Col H s nw wMasks)
    (hok : checkLeafH s nw m3 adj bs = (true, bs')) :
    ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
      ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  have hsimp := hcrit.1; have hsnw := hm0.1; have hlen := hm0.2.1; have hvert := hm0.2.2.1
  unfold checkLeafH at hok; dsimp only at hok
  split_ifs at hok with ht0 ht1 ht2
  · -- tag = 0: magic3 + checkBipW -> FiveEdgeColorable H!
    have hboth := (Prod.mk.inj hok).1
    simp only [Bool.and_eq_true] at hboth
    obtain ⟨col0, hcol0, h01⟩ := hm3 hboth.1
    obtain ⟨side, hside⟩ := checkBipW_sound hsimp hsnw hadj hboth.2
    let HW := edgesInW H s
    have hdegHW : ∀ v : V, PairDegree HW v ≤ 2 := by
      intro v
      by_cases hvW : s ≤ v.val ∧ v.val < s + nw
      · let i := v.val - s; have hi : i < nw := by omega
        have hveq : v = ⟨s + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have h4 := hdegW i hi; have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
        have hd0 := deg_H0_at_W hsimp hm0 hi; have hi' : i < wMasks.length := by omega
        have h2 : 2 ≤ popc12 (wMasks.getD i 0) := hw2 _ (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
        rw [hveq]; dsimp only [HW]; omega
      · have h0 : PairDegree HW v = 0 := by
          unfold PairDegree HW edgesInW; rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he; have he1 := mem_filter.mp he; have he2 := mem_filter.mp he1.1
          have := hvert e he2.1 v he1.2; have := he2.2 v he1.2; omega
        omega
    obtain ⟨colW, hcolW, hcolW01⟩ := bipartite_deg_le_two_twoEdgeColorable (fun e he => hsimp e (mem_filter.mp he).1) hdegHW (fun u v huv => by
      have hm := mem_filter.mp huv
      exact hside u v (hm.2 u (mem_insert_self _ _)) (hvert _ hm.1 u (mem_insert_self _ _))
        (hm.2 v (by simp)) (hvert _ hm.1 v (by simp)) hm.1)
    have h5col : FiveEdgeColorable H := by
      refine ⟨fun e => if e ∈ edgesNotInW H s then col0 e else colW e, ?_⟩
      intro e1 he1 e2 he2 hne hmeet
      by_cases h1 : e1 ∈ edgesNotInW H s
      · by_cases h2 : e2 ∈ edgesNotInW H s
        · simp only [h1, h2, ↓reduceIte]; exact hcol0 e1 h1 e2 h2 hne hmeet
        · have h2W : e2 ∈ HW := mem_filter.mpr ⟨he2, fun y hy => by by_contra hlt; exact h2 (mem_filter.mpr ⟨he2, y, hy, by omega⟩)⟩
          simp only [h1, h2, ↓reduceIte]
          obtain ⟨v, hv⟩ := hmeet
          have hv1 := (mem_inter.mp hv).1; have hv2 := (mem_inter.mp hv).2
          have hvs : s ≤ v.val := (mem_filter.mp h2W).2 v hv2
          have hvnw : v.val < s + nw := hvert e2 he2 v hv2
          have hdHW : 1 ≤ PairDegree HW v := card_pos.mpr ⟨e2, mem_filter.mpr ⟨h2W, hv2⟩⟩
          let i := v.val - s; have hi : i < nw := by omega
          have hveq : v = ⟨s + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          have h4 := hdegW i hi; have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
          have hd0 := deg_H0_at_W hsimp hm0 hi; have hi' : i < wMasks.length := by omega
          have h2ge : 2 ≤ popc12 (wMasks.getD i 0) := hw2 _ (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
          have hpc23 : popc12 (wMasks.getD (v.val - s) 0) = 2 ∨ popc12 (wMasks.getD (v.val - s) 0) = 3 := by
            dsimp [HW] at hdHW; rw [hveq] at hdHW; change popc12 (wMasks.getD i 0) = 2 ∨ popc12 (wMasks.getD i 0) = 3; omega
          have hne01 := h01 v hvs hvnw hpc23 e1 h1 hv1
          rcases hcolW01 e2 h2W with h0 | h1c
          · rw [h0]; exact hne01.1
          · rw [h1c]; exact hne01.2
      · have h1W : e1 ∈ HW := mem_filter.mpr ⟨he1, fun y hy => by by_contra hlt; exact h1 (mem_filter.mpr ⟨he1, y, hy, by omega⟩)⟩
        by_cases h2 : e2 ∈ edgesNotInW H s
        · simp only [h1, h2, ↓reduceIte]
          obtain ⟨v, hv⟩ := hmeet
          have hv1 := (mem_inter.mp hv).1; have hv2 := (mem_inter.mp hv).2
          have hvs : s ≤ v.val := (mem_filter.mp h1W).2 v hv1
          have hvnw : v.val < s + nw := hvert e1 he1 v hv1
          have hdHW : 1 ≤ PairDegree HW v := card_pos.mpr ⟨e1, mem_filter.mpr ⟨h1W, hv1⟩⟩
          let i := v.val - s; have hi : i < nw := by omega
          have hveq : v = ⟨s + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          have h4 := hdegW i hi; have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
          have hd0 := deg_H0_at_W hsimp hm0 hi; have hi' : i < wMasks.length := by omega
          have h2ge : 2 ≤ popc12 (wMasks.getD i 0) := hw2 _ (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
          have hpc23 : popc12 (wMasks.getD (v.val - s) 0) = 2 ∨ popc12 (wMasks.getD (v.val - s) 0) = 3 := by
            dsimp [HW] at hdHW; rw [hveq] at hdHW; change popc12 (wMasks.getD i 0) = 2 ∨ popc12 (wMasks.getD i 0) = 3; omega
          have hne01 := h01 v hvs hvnw hpc23 e2 h2 hv2
          rcases hcolW01 e1 h1W with h0 | h1c
          · rw [h0]; exact hne01.1.symm
          · rw [h1c]; exact hne01.2.symm
        · have h2W : e2 ∈ HW := mem_filter.mpr ⟨he2, fun y hy => by by_contra hlt; exact h2 (mem_filter.mpr ⟨he2, y, hy, by omega⟩)⟩
          simp only [h1, h2, ↓reduceIte]; exact hcolW e1 h1W e2 h2W hne hmeet
    exact False.elim (hcrit.2.2.1 h5col)
  · -- tag = 1: direct 5-edge-coloring -> FiveEdgeColorable H!
    exact False.elim (hcrit.2.2.1 (checkDirectCol_mode2_sound hsimp hsnw hadj hvert hok))
  · -- tag = 2: overfull-11 criticality contradiction!
    have hcond := (Prod.mk.inj hok).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hdrop, ⟨hcnt25, hdegD⟩ | hcnt26⟩
    · let dV : V := ⟨(readBits (readBits bs 2).2 4).1, hdrop⟩
      have hcnt : cntEdgesAvoiding adj (readBits (readBits bs 2).2 4).1 = (H.filter fun e => dV ∉ e).card :=
        cntEdgesAvoiding_eq hsimp hadj hdrop
      have hdeg_eq : popc12 (get12 adj (readBits (readBits bs 2).2 4).1) = PairDegree H dV := by
        rw [popc12_eq_card (get12_lt adj _), deg_eq_card_nb hsimp dV]
        congr 1; ext u; simp only [nb, mem_filter, mem_univ, true_and]
        exact ⟨fun hbit => (hadj dV u).mpr hbit, fun heH => (hadj dV u).mp heH⟩
      have hposD : 0 < (H.filter fun e => dV ∈ e).card := by change 0 < PairDegree H dV; omega
      obtain ⟨e0, he0⟩ := card_pos.mp hposD
      have he0H := (mem_filter.mp he0).1; have hdV0 := (mem_filter.mp he0).2
      have hcol_er := hcrit.2.2.2 e0 he0H
      have hsub_av : H.filter (fun e => dV ∉ e) ⊆ H.erase e0 := fun e he =>
        mem_erase.mpr ⟨fun hEq => (mem_filter.mp he).2 (hEq ▸ hdV0), (mem_filter.mp he).1⟩
      have hcol_av : FiveEdgeColorable (H.filter fun e => dV ∉ e) := by
        obtain ⟨col, hcol⟩ := hcol_er
        exact ⟨col, fun e1 h1 e2 h2 => hcol e1 (hsub_av h1) e2 (hsub_av h2)⟩
      exact False.elim (not_fiveEdgeColorable_of_overfull11 (fun e he => hsimp e (mem_filter.mp he).1)
        (fun e he => (mem_filter.mp he).2) (by omega) hcol_av)
    · let dV : V := ⟨(readBits (readBits bs 2).2 4).1, hdrop⟩
      have hcnt : cntEdgesAvoiding adj (readBits (readBits bs 2).2 4).1 = (H.filter fun e => dV ∉ e).card :=
        cntEdgesAvoiding_eq hsimp hadj hdrop
      have hposAv : 0 < (H.filter fun e => dV ∉ e).card := by omega
      obtain ⟨e0, he0⟩ := card_pos.mp hposAv
      have he0H := (mem_filter.mp he0).1
      have hcol_er := hcrit.2.2.2 e0 he0H
      let Gav := (H.erase e0).filter fun e => dV ∉ e
      have hcard_av : 25 < Gav.card := by
        have hsub1 : (H.filter fun e => dV ∉ e).erase e0 ⊆ Gav := fun e he => by
          rcases mem_erase.mp he with ⟨hne, hm⟩
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, (mem_filter.mp hm).1⟩, (mem_filter.mp hm).2⟩
        have hle := card_le_card hsub1
        rw [card_erase_of_mem he0] at hle; omega
      have hcol_av : FiveEdgeColorable Gav := by
        obtain ⟨col, hcol⟩ := hcol_er
        exact ⟨col, fun e1 h1 e2 h2 => hcol e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1⟩
      exact False.elim (not_fiveEdgeColorable_of_overfull11 (fun e he => hsimp e (mem_erase.mp (mem_filter.mp he).1).2)
        (fun e he => (mem_filter.mp he).2) hcard_av hcol_av)
  · -- tag = 3: checkIso -> isomorphic to overfull54[gi]!
    exact checkIso_sound hsimp hadj (Prod.mk.inj hok).1

-- Soundness of wcf_buildW, wcf_mkPairs, wcf_dfsWW, and checkWConfigFast!
private lemma wcf_buildW_goU_spec (s deg54 i m : Nat) (hsi : s + i < 12) :
    ∀ (k a md : Nat), k ≤ s →
      let (a', md') := wcf_buildW_goU s deg54 i m k a md
      (∀ u v : V, hasEdge a' u.val v.val =
        (hasEdge a u.val v.val || (u.val < k && v.val == s + i && ((m &&& (1 <<< u.val)) != 0)) ||
          (v.val < k && u.val == s + i && ((m &&& (1 <<< v.val)) != 0)))) ∧
      (md' = md ∨ ∃ u < k, ((m &&& (1 <<< u)) != 0) = true ∧ md' = 6 - get4 deg54 u) ∧
      (md ≤ md' ∧ ∀ u < k, ((m &&& (1 <<< u)) != 0) = true → 6 - get4 deg54 u ≤ md') := by
  intro k
  induction k with
  | zero =>
    intro a md _
    refine ⟨fun u v => by simp [wcf_buildW_goU], Or.inl rfl, le_rfl, fun _ h => by omega⟩
  | succ j ih =>
    intro a md hj
    simp only [wcf_buildW_goU]
    by_cases hbit : (m &&& (1 <<< j)) != 0
    · rw [if_pos hbit]
      have ⟨hE, hM1, hM2, hM3⟩ := ih (or12 a j (s + i)) (max md (6 - get4 deg54 j)) (by omega)
      refine ⟨fun u v => ?_, ?_, ?_, ?_⟩
      · rw [hE u v, hasEdge_or12 (by omega) hsi u.isLt v.isLt]
        by_cases hu : u.val = j ∧ v.val = s + i
        · rcases hu with ⟨hu1, hv1⟩; simp [hu1, hv1, hbit]
        · by_cases hv : v.val = j ∧ u.val = s + i
          · rcases hv with ⟨hv1, hu1⟩; simp [hu1, hv1, hbit]
          · have h1 : (u.val == j && v.val == s + i) = false := by
              apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hu h
            have h2 : (u.val == s + i && v.val == j) = false := by
              apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hv ⟨h.2, h.1⟩
            have h3 : (decide (u.val < j + 1) && (v.val == s + i) && ((m &&& (1 <<< u.val)) != 0)) =
                (decide (u.val < j) && (v.val == s + i) && ((m &&& (1 <<< u.val)) != 0)) := by
              by_cases huj : u.val = j
              · have hvn : (v.val == s + i) = false := by
                  apply Bool.eq_false_iff.mpr; intro h; simp only [beq_iff_eq] at h; exact hu ⟨huj, h⟩
                simp [hvn]
              · have : (decide (u.val < j + 1)) = decide (u.val < j) := by
                  by_cases hlt : u.val < j <;> simp [hlt, show u.val < j + 1 ↔ u.val < j by omega]
                rw [this]
            have h4 : (decide (v.val < j + 1) && (u.val == s + i) && ((m &&& (1 <<< v.val)) != 0)) =
                (decide (v.val < j) && (u.val == s + i) && ((m &&& (1 <<< v.val)) != 0)) := by
              by_cases hvj : v.val = j
              · have hun : (u.val == s + i) = false := by
                  apply Bool.eq_false_iff.mpr; intro h; simp only [beq_iff_eq] at h; exact hv ⟨hvj, h⟩
                simp [hun]
              · have : (decide (v.val < j + 1)) = decide (v.val < j) := by
                  by_cases hlt : v.val < j <;> simp [hlt, show v.val < j + 1 ↔ v.val < j by omega]
                rw [this]
            rw [h1, h2, h3, h4]; simp [Bool.or_assoc]
      · rcases hM1 with hmax | ⟨u, hu, hb, heq⟩
        · by_cases hle : md ≤ 6 - get4 deg54 j
          · exact Or.inr ⟨j, Nat.lt_succ_self j, hbit, by rw [hmax, Nat.max_eq_right hle]⟩
          · exact Or.inl (by rw [hmax, Nat.max_eq_left (by omega)])
        · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hb, heq⟩
      · exact (le_max_left _ _).trans hM2
      · intro u hu hb
        by_cases huj : u = j
        · subst huj; exact (le_max_right _ _).trans hM2
        · exact hM3 u (by omega) hb
    · rw [if_neg hbit]
      have ⟨hE, hM1, hM2, hM3⟩ := ih a md (by omega)
      refine ⟨fun u v => ?_, ?_, hM2, ?_⟩
      · rw [hE u v]
        have h3 : (decide (u.val < j + 1) && (v.val == s + i) && ((m &&& (1 <<< u.val)) != 0)) =
            (decide (u.val < j) && (v.val == s + i) && ((m &&& (1 <<< u.val)) != 0)) := by
          by_cases huj : u.val = j
          · have hbf : ((m &&& (1 <<< u.val)) != 0) = false := Bool.eq_false_iff.mpr (huj ▸ hbit)
            simp [hbf]
          · have : decide (u.val < j + 1) = decide (u.val < j) := by
              by_cases hlt : u.val < j <;> simp [hlt, show u.val < j + 1 ↔ u.val < j by omega]
            rw [this]
        have h4 : (decide (v.val < j + 1) && (u.val == s + i) && ((m &&& (1 <<< v.val)) != 0)) =
            (decide (v.val < j) && (u.val == s + i) && ((m &&& (1 <<< v.val)) != 0)) := by
          by_cases hvj : v.val = j
          · have hbf : ((m &&& (1 <<< v.val)) != 0) = false := Bool.eq_false_iff.mpr (hvj ▸ hbit)
            simp [hbf]
          · have : decide (v.val < j + 1) = decide (v.val < j) := by
              by_cases hlt : v.val < j <;> simp [hlt, show v.val < j + 1 ↔ v.val < j by omega]
            rw [this]
        rw [h3, h4]
      · rcases hM1 with h1 | ⟨u, hu, hb, heq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hb, heq⟩
      · intro u hu hb
        by_cases huj : u = j
        · exact absurd (huj ▸ hb) hbit
        · exact hM3 u (by omega) hb

private lemma wcf_buildW_goU_md_lt16 (s deg54 i m : Nat) :
    ∀ (k a md : Nat), md < 16 → (wcf_buildW_goU s deg54 i m k a md).2 < 16 := by
  intro k; induction k with
  | zero => intro _ _ h; exact h
  | succ j ih =>
    intro a md h; simp only [wcf_buildW_goU]
    split_ifs
    · exact ih _ _ (Nat.max_lt.mpr ⟨h, by omega⟩)
    · exact ih _ _ h

private lemma wcf_buildW_spec (s deg54 : Nat) :
    ∀ (ms : List Nat) (i0 adj0 wMinD0 : Nat), s + i0 + ms.length ≤ 12 →
      let (adj1, wMinD1) := wcf_buildW s deg54 i0 ms adj0 wMinD0
      (∀ u v : V, hasEdge adj1 u.val v.val =
        (hasEdge adj0 u.val v.val ||
          (u.val < s && s + i0 ≤ v.val && v.val < s + i0 + ms.length &&
            (((ms.getD (v.val - (s + i0)) 0) &&& (1 <<< u.val)) != 0)) ||
          (v.val < s && s + i0 ≤ u.val && u.val < s + i0 + ms.length &&
            (((ms.getD (u.val - (s + i0)) 0) &&& (1 <<< v.val)) != 0)))) ∧
      (∀ j, (i0 ≤ j ∧ j < i0 + ms.length) →
        get4 wMinD1 j = 2 ∨ ∃ u < s, (((ms.getD (j - i0) 0) &&& (1 <<< u)) != 0) = true ∧ get4 wMinD1 j = 6 - get4 deg54 u) := by
  intro ms
  induction ms with
  | nil =>
    intro i0 adj0 wMinD0 _
    refine ⟨fun u v => ?_, fun _ h => by simp at h; omega⟩
    simp only [wcf_buildW, List.length_nil, Nat.add_zero]
    have h1 : ∀ x : Nat, (decide (s + i0 ≤ x) && decide (x < s + i0)) = false := fun x => by
      by_cases h : s + i0 ≤ x <;> simp [h, show ¬ (x < s + i0) ↔ s + i0 ≤ x by omega]
    have h1v := h1 v.val; have h1u := h1 u.val
    simp [Bool.and_assoc, h1v, h1u]
  | cons m rest ih =>
    intro i0 adj0 wMinD0 hle
    simp only [wcf_buildW, List.length_cons] at hle ⊢
    have hsi : s + i0 < 12 := by omega
    have ⟨hU1, hU2, _, _⟩ := wcf_buildW_goU_spec s deg54 i0 m hsi s adj0 2 le_rfl
    set resU := wcf_buildW_goU s deg54 i0 m s adj0 2
    have hmd_lt16 : resU.2 < 16 := by rcases hU2 with h2 | ⟨_, _, _, h6⟩ <;> omega
    have ⟨hR1, hR2⟩ := ih (i0 + 1) resU.1 (set4 wMinD0 i0 resU.2) (by omega)
    refine ⟨fun u v => ?_, fun j hj => ?_⟩
    · rw [hR1 u v, hU1 u v]
      have hcond : ∀ x y : Nat,
          ((decide (x < s) && (y == s + i0) && ((m &&& (1 <<< x)) != 0)) ||
           (decide (x < s) && decide (s + (i0 + 1) ≤ y) && decide (y < s + (i0 + 1) + rest.length) &&
            (((rest.getD (y - (s + (i0 + 1))) 0) &&& (1 <<< x)) != 0))) =
          (decide (x < s) && decide (s + i0 ≤ y) && decide (y < s + i0 + (rest.length + 1)) &&
            ((((m :: rest).getD (y - (s + i0)) 0) &&& (1 <<< x)) != 0)) := by
        intro x y
        by_cases hy : y = s + i0
        · subst hy; simp [Nat.sub_self]
        · by_cases hy2 : s + (i0 + 1) ≤ y ∧ y < s + (i0 + 1) + rest.length
          · have hsub : y - (s + i0) = (y - (s + (i0 + 1))) + 1 := by omega
            have hlt1 : s + i0 ≤ y := by omega
            have hlt2 : y < s + i0 + (rest.length + 1) := by omega
            simp [hy, hy2.1, hy2.2, hlt1, hlt2, hsub]
          · have hno : ¬ (s + i0 ≤ y ∧ y < s + i0 + (rest.length + 1)) := by omega
            have hf1 : (decide (s + (i0 + 1) ≤ y) && decide (y < s + (i0 + 1) + rest.length)) = false := by
              apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hy2 h
            have hf2 : (decide (s + i0 ≤ y) && decide (y < s + i0 + (rest.length + 1))) = false := by
              apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hno h
            have hbne : (y == s + i0) = false := beq_false_of_ne hy
            simp only [hbne, Bool.and_false, Bool.false_and, Bool.false_or]
            cases hx : decide (x < s) <;> simp [hf1, hf2]
      have hbool5 : ∀ a b c d e : Bool, ((a || b || c) || d || e) = (a || (b || d) || (c || e)) := by decide
      rw [hbool5, hcond u.val v.val, hcond v.val u.val]
    · by_cases hji : j = i0
      · subst hji
        -- Show wcf_buildW does not overwrite index j < i0 + 1!
        have hkeep : ∀ (ls : List Nat) (k a wm : Nat), j < k → get4 (wcf_buildW s deg54 k ls a wm).2 j = get4 wm j := by
          intro ls; induction ls with
          | nil => intro _ _ _ _; rfl
          | cons x xs ihk =>
            intro k a wm hjk
            simp only [wcf_buildW]
            rw [ihk (k + 1) _ _ (by omega)]
            have hlt16 : (wcf_buildW_goU s deg54 k x s a 2).2 < 16 := wcf_buildW_goU_md_lt16 s deg54 k x s a 2 (by omega)
            rw [get4_set4 _ _ _ _ hlt16, if_neg (by omega)]
        rw [hkeep rest (j + 1) resU.1 (set4 wMinD0 j resU.2) (by omega), get4_set4 _ _ _ _ hmd_lt16, if_pos rfl]
        simpa [Nat.sub_self] using hU2
      · have hgt : i0 + 1 ≤ j ∧ j < i0 + 1 + rest.length := by omega
        have hres := hR2 j hgt
        have hsub : j - i0 = (j - (i0 + 1)) + 1 := by omega
        rw [hsub]; simpa using hres

private lemma wcf_mkPairs_spec (nw wS5 : Nat) :
    (∀ p ∈ wcf_mkPairs nw wS5 nw [], p.1 < p.2 ∧ p.2 < nw ∧ get4 wS5 p.1 < 4 ∧ get4 wS5 p.2 < 4) ∧
    (wcf_mkPairs nw wS5 nw []).Nodup ∧
    (∀ i j, i < j → j < nw → get4 wS5 i < 4 → get4 wS5 j < 4 → (i, j) ∈ wcf_mkPairs nw wS5 nw []) := by
  have hgoJ : ∀ (i k : Nat) (acc : List (Nat × Nat)),
      acc.Nodup → (∀ p ∈ acc, p.1 = i → k ≤ p.2) →
      (∀ p ∈ wcf_mkPairs_goJ wS5 i k acc, p ∈ acc ∨ (p.1 = i ∧ i < p.2 ∧ p.2 < k ∧ get4 wS5 i < 4 ∧ get4 wS5 p.2 < 4)) ∧
      (wcf_mkPairs_goJ wS5 i k acc).Nodup ∧
      (∀ p ∈ acc, p ∈ wcf_mkPairs_goJ wS5 i k acc) ∧
      (∀ j, i < j → j < k → get4 wS5 i < 4 → get4 wS5 j < 4 → (i, j) ∈ wcf_mkPairs_goJ wS5 i k acc) := by
    intro i k; induction k with
    | zero => intro acc hnd _; exact ⟨fun _ hp => Or.inl hp, hnd, fun _ hp => hp, fun _ _ hj _ _ => by omega⟩
    | succ j ih =>
      intro acc hnd hgt
      simp only [wcf_mkPairs_goJ]
      by_cases hc : j > i ∧ get4 wS5 i < 4 ∧ get4 wS5 j < 4
      · have hcond : (decide (j > i) && decide (get4 wS5 i < 4) && decide (get4 wS5 j < 4)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
        rw [if_pos hcond]
        have hnot : (i, j) ∉ acc := fun hm => by have := hgt (i, j) hm rfl; omega
        have ⟨h1, h2, h3, h4⟩ := ih ((i, j) :: acc) (List.nodup_cons.mpr ⟨hnot, hnd⟩) (fun p hp hp1 => by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact le_rfl
          · have := hgt p hr hp1; omega)
        refine ⟨fun p hp => ?_, h2, fun p hp => h3 p (List.mem_cons_of_mem _ hp), fun j' hj1 hj2 hi4 hj4 => ?_⟩
        · rcases h1 p hp with hacc | hnew
          · rcases List.mem_cons.mp hacc with rfl | hr
            · exact Or.inr ⟨rfl, hc.1, Nat.lt_succ_self j, hc.2.1, hc.2.2⟩
            · exact Or.inl hr
          · exact Or.inr ⟨hnew.1, hnew.2.1, Nat.lt_succ_of_lt hnew.2.2.1, hnew.2.2.2⟩
        · by_cases heq : j' = j
          · subst heq; exact h3 (i, j') (List.mem_cons_self ..)
          · exact h4 j' hj1 (by omega) hi4 hj4
      · have hcond : (decide (j > i) && decide (get4 wS5 i < 4) && decide (get4 wS5 j < 4)) = false := by
          apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hc ⟨h.1.1, h.1.2, h.2⟩
        rw [if_neg (by simp [hcond])]
        have ⟨h1, h2, h3, h4⟩ := ih acc hnd (fun p hp hp1 => by have := hgt p hp hp1; omega)
        refine ⟨fun p hp => (h1 p hp).imp_right fun h => ⟨h.1, h.2.1, Nat.lt_succ_of_lt h.2.2.1, h.2.2.2⟩, h2, h3, fun j' hj1 hj2 hi4 hj4 => ?_⟩
        by_cases heq : j' = j
        · subst heq; exact False.elim (hc ⟨hj1, hi4, hj4⟩)
        · exact h4 j' hj1 (by omega) hi4 hj4
  have hgoI : ∀ (k : Nat) (acc : List (Nat × Nat)),
      acc.Nodup → (∀ p ∈ acc, k ≤ p.1) →
      (∀ p ∈ wcf_mkPairs nw wS5 k acc, p ∈ acc ∨ (p.1 < k ∧ p.1 < p.2 ∧ p.2 < nw ∧ get4 wS5 p.1 < 4 ∧ get4 wS5 p.2 < 4)) ∧
      (wcf_mkPairs nw wS5 k acc).Nodup ∧
      (∀ p ∈ acc, p ∈ wcf_mkPairs nw wS5 k acc) ∧
      (∀ i j, i < k → i < j → j < nw → get4 wS5 i < 4 → get4 wS5 j < 4 → (i, j) ∈ wcf_mkPairs nw wS5 k acc) := by
    intro k; induction k with
    | zero => intro acc hnd _; exact ⟨fun _ hp => Or.inl hp, hnd, fun _ hp => hp, fun _ _ hi _ _ _ _ => by omega⟩
    | succ m ih =>
      intro acc hnd hgt
      simp only [wcf_mkPairs]
      have ⟨hj1, hj2, hj3, hj4⟩ := hgoJ m nw acc hnd (fun p hp hp1 => by have := hgt p hp; omega)
      have ⟨hi1, hi2, hi3, hi4⟩ := ih _ hj2 (fun p hp => by
        rcases hj1 p hp with hr | hnew
        · have := hgt p hr; omega
        · omega)
      refine ⟨fun p hp => ?_, hi2, fun p hp => hi3 p (hj3 p hp), fun i j hik hij hjnw hi4' hj4' => ?_⟩
      · rcases hi1 p hp with hr | hnew
        · rcases hj1 p hr with h0 | h1
          · exact Or.inl h0
          · exact Or.inr ⟨h1.1 ▸ Nat.lt_succ_self m, h1.1 ▸ h1.2.1, h1.2.2.1, h1.1 ▸ h1.2.2.2.1, h1.2.2.2.2⟩
        · exact Or.inr ⟨Nat.lt_succ_of_lt hnew.1, hnew.2⟩
      · by_cases him : i = m
        · subst him; exact hi3 (i, j) (hj4 j hij hjnw hi4' hj4')
        · exact hi4 i j (by omega) hij hjnw hi4' hj4'
  have ⟨h1, h2, _, h4⟩ := hgoI nw [] List.nodup_nil (by simp)
  exact ⟨fun p hp => by have := (h1 p hp).resolve_left (by simp); exact this.2, h2, fun i j hij hjnw hi4 hj4 => h4 i j (by omega) hij hjnw hi4 hj4⟩

private lemma wcf_dfsWW_sound {H : S} {s nw adj5 wS5 wMinD : Nat} {m3 : Bool} {wpairs : List (Nat × Nat)} {wMasks : List Nat}
    (hcrit : FiveCritical H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hdegW : ∀ i : Nat, (hi : i < nw) → PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ 4)
    (hw2 : ∀ m ∈ wMasks, 2 ≤ popc12 m)
    (hm3 : m3 = true → HasM3Col H s nw wMasks)
    (hws5_eq : ∀ i < nw, get4 wS5 i = popc12 (wMasks.getD i 0))
    (hminD : ∀ i : Nat, (hi : i < nw) → get4 wMinD i ≤ PairDegree H ⟨s + i, by have := hm0.1; omega⟩)
    (hval_W : ∀ i j : Nat, (hi : i < nw) → (hj : j < nw) → ({⟨s + i, by have := hm0.1; omega⟩, ⟨s + j, by have := hm0.1; omega⟩} : B) ∈ H →
      6 - PairDegree H ⟨s + j, by have := hm0.1; omega⟩ ≤ get4 wS5 i ∧
      6 - PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ get4 wS5 j)
    (hwp_sub : ∀ p ∈ wpairs, p.1 < p.2 ∧ p.2 < nw) :
    ∀ (rem : List (Nat × Nat)) (adj curDeg : Nat) (bs bs' : BS),
      rem.Nodup →
      (∀ p ∈ rem, p.1 < p.2 ∧ p.2 < nw) →
      -- adj matches H on all edges outside rem, and has NO edges in rem!
      (∀ u v : V, (hasEdge adj u.val v.val = true) ↔
        (({u, v} : B) ∈ H ∧ ∀ p ∈ rem, ¬ ((u.val = s + p.1 ∧ v.val = s + p.2) ∨ (u.val = s + p.2 ∧ v.val = s + p.1)))) →
      -- curDeg tracks degree in adj for all W-vertices!
      (∀ (i : Nat) (hi : i < nw), get4 curDeg i = PairDegree (H.filter fun e => ∀ p ∈ rem, ∀ h1 : s + p.1 < 12, ∀ h2 : s + p.2 < 12, e ≠ {⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩}) ⟨s + i, by have := hm0.1; omega⟩) →
      wcf_dfsWW s nw wS5 wMinD m3 wpairs rem adj curDeg bs = (true, bs') →
      ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
        ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  have hsnw := hm0.1
  intro rem
  induction rem with
  | nil =>
    intro adj curDeg bs bs' _ _ hadj_rem hdeg_rem hok
    have hadj : AdjOfGraph H adj := fun u v => by
      have := hadj_rem u v; simpa using this.symm
    have hcur_eq : ∀ i : Nat, (hi : i < nw) → get4 curDeg i = PairDegree H ⟨s + i, by omega⟩ := fun i hi => by
      have := hdeg_rem i hi; simpa using this
    simp only [wcf_dfsWW] at hok
    have hchkD : wcf_chkD curDeg wMinD nw = true := by
      have hgo : ∀ k ≤ nw, wcf_chkD curDeg wMinD k = true := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi; simp only [wcf_chkD, Bool.and_eq_true, decide_eq_true_eq]
          have hdi := hcur_eq i (by omega)
          have hlo := hminD i (by omega)
          have hhi := hdegW i (by omega)
          exact ⟨⟨by omega, by omega⟩, ih (by omega)⟩
      exact hgo nw le_rfl
    rw [hchkD] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hokVAL : (wpairs.all fun (i, j) =>
        if (get12 adj (s + i) &&& (1 <<< (s + j))) != 0 then
          get4 wS5 i >= 6 - get4 curDeg j && get4 wS5 j >= 6 - get4 curDeg i
        else true) = true := by
      rw [List.all_eq_true]; rintro ⟨i, j⟩ hp
      dsimp only
      have hlt := hwp_sub (i, j) hp
      by_cases he : (get12 adj (s + i) &&& (1 <<< (s + j))) != 0
      · rw [if_pos he]
        have heH : ({⟨s + i, by omega⟩, ⟨s + j, by omega⟩} : B) ∈ H := (hadj ⟨s + i, by omega⟩ ⟨s + j, by omega⟩).mpr he
        have hv := hval_W i j (by omega) (by omega) heH
        rw [hcur_eq i (by omega), hcur_eq j (by omega)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hv
      · rw [if_neg he]
    rw [hokVAL] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    exact checkLeafH_sound hcrit hm0 hadj hdegW hw2 hm3 hok
  | cons pq rest ih =>
    rcases pq with ⟨i, j⟩
    intro adj curDeg bs bs' hnd hsub_r hadj_rem hdeg_rem hok
    have hnd_r := (List.nodup_cons.mp hnd).2
    have hnot_in := (List.nodup_cons.mp hnd).1
    have hpq := hsub_r (i, j) (List.mem_cons_self ..)
    have hsub_rest : ∀ p ∈ rest, p.1 < p.2 ∧ p.2 < nw := fun p hp => hsub_r p (List.mem_cons_of_mem _ hp)
    simp only [wcf_dfsWW] at hok
    cases h1 : wcf_dfsWW s nw wS5 wMinD m3 wpairs rest adj curDeg bs with
    | mk ok1 b1 =>
      rw [h1] at hok
      cases ok1 with
      | false => simp at hok
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        let vi : V := ⟨s + i, by omega⟩
        let vj : V := ⟨s + j, by omega⟩
        let eij : B := {vi, vj}
        have hne_ij : vi ≠ vj := fun h => by have := congrArg Fin.val h; dsimp [vi, vj] at this; omega
        by_cases heij : eij ∈ H
        · -- Edge {vi, vj} IS in H! Take the second branch (or12 adj vi vj)!
          have hdi_lt : get4 curDeg i < 4 := by
            rw [hdeg_rem i (by omega)]
            have h4 := hdegW i (by omega)
            have hlt : (H.filter (fun e => ∀ p ∈ (i, j) :: rest, ∀ h1 : s + p.1 < 12, ∀ h2 : s + p.2 < 12, e ≠ {⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩})).filter (fun e => vi ∈ e) ⊂
                H.filter (fun e => vi ∈ e) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩, fun hEq => ?_⟩
              have hm : eij ∈ H.filter (fun e => vi ∈ e) := mem_filter.mpr ⟨heij, mem_insert_self _ _⟩
              rw [← hEq] at hm
              exact (mem_filter.mp (mem_filter.mp hm).1).2 (i, j) (List.mem_cons_self ..) (by omega) (by omega) rfl
            have hltc := card_lt_card hlt
            change PairDegree _ ⟨s + i, by omega⟩ < PairDegree H ⟨s + i, by omega⟩ at hltc
            omega
          have hdj_lt : get4 curDeg j < 4 := by
            rw [hdeg_rem j (by omega)]
            have h4 := hdegW j (by omega)
            have hlt : (H.filter (fun e => ∀ p ∈ (i, j) :: rest, ∀ h1 : s + p.1 < 12, ∀ h2 : s + p.2 < 12, e ≠ {⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩})).filter (fun e => vj ∈ e) ⊂
                H.filter (fun e => vj ∈ e) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩, fun hEq => ?_⟩
              have hm : eij ∈ H.filter (fun e => vj ∈ e) := mem_filter.mpr ⟨heij, by simp [eij]⟩
              rw [← hEq] at hm
              exact (mem_filter.mp (mem_filter.mp hm).1).2 (i, j) (List.mem_cons_self ..) (by omega) (by omega) rfl
            have hltc := card_lt_card hlt
            change PairDegree _ ⟨s + j, by omega⟩ < PairDegree H ⟨s + j, by omega⟩ at hltc
            omega
          have hcond : (decide (get4 curDeg i < 4) && decide (get4 curDeg j < 4)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hdi_lt, hdj_lt⟩
          rw [if_pos hcond] at hok
          refine ih (or12 adj (s + i) (s + j)) (set4 (set4 curDeg i (get4 curDeg i + 1)) j (get4 curDeg j + 1)) b1 bs' hnd_r hsub_rest ?_ ?_ hok
          · intro u v
            rw [hasEdge_or12 (by omega) (by omega) u.isLt v.isLt]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hadj_rem u v]
            constructor
            · rintro ((⟨heH, hall⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩)
              · exact ⟨heH, fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩
              · have hu' : u = vi := Fin.ext hu; have hv' : v = vj := Fin.ext hv; subst hu'; subst hv'
                refine ⟨heij, fun p hp h => ?_⟩
                have hpl := hsub_rest p hp
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · dsimp [vi, vj] at h1 h2
                  have hpeq : (i, j) = p := Prod.ext (by omega) (by omega)
                  exact hnot_in (hpeq ▸ hp)
                · dsimp [vi, vj] at h1 h2; omega
              · have hu' : u = vj := Fin.ext hu; have hv' : v = vi := Fin.ext hv; subst hu'; subst hv'
                refine ⟨E19H4Absorb7Pd9.pair_comm vi vj ▸ heij, fun p hp h => ?_⟩
                have hpl := hsub_rest p hp
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · dsimp [vi, vj] at h1 h2; omega
                · dsimp [vi, vj] at h1 h2
                  have hpeq : (i, j) = p := Prod.ext (by omega) (by omega)
                  exact hnot_in (hpeq ▸ hp)
            · rintro ⟨heH, hall⟩
              by_cases h1 : (u.val = s + i ∧ v.val = s + j)
              · exact Or.inl (Or.inr h1)
              · by_cases h2 : (u.val = s + j ∧ v.val = s + i)
                · exact Or.inr h2
                · refine Or.inl (Or.inl ⟨heH, fun p hp => ?_⟩)
                  rcases List.mem_cons.mp hp with rfl | hr
                  · exact fun h => h.elim h1 h2
                  · exact hall p hr
          · intro k hk
            rw [get4_set4 _ _ _ _ (by omega), get4_set4 _ _ _ _ (by omega)]
            let G1 := H.filter fun e => ∀ p ∈ (i, j) :: rest, ∀ h1 : s + p.1 < 12, ∀ h2 : s + p.2 < 12, e ≠ {⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩}
            let G2 := H.filter fun e => ∀ p ∈ rest, ∀ h1 : s + p.1 < 12, ∀ h2 : s + p.2 < 12, e ≠ {⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩}
            have hG2_eq : G2 = insert eij G1 := by
              ext e; simp only [G1, G2, mem_insert, mem_filter]
              constructor
              · rintro ⟨heH, hall⟩
                by_cases heq : e = eij
                · exact Or.inl heq
                · exact Or.inr ⟨heH, fun p hp h1 h2 => by rcases List.mem_cons.mp hp with rfl | hr; exact heq; exact hall p hr h1 h2⟩
              · rintro (rfl | ⟨heH, hall⟩)
                · refine ⟨heij, fun p hp h1 h2 hEq => ?_⟩
                  have hpl := hsub_rest p hp
                  have hm1 : vi ∈ ({⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩} : B) := hEq ▸ mem_insert_self _ _
                  have hm2 : vj ∈ ({⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩} : B) := hEq ▸ by simp [eij]
                  simp only [mem_insert, mem_singleton, Fin.ext_iff, vi, vj] at hm1 hm2
                  have hpeq : (i, j) = p := by
                    rcases p with ⟨p1, p2⟩; dsimp at *
                    rcases hm1 with ha | ha <;> rcases hm2 with hb | hb <;> first | omega | exact Prod.ext (by omega) (by omega)
                  exact hnot_in (hpeq ▸ hp)
                · exact ⟨heH, fun p hp h1 h2 => hall p (List.mem_cons_of_mem _ hp) h1 h2⟩
            have hnotG1 : eij ∉ G1 := fun hm => (mem_filter.mp hm).2 (i, j) (List.mem_cons_self ..) (by omega) (by omega) rfl
            let vk : V := ⟨s + k, by omega⟩
            have hdeg_k : PairDegree G2 vk = PairDegree G1 vk + if vk ∈ eij then 1 else 0 := by
              unfold PairDegree; rw [hG2_eq, filter_insert]
              split_ifs with hmem
              · rw [card_insert_of_notMem (fun hm => hnotG1 (mem_filter.mp hm).1)]
              · omega
            rw [hdeg_k, ← hdeg_rem k hk]
            by_cases hkj : k = j
            · subst hkj; rw [if_pos rfl]
              have hvk : vk ∈ eij := by simp [vk, eij, vj]
              rw [if_pos hvk]
            · rw [if_neg hkj]
              by_cases hki : k = i
              · subst hki; rw [if_pos rfl]
                have hvk : vk ∈ eij := by simp [vk, eij, vi]
                rw [if_pos hvk]
              · rw [if_neg hki]
                have hvk : vk ∉ eij := by
                  simp only [vk, eij, vi, vj, mem_insert, mem_singleton, Fin.ext_iff]; omega
                rw [if_neg hvk]; omega
        · -- Edge {vi, vj} is NOT in H! The first branch already ran and returned (true, b1)!
          refine ih adj curDeg bs b1 hnd_r hsub_rest ?_ ?_ h1
          · intro u v; rw [hadj_rem u v]
            constructor
            · rintro ⟨heH, hall⟩; exact ⟨heH, fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩
            · rintro ⟨heH, hall⟩; refine ⟨heH, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hr
              · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
                · exact heij (by have : u = vi := Fin.ext hu; have : v = vj := Fin.ext hv; subst_vars; exact heH)
                · exact heij (by have : u = vj := Fin.ext hu; have : v = vi := Fin.ext hv; subst_vars; exact show ({vi, vj} : B) ∈ H from E19H4Absorb7Pd9.pair_comm vj vi ▸ heH)
              · exact hall p hr
          · intro k hk; rw [hdeg_rem k hk]
            congr 1; ext e; simp only [mem_filter]
            constructor
            · rintro ⟨heH, hall⟩; exact ⟨heH, fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩
            · rintro ⟨heH, hall⟩; refine ⟨heH, fun p hp h1 h2 => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hr
              · intro hEq; exact heij (by dsimp only [eij, vi, vj]; rw [← hEq]; exact heH)
              · exact hall p hr h1 h2

-- Soundness of checkWConfigFast!
private lemma checkWConfigFast_sound {H : S} {s nw adj5 deg54 : Nat} {auts wMasks : List Nat} {bs bs' : BS}
    (hcrit : FiveCritical H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hS5 : ∀ u : V, u.val < s → PairDegree H u = 5)
    (hdeg54 : ∀ (u : Nat) (hu : u < s), get4 deg54 u = PairDegree (edgesInS5 H s) ⟨u, by have := hm0.1; omega⟩)
    (hdegW : ∀ i : Nat, (hi : i < nw) → PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ 4)
    (hw2 : ∀ m ∈ wMasks, 2 ≤ popc12 m)
    (hminAut : ∀ p ∈ auts, lexLt (sortDesc (wMasks.map (applyAutMask s p))) wMasks = false)
    (hok : checkWConfigFast s nw adj5 deg54 (edgesOfAdj adj5 s) auts wMasks bs = (true, bs')) :
    ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
      ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  have hsimp := hcrit.1; have hsnw := hm0.1; have hlen := hm0.2.1; have hvert := hm0.2.2.1; have hsub := hm0.2.2.2.1
  unfold checkWConfigFast at hok; dsimp only at hok
  by_cases ht0 : ((readBits bs 2).1 == 0) = true
  · -- tag = 0: SKIP_AUT -> contradicts hminAut!
    rw [if_pos ht0] at hok
    have hget : ∀ (ls : List Nat) (k : Nat) (p : Nat), getListAt ls k = some p → p ∈ ls := by
      intro ls; induction ls with
      | nil => intro _ _ h; simp [getListAt] at h
      | cons x xs ih =>
        intro k p h; cases k with
        | zero => simp [getListAt] at h; exact h ▸ List.mem_cons_self ..
        | succ j => exact List.mem_cons_of_mem _ (ih j p h)
    cases hpi : getListAt auts (readBits (readBits bs 2).2 5).1 with
    | none => rw [hpi] at hok; simp at hok
    | some p =>
      rw [hpi] at hok
      have hlt := (Prod.mk.inj hok).1
      rw [hminAut p (hget auts _ p hpi)] at hlt
      exact absurd hlt (by decide)
  · rw [if_neg ht0] at hok
    by_cases ht1 : ((readBits bs 2).1 == 1) = true
    · -- tag = 1: magic2 -> FiveEdgeColorable H!
      rw [if_pos ht1] at hok
      exact False.elim (hcrit.2.2.1 (checkDirectColH0_mode0_sound hsimp hm0 hdegW hw2 hok))
    · -- tag = 2 or 3: dfsWW!
      rw [if_neg ht1] at hok
      -- Helper: run the dfsWW tail for any (m3, bs2)
      set wS5 := wcf_buildWS5 0 wMasks 0
      have hws5_eq : ∀ i < nw, get4 wS5 i = popc12 (wMasks.getD i 0) := fun i hi => by
        dsimp only [wS5]; rw [wcf_buildWS5_get4 wMasks 0 0 (fun m hm => (hsub m hm).1) i]; simp [hi, hlen]
      have hrun_dfs : ∀ (m3 : Bool) (bs2 : BS), (m3 = true → HasM3Col H s nw wMasks) →
          wcf_dfsWW s nw wS5 (wcf_buildW s deg54 0 wMasks adj5 0).2 m3 (wcf_mkPairs nw wS5 nw [])
            (wcf_mkPairs nw wS5 nw []) (wcf_buildW s deg54 0 wMasks adj5 0).1 wS5 bs2 = (true, bs') →
          ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
            ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
        intro m3 bs2 hm3_sound hok_dfs
        have ⟨hBW1, hBW2⟩ := wcf_buildW_spec s deg54 wMasks 0 adj5 0 (by omega)
        set adj0 := (wcf_buildW s deg54 0 wMasks adj5 0).1
        set wMinD := (wcf_buildW s deg54 0 wMasks adj5 0).2
        have ⟨hwp1, hwp_nd, hwp_mem⟩ := wcf_mkPairs_spec nw wS5
        have hminD_le : ∀ i : Nat, (hi : i < nw) → get4 wMinD i ≤ PairDegree H ⟨s + i, by omega⟩ := by
          intro i hi
          rcases hBW2 i (by omega) with h2 | ⟨u, hus, hbit, heq⟩
          · rw [h2]
            have hd0 := deg_H0_at_W hsimp hm0 hi
            have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + i, by omega⟩
            have hi' : i < wMasks.length := by omega
            have h2ge := hw2 (wMasks.getD i 0) (by rw [List.getD_eq_getElem?_getD]; simp [hi'])
            omega
          · rw [heq, hdeg54 u hus]
            let uV : V := ⟨u, by omega⟩; let wi : V := ⟨s + i, by omega⟩
            have heH : ({uV, wi} : B) ∈ H := (hm0.2.2.2.2.2 uV i (by omega) hi hus).mpr (by simpa using hbit)
            have hval := vizing_adjacency_lemma hcrit heH
            have hsub5 : (nb H uV).filter (fun w => w ≠ wi ∧ PairDegree H w = 5) ⊆ nb (edgesInS5 H s) uV := by
              intro w hw
              rcases mem_filter.mp hw with ⟨hnb, _, hd5⟩
              have hwH : ({uV, w} : B) ∈ H := (mem_filter.mp hnb).2
              have hw_lt_s : w.val < s := by
                by_contra hge
                have hw_lt : w.val < s + nw := hvert _ hwH w (by simp)
                have h4 := hdegW (w.val - s) (by omega)
                have hweq : w = ⟨s + (w.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hweq] at hd5; omega
              exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hwH, fun x hx => by
                simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hus; exact hw_lt_s⟩⟩
            have hcard := card_le_card hsub5
            have hd5_eq : (nb (edgesInS5 H s) uV).card = PairDegree (edgesInS5 H s) uV :=
              (deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) uV).symm
            rw [hd5_eq] at hcard
            have hle1 : 6 - PairDegree H wi ≤ PairDegree (edgesInS5 H s) uV := hval.trans hcard
            dsimp only [uV, wi] at hle1
            omega
        have hval_W : ∀ i j : Nat, (hi : i < nw) → (hj : j < nw) → ({⟨s + i, by omega⟩, ⟨s + j, by omega⟩} : B) ∈ H →
            6 - PairDegree H ⟨s + j, by omega⟩ ≤ get4 wS5 i ∧ 6 - PairDegree H ⟨s + i, by omega⟩ ≤ get4 wS5 j := by
          intro i j hi hj heH
          have hside : ∀ a b : Nat, (ha : a < nw) → (hb : b < nw) → ({⟨s + a, by omega⟩, ⟨s + b, by omega⟩} : B) ∈ H →
              6 - PairDegree H ⟨s + b, by omega⟩ ≤ get4 wS5 a := by
            intro a b ha hb hab
            have hd0_nb : PairDegree (edgesNotInW H s) ⟨s + a, by omega⟩ = (nb (edgesNotInW H s) ⟨s + a, by omega⟩).card := deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) _
            rw [hws5_eq a ha, ← deg_H0_at_W hsimp hm0 ha, hd0_nb]
            have hval := vizing_adjacency_lemma hcrit hab
            refine hval.trans (card_le_card fun w hw => ?_)
            rcases mem_filter.mp hw with ⟨hnb, _, hd5⟩
            have hwH : ({⟨s + a, by omega⟩, w} : B) ∈ H := (mem_filter.mp hnb).2
            have hws : w.val < s := by
              by_contra hge
              have hw_lt : w.val < s + nw := hvert _ hwH w (by simp)
              have h4 := hdegW (w.val - s) (by omega)
              have hweq : w = ⟨s + (w.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hweq] at hd5; omega
            exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hwH, w, by simp, hws⟩⟩
          exact ⟨hside i j hi hj heH, hside j i hj hi (E19H4Absorb7Pd9.pair_comm _ _ ▸ heH)⟩
        refine wcf_dfsWW_sound hcrit hm0 hdegW hw2 hm3_sound hws5_eq hminD_le hval_W (fun p hp => ⟨(hwp1 p hp).1, (hwp1 p hp).2.1⟩)
          (wcf_mkPairs nw wS5 nw []) adj0 wS5 bs2 bs' hwp_nd (fun p hp => ⟨(hwp1 p hp).1, (hwp1 p hp).2.1⟩) ?_ ?_ hok_dfs
        · intro u v
          rw [hBW1 u v]
          simp only [Nat.add_zero, hlen, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ((h5 | ⟨⟨⟨hu, hvs⟩, hvnw⟩, hbit⟩) | ⟨⟨⟨hv, hus⟩, hunw⟩, hbit⟩)
            · have he5 : ({u, v} : B) ∈ edgesInS5 H s := (hm0.2.2.2.2.1 u v).mpr h5
              have hu_lt := (mem_filter.mp he5).2 u (mem_insert_self _ _)
              exact ⟨(mem_filter.mp he5).1, fun p _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩
            · have hveq : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
              have heH : ({u, v} : B) ∈ H := by rw [hveq]; exact (hm0.2.2.2.2.2 u (v.val - s) (by omega) (by omega) hu).mpr hbit
              exact ⟨heH, fun p _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩
            · have hueq : u = ⟨s + (u.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
              have heH : ({u, v} : B) ∈ H := by rw [hueq, E19H4Absorb7Pd9.pair_comm]; exact (hm0.2.2.2.2.2 v (u.val - s) (by omega) (by omega) hv).mpr hbit
              exact ⟨heH, fun p _ h => by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩
          · rintro ⟨heH, hnotwp⟩
            by_cases hu : u.val < s
            · by_cases hv : v.val < s
              · exact Or.inl (Or.inl ((hm0.2.2.2.2.1 u v).mp (mem_filter.mpr ⟨heH, fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩)))
              · have hvnw : v.val < s + nw := hvert _ heH v (by simp)
                have hveq : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
                have hbit := (hm0.2.2.2.2.2 u (v.val - s) (by omega) (by omega) hu).mp (hveq ▸ heH)
                exact Or.inl (Or.inr ⟨⟨⟨hu, by omega⟩, hvnw⟩, hbit⟩)
            · by_cases hv : v.val < s
              · have hunw : u.val < s + nw := hvert _ heH u (mem_insert_self _ _)
                have hueq : u = ⟨s + (u.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
                have hbit := (hm0.2.2.2.2.2 v (u.val - s) (by omega) (by omega) hv).mp (by rw [← hueq, E19H4Absorb7Pd9.pair_comm]; exact heH)
                exact Or.inr ⟨⟨⟨hv, by omega⟩, hunw⟩, hbit⟩
              · exfalso
                have hunw : u.val < s + nw := hvert _ heH u (mem_insert_self _ _)
                have hvnw : v.val < s + nw := hvert _ heH v (by simp)
                have hne : u ≠ v := pair_card_two_ne (hsimp _ heH)
                have hneV : u.val ≠ v.val := fun h => hne (Fin.ext h)
                have hlt4 : ∀ x : V, s ≤ x.val → x.val < s + nw → x ∈ ({u, v} : B) → get4 wS5 (x.val - s) < 4 := by
                  intro x hxs hxnw hxe
                  have hi : x.val - s < nw := by omega
                  rw [hws5_eq (x.val - s) hi, ← deg_H0_at_W hsimp hm0 hi]
                  have hxe' : ({u, v} : B) ∈ edgesInW H s := mem_filter.mpr ⟨heH, fun y hy => by
                    simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> omega⟩
                  have hpos : 1 ≤ PairDegree (edgesInW H s) x := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨hxe', hxe⟩⟩
                  have h4 := hdegW (x.val - s) hi
                  have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + (x.val - s), by omega⟩
                  have hxeq : x = ⟨s + (x.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hxeq] at hpos; omega
                have hu4 := hlt4 u (by omega) hunw (mem_insert_self _ _)
                have hv4 := hlt4 v (by omega) hvnw (by simp)
                by_cases hlt : u.val < v.val
                · exact hnotwp (u.val - s, v.val - s) (hwp_mem (u.val - s) (v.val - s) (by omega) (by omega) hu4 hv4)
                    (Or.inl ⟨by omega, by omega⟩)
                · exact hnotwp (v.val - s, u.val - s) (hwp_mem (v.val - s) (u.val - s) (by omega) (by omega) hv4 hu4)
                    (Or.inr ⟨by omega, by omega⟩)
        · intro i hi
          rw [hws5_eq i hi, ← deg_H0_at_W hsimp hm0 hi]
          congr 1; ext e; simp only [edgesNotInW, mem_filter]
          constructor
          · rintro ⟨heH, x, hxe, hxs⟩
            refine ⟨heH, fun p _ h1 h2 hEq => ?_⟩
            have hxm : x ∈ ({⟨s + p.1, h1⟩, ⟨s + p.2, h2⟩} : B) := hEq ▸ hxe
            simp only [mem_insert, mem_singleton] at hxm
            rcases hxm with rfl | rfl <;> (dsimp at hxs; omega)
          · rintro ⟨heH, hnotwp⟩
            refine ⟨heH, ?_⟩
            by_contra hno; push_neg at hno
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hsimp e heH)
            have hus : s ≤ u.val := hno u (mem_insert_self _ _)
            have hvs : s ≤ v.val := hno v (by simp)
            have hunw : u.val < s + nw := hvert _ heH u (mem_insert_self _ _)
            have hvnw : v.val < s + nw := hvert _ heH v (by simp)
            have hlt4 : ∀ x : V, s ≤ x.val → x.val < s + nw → x ∈ ({u, v} : B) → get4 wS5 (x.val - s) < 4 := by
              intro x hxs hxnw hxe
              have hj : x.val - s < nw := by omega
              rw [hws5_eq (x.val - s) hj, ← deg_H0_at_W hsimp hm0 hj]
              have hxe' : ({u, v} : B) ∈ edgesInW H s := mem_filter.mpr ⟨heH, hno⟩
              have hpos : 1 ≤ PairDegree (edgesInW H s) x := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨hxe', hxe⟩⟩
              have h4 := hdegW (x.val - s) hj
              have hsum := deg_H_eq_H0_add_HW (H := H) s ⟨s + (x.val - s), by omega⟩
              have hxeq : x = ⟨s + (x.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hxeq] at hpos; omega
            have hu4 := hlt4 u hus hunw (mem_insert_self _ _)
            have hv4 := hlt4 v hvs hvnw (by simp)
            have hneV : u.val ≠ v.val := fun h => huv (Fin.ext h)
            by_cases hlt : u.val < v.val
            · exact hnotwp (u.val - s, v.val - s) (hwp_mem (u.val - s) (v.val - s) (by omega) (by omega) hu4 hv4) (by omega) (by omega)
                (by have hu_e : u = ⟨s + (u.val - s), by omega⟩ := Fin.ext (by dsimp; omega); have hv_e : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega); rw [← hu_e, ← hv_e])
            · exact hnotwp (v.val - s, u.val - s) (hwp_mem (v.val - s) (u.val - s) (by omega) (by omega) hv4 hu4) (by omega) (by omega)
                (by have hu_e : u = ⟨s + (u.val - s), by omega⟩ := Fin.ext (by dsimp; omega); have hv_e : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega); rw [← hu_e, ← hv_e, E19H4Absorb7Pd9.pair_comm])
      -- Now case split tag == 2 vs tag != 2 on hok!
      by_cases ht2 : ((readBits bs 2).1 == 2) = true
      · simp only [ht2, ↓reduceIte] at hok
        cases hres : checkDirectColH0 1 s nw wS5 (edgesOfAdj adj5 s) wMasks (readBits bs 2).2 with
        | mk ok b1 =>
          rw [hres] at hok; dsimp only at hok
          cases ok with
          | false => simp at hok
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            exact hrun_dfs true b1 (fun _ => checkDirectColH0_mode1_sound hsimp hm0 hres) hok
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hok
        exact hrun_dfs false (readBits bs 2).2 (fun h => absurd h (by decide)) hok
-- Helper: bitwise submask enumeration completeness for buildValidMasks!
private lemma submask_step_ge : ∀ m a x : Nat,
    (m &&& a) = m → (x &&& a) = x → x < m → x ≤ (m - 1) &&& a := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a x hm hx hlt
    have hm_pos : 0 < m := by omega
    by_cases hodd : m % 2 = 1
    · have hm1 : m - 1 = 2 * (m / 2) := by omega
      have hdiv : ((m - 1) &&& a) = m - 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        cases k with
        | zero => rw [Nat.testBit_zero, hm1]; simp
        | succ k' =>
          have h1 : (m - 1).testBit (k' + 1) = m.testBit (k' + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, hm1, Nat.mul_div_right _ (by omega)]
          rw [h1]
          have h2 : (m &&& a).testBit (k' + 1) = m.testBit (k' + 1) := congrArg (fun z => z.testBit (k' + 1)) hm
          rwa [Nat.testBit_and] at h2
      rw [hdiv]; omega
    · have heven : m % 2 = 0 := by omega
      have hm_div_lt : m / 2 < m := Nat.div_lt_self hm_pos (by omega)
      have hm_div_sub : (m / 2) &&& (a / 2) = m / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun z => z.testBit (k + 1)) hm
        rwa [Nat.testBit_and] at this
      have hx_div_sub : (x / 2) &&& (a / 2) = x / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun z => z.testBit (k + 1)) hx
        rwa [Nat.testBit_and] at this
      have hx_div_lt : x / 2 < m / 2 := by omega
      have hrec := ih (m / 2) hm_div_lt (a / 2) (x / 2) hm_div_sub hx_div_sub hx_div_lt
      have hm1_div : (m - 1) / 2 = m / 2 - 1 := by omega
      have hm1_mod : (m - 1) % 2 = 1 := by omega
      have hand_div : ((m - 1) &&& a) / 2 = (m / 2 - 1) &&& (a / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, hm1_div, Nat.testBit_div_two]
      have hand_mod : ((m - 1) &&& a) % 2 = a % 2 := by
        have h0 : ((m - 1) &&& a).testBit 0 = ((m - 1).testBit 0 && a.testBit 0) := Nat.testBit_and (m - 1) a 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hm1_mod] at h0
        have hlt2 : ((m - 1) &&& a) % 2 < 2 := Nat.mod_lt _ (by omega)
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
        cases h1 : ((m - 1) &&& a) % 2 <;> cases h2 : a % 2 <;> simp_all <;> omega
      have hx_mod_le : x % 2 ≤ a % 2 := by
        have h0 : (x &&& a).testBit 0 = x.testBit 0 := congrArg (fun z => z.testBit 0) hx
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
        have hx2 : x % 2 < 2 := Nat.mod_lt _ (by omega)
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
        cases h1 : x % 2 <;> cases h2 : a % 2 <;> simp_all <;> omega
      have hd_eq := Nat.div_add_mod ((m - 1) &&& a) 2
      rw [hand_div, hand_mod] at hd_eq
      omega

private lemma bvm_getMD_spec (deg54 m : Nat) :
    ∀ k md : Nat,
      (bvm_getMD deg54 m k md = md ∨ ∃ u < k, ((m &&& (1 <<< u)) != 0) = true ∧ bvm_getMD deg54 m k md = 6 - get4 deg54 u) := by
  intro k; induction k with
  | zero => intro md; exact Or.inl rfl
  | succ u ih =>
    intro md; simp only [bvm_getMD]
    by_cases hb : (m &&& (1 <<< u)) != 0
    · rw [if_pos hb]
      rcases ih (max md (6 - get4 deg54 u)) with h1 | ⟨v, hv, hbv, heq⟩
      · by_cases hle : md ≤ 6 - get4 deg54 u
        · exact Or.inr ⟨u, Nat.lt_succ_self u, hb, by rw [h1, Nat.max_eq_right hle]⟩
        · exact Or.inl (by rw [h1, Nat.max_eq_left (by omega)])
      · exact Or.inr ⟨v, Nat.lt_succ_of_lt hv, hbv, heq⟩
    · rw [if_neg hb]
      rcases ih md with h1 | ⟨v, hv, hbv, heq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨v, Nat.lt_succ_of_lt hv, hbv, heq⟩

-- Soundness of buildValidMasks: returns all valid submasks of avail0 in strictly descending order!
private lemma buildValidMasks_spec (s nw deg54 avail0 : Nat) (hav : avail0 < 1024) :
    (buildValidMasks s nw deg54 avail0).Pairwise (fun a b => a.1 > b.1) ∧
    ∀ x : Nat, x > 0 → (x &&& avail0) = x → 2 ≤ popc12 x → popc12 x ≤ 4 →
      bvm_getMD deg54 x s 2 ≤ popc12 x + nw - 1 →
      (x, popc12 x) ∈ buildValidMasks s nw deg54 avail0 := by
  have hgo : ∀ (fuel m : Nat) (acc : List (Nat × Nat)),
      m < fuel → (m &&& avail0) = m →
      acc.Pairwise (fun a b => a.1 < b.1) →
      (∀ p ∈ acc, m < p.1) →
      (buildValidMasks.go s nw deg54 avail0 fuel m acc).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ p ∈ acc, p ∈ buildValidMasks.go s nw deg54 avail0 fuel m acc) ∧
      (∀ x : Nat, 0 < x → x ≤ m → (x &&& avail0) = x → 2 ≤ popc12 x → popc12 x ≤ 4 →
        bvm_getMD deg54 x s 2 ≤ popc12 x + nw - 1 →
        (x, popc12 x) ∈ buildValidMasks.go s nw deg54 avail0 fuel m acc) := by
    intro fuel; induction fuel with
    | zero => intro m _ hlt; omega
    | succ f ih =>
      intro m acc hmf hm_sub hpw hgt
      simp only [buildValidMasks.go]
      by_cases hm0 : m = 0
      · subst hm0; rw [if_pos (by decide)]; exact ⟨hpw, fun _ h => h, fun _ hx hle => by omega⟩
      · rw [if_neg (by simp [hm0])]
        have hnm_le : (m - 1) &&& avail0 ≤ m - 1 := Nat.and_le_left
        have hnm_lt : (m - 1) &&& avail0 < f := by omega
        have hnm_sub : (((m - 1) &&& avail0) &&& avail0) = (m - 1) &&& avail0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_and]; cases (m - 1).testBit k <;> cases avail0.testBit k <;> rfl
        by_cases hbad1 : popc12 m < 2 ∨ popc12 m > 4
        · have hc1 : (decide (popc12 m < 2) || decide (popc12 m > 4)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad1
          rw [if_pos hc1]
          have ⟨h1, h2, h3⟩ := ih _ acc hnm_lt hnm_sub hpw (fun p hp => by have := hgt p hp; omega)
          refine ⟨h1, h2, fun x hx0 hxm hxsub h2' h4' hmd' => ?_⟩
          have hxm_lt : x < m := by
            by_contra hge; have hEq : x = m := by omega
            subst hEq; omega
          exact h3 x hx0 (submask_step_ge m avail0 x hm_sub hxsub hxm_lt) hxsub h2' h4' hmd'
        · have hc1 : (decide (popc12 m < 2) || decide (popc12 m > 4)) = false := by
            apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact hbad1 h
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hbad2 : popc12 m + nw - 1 < bvm_getMD deg54 m s 2
          · rw [if_pos (by simpa using hbad2)]
            have ⟨h1, h2, h3⟩ := ih _ acc hnm_lt hnm_sub hpw (fun p hp => by have := hgt p hp; omega)
            refine ⟨h1, h2, fun x hx0 hxm hxsub h2' h4' hmd' => ?_⟩
            have hxm_lt : x < m := by
              by_contra hge; have hEq : x = m := by omega
              subst hEq; omega
            exact h3 x hx0 (submask_step_ge m avail0 x hm_sub hxsub hxm_lt) hxsub h2' h4' hmd'
          · rw [if_neg (by simpa using hbad2)]
            have hpw' : ((m, popc12 m) :: acc).Pairwise (fun a b => a.1 < b.1) :=
              List.pairwise_cons.mpr ⟨fun p hp => hgt p hp, hpw⟩
            have hgt' : ∀ p ∈ (m, popc12 m) :: acc, ((m - 1) &&& avail0) < p.1 := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hr
              · omega
              · have := hgt p hr; omega
            have ⟨h1, h2, h3⟩ := ih _ ((m, popc12 m) :: acc) hnm_lt hnm_sub hpw' hgt'
            refine ⟨h1, fun p hp => h2 p (List.mem_cons_of_mem _ hp), fun x hx0 hxm hxsub h2' h4' hmd' => ?_⟩
            by_cases hEq : x = m
            · subst hEq; exact h2 (x, popc12 x) (List.mem_cons_self ..)
            · exact h3 x hx0 (submask_step_ge m avail0 x hm_sub hxsub (by omega)) hxsub h2' h4' hmd'
  have hav_self : avail0 &&& avail0 = avail0 := Nat.and_self avail0
  have ⟨h1, _, h3⟩ := hgo 1025 avail0 [] (by omega) hav_self List.Pairwise.nil (by simp)
  unfold buildValidMasks
  refine ⟨?_, fun x hx0 hxsub h2 h4 hmd => ?_⟩
  · rw [List.pairwise_reverse]; exact h1
  · rw [List.mem_reverse]
    have hle : x ≤ avail0 := by rw [← hxsub]; exact Nat.and_le_right
    exact h3 x hx0 hle hxsub h2 h4 hmd

private lemma forCands_sound (f : Nat → Nat → List (Nat × Nat) → BS → Bool × BS) :
    ∀ (ls : List (Nat × Nat)) (b b' : BS),
      forCands f ls b = (true, b') →
      ∀ m pc tail, (∃ pref, ls = pref ++ (m, pc) :: tail) →
        ∃ b1 b2, f m pc ((m, pc) :: tail) b1 = (true, b2) := by
  intro ls; induction ls with
  | nil =>
    intro b b' _ m pc tail ⟨pref, heq⟩
    cases pref <;> simp at heq
  | cons x rest ih =>
    rcases x with ⟨m0, pc0⟩
    intro b b' hok m pc tail ⟨pref, heq⟩
    simp only [forCands] at hok
    cases h1 : f m0 pc0 ((m0, pc0) :: rest) b with
    | mk ok1 b1 =>
      rw [h1] at hok
      cases ok1 with
      | false => simp at hok
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases pref with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨b, b1, h1⟩
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact ih b1 b' hok m pc tail ⟨ys, heq.2⟩

private lemma com_decNeed_get4 (m : Nat) :
    ∀ k rn u : Nat,
      (∀ v < k, get4 rn v < 16) →
      get4 (com_decNeed k m rn) u =
        if u < k ∧ ((m &&& (1 <<< u)) != 0) = true then get4 rn u - 1 else get4 rn u := by
  intro k; induction k with
  | zero => intro rn u _; simp [com_decNeed]
  | succ j ih =>
    intro rn u hlt
    simp only [com_decNeed]
    by_cases hb : (m &&& (1 <<< j)) != 0
    · rw [if_pos hb]
      have hj16 : get4 rn j - 1 < 16 := by have := hlt j (Nat.lt_succ_self j); omega
      rw [ih _ u (fun v hv => by rw [get4_set4 _ _ _ _ hj16, if_neg (by omega)]; exact hlt v (Nat.lt_succ_of_lt hv)),
          get4_set4 _ _ _ _ hj16]
      by_cases huj : u = j
      · subst huj; simp [hb]
      · simp [huj, show u < j ↔ u < j + 1 by omega]
    · rw [if_neg hb, ih rn u (fun v hv => hlt v (Nat.lt_succ_of_lt hv))]
      by_cases huj : u = j
      · subst huj; simp [hb]
      · simp [huj, show u < j ↔ u < j + 1 by omega]

private lemma com_calcAvail_spec (remW1 remNeed : Nat) :
    ∀ k av : Nat,
      (∀ u < k, get4 remNeed u ≤ remW1) →
      (com_calcAvail remW1 remNeed k av).1 = true ∧
      ∀ u : Nat, (((com_calcAvail remW1 remNeed k av).2 &&& (1 <<< u)) != 0) =
        (((av &&& (1 <<< u)) != 0) || (decide (u < k) && decide (get4 remNeed u > 0))) := by
  intro k; induction k with
  | zero => intro av _; simp [com_calcAvail]
  | succ j ih =>
    intro av hle
    simp only [com_calcAvail]
    have hnot : ¬ (get4 remNeed j > remW1) := by have := hle j (Nat.lt_succ_self j); omega
    rw [if_neg (by simpa using hnot)]
    have ⟨h1, h2⟩ := ih (if get4 remNeed j > 0 then av ||| (1 <<< j) else av) (fun u hu => hle u (Nat.lt_succ_of_lt hu))
    refine ⟨h1, fun u => ?_⟩
    rw [h2 u]
    by_cases hj : get4 remNeed j > 0
    · rw [if_pos (by simpa using hj), testBit_and_shift_one, Nat.testBit_or, Nat.testBit_shiftLeft, ← testBit_and_shift_one]
      by_cases huj : u = j
      · subst huj; simp [hj]
      · have hbit0 : (decide (j ≤ u) && Nat.testBit 1 (u - j)) = false := by
          apply Bool.eq_false_iff.mpr; intro ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          have hsub : u - j = 0 := by cases hd : u - j with | zero => rfl | succ d => rw [hd] at ht; simp [Nat.testBit_succ] at ht
          omega
        rw [hbit0, Bool.or_false]
        have : decide (u < j) = decide (u < j + 1) := by by_cases h : u < j <;> simp [h, show u < j + 1 ↔ u < j by omega]
        rw [this]
    · rw [if_neg (by simpa using hj)]
      by_cases huj : u = j
      · subst huj; simp [hj]
      · have : decide (u < j) = decide (u < j + 1) := by by_cases h : u < j <;> simp [h, show u < j + 1 ↔ u < j by omega]
        rw [this]

private lemma com_initDeg_spec (adj5 : Nat) :
    ∀ k d4 n4 tot : Nat,
      (∀ u < k, popc12 (get12 adj5 u) ≤ 5) →
      let (d4', n4', tot') := com_initDeg adj5 k d4 n4 tot
      (∀ u < k, get4 d4' u = popc12 (get12 adj5 u)) ∧
      (∀ u < k, get4 n4' u = 5 - popc12 (get12 adj5 u)) ∧
      tot' = tot + ∑ u ∈ Finset.range k, (5 - popc12 (get12 adj5 u)) := by
  intro k; induction k with
  | zero => intro d4 n4 tot _; simp [com_initDeg]
  | succ j ih =>
    intro d4 n4 tot hle
    simp only [com_initDeg]
    have hj5 : popc12 (get12 adj5 j) ≤ 5 := hle j (Nat.lt_succ_self j)
    have ⟨hd, hn, htot⟩ := ih (set4 d4 j (popc12 (get12 adj5 j))) (set4 n4 j (5 - popc12 (get12 adj5 j))) (tot + (5 - popc12 (get12 adj5 j)))
      (fun u hu => hle u (Nat.lt_succ_of_lt hu))
    -- Wait: ih only says get4 at u < j! Also show com_initDeg preserves get4 at u >= k!
    have hpres : ∀ (m a b t x : Nat), (∀ u < m, popc12 (get12 adj5 u) ≤ 5) → m ≤ x →
        get4 (com_initDeg adj5 m a b t).1 x = get4 a x ∧ get4 (com_initDeg adj5 m a b t).2.1 x = get4 b x := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
      | succ i ihp =>
        intro a b t x h5 hix
        simp only [com_initDeg]
        have hi5 := h5 i (Nat.lt_succ_self i)
        have ⟨h1, h2⟩ := ihp (set4 a i (popc12 (get12 adj5 i))) (set4 b i (5 - popc12 (get12 adj5 i))) (t + (5 - popc12 (get12 adj5 i))) x (fun u hu => h5 u (Nat.lt_succ_of_lt hu)) (by omega)
        rw [h1, h2, get4_set4 _ _ _ _ (by omega), get4_set4 _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl⟩
    refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
    · by_cases huj : u = j
      · subst huj; rw [(hpres u _ _ _ u (fun v hv => hle v (Nat.lt_succ_of_lt hv)) le_rfl).1, get4_set4 _ _ _ _ (by omega), if_pos rfl]
      · exact hd u (by omega)
    · by_cases huj : u = j
      · subst huj; rw [(hpres u _ _ _ u (fun v hv => hle v (Nat.lt_succ_of_lt hv)) le_rfl).2, get4_set4 _ _ _ _ (by omega), if_pos rfl]
      · exact hn u (by omega)
    · rw [htot, Finset.sum_range_succ]; omega

private lemma com_calcAvail0_spec (need0 : Nat) :
    ∀ k av : Nat, ∀ u : Nat,
      (((com_calcAvail0 need0 k av) &&& (1 <<< u)) != 0) =
        (((av &&& (1 <<< u)) != 0) || (decide (u < k) && decide (get4 need0 u > 0))) := by
  intro k; induction k with
  | zero => intro av u; simp [com_calcAvail0]
  | succ j ih =>
    intro av u; simp only [com_calcAvail0]
    rw [ih _ u]
    by_cases hj : get4 need0 j > 0
    · rw [if_pos (by simpa using hj), testBit_and_shift_one, Nat.testBit_or, Nat.testBit_shiftLeft, ← testBit_and_shift_one]
      by_cases huj : u = j
      · subst huj; simp [hj]
      · have hbit0 : (decide (j ≤ u) && Nat.testBit 1 (u - j)) = false := by
          apply Bool.eq_false_iff.mpr; intro ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          have hsub : u - j = 0 := by cases hd : u - j with | zero => rfl | succ d => rw [hd] at ht; simp [Nat.testBit_succ] at ht
          omega
        rw [hbit0, Bool.or_false]
        have : decide (u < j) = decide (u < j + 1) := by by_cases h : u < j <;> simp [h, show u < j + 1 ↔ u < j by omega]
        rw [this]
    · rw [if_neg (by simpa using hj)]
      by_cases huj : u = j
      · subst huj; simp [hj]
      · have : decide (u < j) = decide (u < j + 1) := by by_cases h : u < j <;> simp [h, show u < j + 1 ↔ u < j by omega]
        rw [this]

-- Soundness of com_dfsW!
private lemma com_dfsW_sound {H : S} {s nw adj5 deg54 : Nat} {auts wMasks : List Nat}
    (hcrit : FiveCritical H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hS5 : ∀ u : V, u.val < s → PairDegree H u = 5)
    (hdeg54 : ∀ (u : Nat) (hu : u < s), get4 deg54 u = PairDegree (edgesInS5 H s) ⟨u, by have := hm0.1; omega⟩)
    (hdegW : ∀ i : Nat, (hi : i < nw) → PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ 4)
    (hw24 : ∀ m ∈ wMasks, 2 ≤ popc12 m ∧ popc12 m ≤ 4)
    (hminAut : ∀ p ∈ auts, lexLt (sortDesc (wMasks.map (applyAutMask s p))) wMasks = false) :
    ∀ (remW : Nat) (cands : List (Nat × Nat)) (remTot remNeed : Nat) (revW : List Nat) (b0 b1 : BS),
      ∀ (tailW : List Nat),
      wMasks = revW.reverse ++ tailW →
      tailW.length = remW →
      tailW.Pairwise (· ≥ ·) →
      cands.Pairwise (fun a b => a.1 > b.1) →
      (∀ m ∈ tailW, (m, popc12 m) ∈ cands) →
      remTot = (tailW.map popc12).sum →
      (∀ u < s, get4 remNeed u = (tailW.filter fun m => (m &&& (1 <<< u)) != 0).length) →
      com_dfsW s nw adj5 deg54 (edgesOfAdj adj5 s) auts remW cands remTot remNeed revW b0 = (true, b1) →
      ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
        ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  intro remW; induction remW with
  | zero =>
    intro cands remTot remNeed revW b0 b1 tailW hwm hlen _ _ _ htot _ hok
    have hnil : tailW = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.map_nil, List.sum_nil, List.append_nil] at htot hwm
    subst htot; subst hwm
    simp only [com_dfsW, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
    exact checkWConfigFast_sound hcrit hm0 hS5 hdeg54 hdegW (fun m hm => (hw24 m hm).1) hminAut hok
  | succ r ih =>
    intro cands remTot remNeed revW b0 b1 tailW hwm hlen htw_pw hc_pw htw_in htot hneed hok
    cases tailW with
    | nil => simp at hlen
    | cons m rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hbounds : ∀ ls : List Nat, (∀ x ∈ ls, 2 ≤ popc12 x ∧ popc12 x ≤ 4) →
          2 * ls.length ≤ (ls.map popc12).sum ∧ (ls.map popc12).sum ≤ 4 * ls.length := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons x xs ihb =>
          intro h24; have hx := h24 x (List.mem_cons_self ..)
          have hxs := ihb (fun y hy => h24 y (List.mem_cons_of_mem _ hy))
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      have hsub_all : ∀ x ∈ m :: rest, 2 ≤ popc12 x ∧ popc12 x ≤ 4 := fun x hx =>
        hw24 x (hwm ▸ List.mem_append_right _ hx)
      have htot_b := hbounds (m :: rest) hsub_all
      have hrest_b := hbounds rest (fun x hx => hsub_all x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, hlen] at htot_b
      simp only [hlen] at hrest_b
      simp only [com_dfsW] at hok
      have hnot_tot : (decide (remTot > 4 * (r + 1)) || decide (remTot < 2 * (r + 1))) = false := by
        apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
      rw [if_neg (by simp [hnot_tot])] at hok
      have hneed_le : ∀ u < s, get4 remNeed u ≤ r + 1 := fun u hu => by
        rw [hneed u hu]
        exact (List.length_filter_le _ _).trans (by simp [hlen])
      have ⟨hokAv, havSpec⟩ := com_calcAvail_spec (r + 1) remNeed s 0 hneed_le
      set resAv := com_calcAvail (r + 1) remNeed s 0
      change (if !resAv.1 then (true, b0) else _) = (true, b1) at hok
      rw [hokAv] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hm_in : (m, popc12 m) ∈ cands := htw_in m (List.mem_cons_self ..)
      obtain ⟨pref, tailC, hsplit⟩ := List.append_of_mem hm_in
      obtain ⟨b_in, b_out, hstep⟩ := forCands_sound _ cands b0 b1 hok m (popc12 m) tailC ⟨pref, hsplit⟩
      -- Check the inner guard passes for (m, popc12 m)!
      have hm_sub_av : (m &&& resAv.2) = m := by
        apply Nat.eq_of_testBit_eq; intro u
        rw [Nat.testBit_and]
        cases hm_u : m.testBit u with
        | false => simp
        | true =>
          have hm_bit : ((m &&& (1 <<< u)) != 0) = true := by rwa [testBit_and_shift_one]
          have hm_mem : m ∈ wMasks := hwm ▸ List.mem_append_right _ (List.mem_cons_self ..)
          have hus : u < s := (hm0.2.2.2.1 m hm_mem).2 u hm_bit
          have hpos : get4 remNeed u > 0 := by
            rw [hneed u hus]; simp [List.filter_cons, hm_bit]
          have hav_u : ((resAv.2 &&& (1 <<< u)) != 0) = true := by
            rw [havSpec u]; simp [hus, hpos]
          rw [testBit_and_shift_one] at hav_u
          rw [hav_u]; rfl
      have htot_m : remTot = popc12 m + (rest.map popc12).sum := by rw [htot]; simp
      have hguardF : ((m &&& resAv.2) != m || decide (remTot < popc12 m) || decide (remTot - popc12 m > 4 * r) || decide (remTot - popc12 m < 2 * r)) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact h1 hm_sub_av
        · omega
        · omega
        · omega
      rw [if_neg (by simp [hguardF])] at hstep
      -- Check tailC is strictly descending and contains all of rest!
      have htail_pw : ((m, popc12 m) :: tailC).Pairwise (fun a b => a.1 > b.1) := by
        rw [hsplit] at hc_pw
        exact (List.pairwise_append.mp hc_pw).2.1
      have hrest_in_tail : ∀ x ∈ rest, (x, popc12 x) ∈ (m, popc12 m) :: tailC := by
        intro x hx
        have hle_m : m ≥ x := (List.pairwise_cons.mp htw_pw).1 x hx
        have hx_in : (x, popc12 x) ∈ pref ++ (m, popc12 m) :: tailC := hsplit ▸ htw_in x (List.mem_cons_of_mem _ hx)
        rcases List.mem_append.mp hx_in with hpref | htl
        · exfalso
          rw [hsplit] at hc_pw
          have hgt : x > m := (List.pairwise_append.mp hc_pw).2.2 (x, popc12 x) hpref (m, popc12 m) (List.mem_cons_self ..)
          omega
        · exact htl
      have hr_le_nw : r + 1 ≤ nw := by
        have h1 : wMasks.length = revW.length + (r + 1) := by
          have := congrArg List.length hwm; simp [hlen] at this; omega
        have := hm0.2.1; omega
      have hneed_rest : ∀ u < s, get4 (com_decNeed s m remNeed) u = (rest.filter fun x => (x &&& (1 <<< u)) != 0).length := by
        intro u hu
        rw [com_decNeed_get4 m s remNeed u (fun v hv => by have := hneed_le v hv; have := hm0.1; omega)]
        rw [hneed u hu, List.filter_cons]
        by_cases hb : (m &&& (1 <<< u)) != 0
        · rw [if_pos ⟨hu, hb⟩, if_pos hb]; simp
        · rw [if_neg (fun h => hb h.2), if_neg hb]
      refine ih ((m, popc12 m) :: tailC) (remTot - popc12 m) (com_decNeed s m remNeed) (m :: revW) b_in b_out rest ?_ hlen
        (List.pairwise_cons.mp htw_pw).2 htail_pw hrest_in_tail (by omega) hneed_rest hstep
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; exact hwm

-- Soundness of checkOneM0!
private lemma checkOneM0_sound {H : S} {s nw adj5 m0 : Nat} {auts wMasks ws : List Nat}
    (hcrit : FiveCritical H) (hm0 : MatchesH0 H s nw adj5 wMasks)
    (hS5 : ∀ u : V, u.val < s → PairDegree H u = 5)
    (hdegW : ∀ i : Nat, (hi : i < nw) → PairDegree H ⟨s + i, by have := hm0.1; omega⟩ ≤ 4)
    (hw24 : ∀ m ∈ wMasks, 2 ≤ popc12 m ∧ popc12 m ≤ 4)
    (hw_head : ∃ tailW, wMasks = m0 :: tailW)
    (hw_pw : wMasks.Pairwise (· ≥ ·))
    (hminAut : ∀ p ∈ auts, lexLt (sortDesc (wMasks.map (applyAutMask s p))) wMasks = false)
    (hs10 : s ≤ 10)
    (hok : checkOneM0 s nw adj5 m0 auts ws = true) :
    ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
      ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  have hsimp := hcrit.1; have hsnw := hm0.1; have hlen := hm0.2.1; have hvert := hm0.2.2.1; have hsub := hm0.2.2.2.1
  rcases hw_head with ⟨tailW, hwm_eq⟩
  have hnw_pos : 1 ≤ nw := by rw [← hlen, hwm_eq]; simp
  -- Connect popc12 (get12 adj5 u) to PairDegree (edgesInS5 H s) u!
  have hdeg5_eq : ∀ (u : Nat) (hu : u < s), popc12 (get12 adj5 u) = PairDegree (edgesInS5 H s) ⟨u, by omega⟩ := by
    intro u hu
    have hd5nb : PairDegree (edgesInS5 H s) ⟨u, by omega⟩ = (nb (edgesInS5 H s) ⟨u, by omega⟩).card := deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) _
    rw [popc12_eq_card (get12_lt adj5 u), hd5nb]
    congr 1; ext v; simp only [nb, mem_filter, mem_univ, true_and]
    constructor
    · intro hb; exact (hm0.2.2.2.2.1 ⟨u, by omega⟩ v).mpr hb
    · intro he5; exact (hm0.2.2.2.2.1 ⟨u, by omega⟩ v).mp he5
  have hdeg5_le5 : ∀ u < s, popc12 (get12 adj5 u) ≤ 5 := fun u hu => by
    rw [hdeg5_eq u hu]
    have hsub : PairDegree (edgesInS5 H s) ⟨u, by omega⟩ ≤ PairDegree H ⟨u, by omega⟩ :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have h5 := hS5 ⟨u, by omega⟩ hu
    omega
  have ⟨hd54, hneed0, htot0⟩ := com_initDeg_spec adj5 s 0 0 0 hdeg5_le5
  set resInit := com_initDeg adj5 s 0 0 0
  have hdeg54 : ∀ (u : Nat) (hu : u < s), get4 resInit.1 u = PairDegree (edgesInS5 H s) ⟨u, by omega⟩ := fun u hu => by
    rw [hd54 u hu, hdeg5_eq u hu]
  -- For each u < s, 5 - deg_{S5}(u) = #{w ∈ W | {u, w} ∈ H} = (wMasks.filter (bit u)).length!
  have hneed_eq : ∀ u < s, 5 - popc12 (get12 adj5 u) = (wMasks.filter fun m => (m &&& (1 <<< u)) != 0).length := by
    intro u hu
    rw [hdeg5_eq u hu]
    have h5 := hS5 ⟨u, by omega⟩ hu
    -- Partition edges of H incident to u into edgesInS5 H s and edges with other endpoint in W!
    let uV : V := ⟨u, by omega⟩
    have hpart : PairDegree H uV = PairDegree (edgesInS5 H s) uV + (Finset.univ.filter fun i : Fin nw => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
      have hd1 : PairDegree H uV = (nb H uV).card := deg_eq_card_nb hsimp uV
      have hd2 : PairDegree (edgesInS5 H s) uV = (nb (edgesInS5 H s) uV).card :=
        deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) uV
      rw [hd1, hd2]
      let nbS5 := (nb H uV).filter fun v => v.val < s
      let nbW := (nb H uV).filter fun v => s ≤ v.val
      have hunion : nb H uV = nbS5 ∪ nbW := by
        ext v; simp only [nbS5, nbW, mem_union, mem_filter]
        constructor
        · intro hv; by_cases hlt : v.val < s; exact Or.inl ⟨hv, hlt⟩; exact Or.inr ⟨hv, by omega⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hdisj : Disjoint nbS5 nbW := by rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [hunion, card_union_of_disjoint hdisj]
      have hS5_eq : nbS5 = nb (edgesInS5 H s) uV := by
        ext v; simp only [nbS5, nb, edgesInS5, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨heH, hvs⟩
          exact ⟨heH, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu; exact hvs⟩
        · rintro ⟨heH, hall⟩; exact ⟨heH, hall v (by simp)⟩
      have hW_card : nbW.card = (Finset.univ.filter fun i : Fin nw => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
        refine Finset.card_bij (fun v hv => ⟨v.val - s, by
            have h1 := (mem_filter.mp hv).1
            have hlt := hvert _ (mem_filter.mp h1).2 v (by simp)
            have hge := (mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
        · intro v hv
          have h1 := (mem_filter.mp hv).1; have hge := (mem_filter.mp hv).2
          have hvH : ({uV, v} : B) ∈ H := (mem_filter.mp h1).2
          have hlt := hvert _ hvH v (by simp)
          have hveq : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
          exact mem_filter.mpr ⟨mem_univ _, (hm0.2.2.2.2.2 uV (v.val - s) (by omega) (by omega) hu).mp (hveq ▸ hvH)⟩
        · intro v1 hv1 v2 hv2 hEq
          have h1 := (mem_filter.mp hv1).2; have h2 := (mem_filter.mp hv2).2
          have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
        · intro i hi
          let wi : V := ⟨s + i.val, by omega⟩
          have heH : ({uV, wi} : B) ∈ H := (hm0.2.2.2.2.2 uV i.val (by omega) i.isLt hu).mpr (mem_filter.mp hi).2
          exact ⟨wi, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heH⟩, by dsimp [wi]; omega⟩,
            Fin.ext (by dsimp [wi]; omega)⟩
      rw [hS5_eq, hW_card]
    -- Show (Finset.univ.filter fun i : Fin nw => ...).card = (wMasks.filter ...).length!
    have hflt_len : ∀ (ls : List Nat) (p : Nat → Bool),
        (ls.filter p).length = (Finset.univ.filter fun i : Fin ls.length => p (ls.getD i.val 0) = true).card := by
      intro ls p; induction ls with
      | nil => simp
      | cons x xs ih =>
        rw [List.filter_cons]
        have hbij : (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true).card =
            (if p x = true then 1 else 0) + (Finset.univ.filter fun i : Fin xs.length => p (xs.getD i.val 0) = true).card := by
          let S0 := (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true).filter fun i => i.val = 0
          let Spos := (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true).filter fun i => i.val ≠ 0
          have hu : (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true) = S0 ∪ Spos := by
            ext i; simp only [S0, Spos, mem_union, mem_filter]; tauto
          have hd : Disjoint S0 Spos := by rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
          rw [hu, card_union_of_disjoint hd]
          have hc0 : S0.card = if p x = true then 1 else 0 := by
            by_cases hpx : p x = true
            · rw [if_pos hpx]
              have : S0 = {⟨0, by simp⟩} := by
                ext i; simp only [S0, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
                constructor
                · rintro ⟨_, h0⟩; exact h0
                · intro h0; exact ⟨by rw [h0]; simpa using hpx, h0⟩
              rw [this, card_singleton]
            · rw [if_neg hpx, card_eq_zero, eq_empty_iff_forall_notMem]
              intro i hi; rcases mem_filter.mp hi with ⟨h1, h0⟩
              have := (mem_filter.mp h1).2; rw [h0] at this; exact hpx (by simpa using this)
          have hcp : Spos.card = (Finset.univ.filter fun i : Fin xs.length => p (xs.getD i.val 0) = true).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val - 1, by have := i.isLt; have := (mem_filter.mp hi).2; simp at *; omega⟩) ?_ ?_ ?_
            · intro i hi
              have h1 := (mem_filter.mp (mem_filter.mp hi).1).2
              have hne := (mem_filter.mp hi).2
              have hsub : i.val = (i.val - 1) + 1 := by omega
              rw [hsub] at h1; exact mem_filter.mpr ⟨mem_univ _, by simpa using h1⟩
            · intro i1 h1 i2 h2 hEq
              have hn1 := (mem_filter.mp h1).2; have hn2 := (mem_filter.mp h2).2
              have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
            · intro j hj
              refine ⟨⟨j.val + 1, by simp⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩, Fin.ext (by simp)⟩
              simpa using (mem_filter.mp hj).2
          rw [hc0, hcp]
        rw [hbij, ← ih]; by_cases hpx : p x = true
        · simp [hpx, Nat.add_comm]
        · simp [hpx]
    have hfl := hflt_len wMasks (fun m => (m &&& (1 <<< u)) != 0)
    have hcast : (Finset.univ.filter fun i : Fin nw => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card =
        (Finset.univ.filter fun i : Fin wMasks.length => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
      cases hlen; rfl
    rw [hcast, ← hfl] at hpart
    dsimp only [uV] at hpart
    omega
  -- Compute tot0 = (wMasks.map popc12).sum!
  have htot_eq : resInit.2.2 = (wMasks.map popc12).sum := by
    rw [htot0, Nat.zero_add]
    have hsum_flt : ∀ (ls : List Nat), (∀ m ∈ ls, m < 4096 ∧ ∀ u : Nat, ((m &&& (1 <<< u)) != 0) = true → u < s) →
        ∑ u ∈ Finset.range s, (ls.filter fun m => (m &&& (1 <<< u)) != 0).length = (ls.map popc12).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons m rest ihr =>
        intro hs_m
        have hm := hs_m m (List.mem_cons_self ..)
        have hpc_eq : popc12 m = ∑ u ∈ Finset.range s, if ((m &&& (1 <<< u)) != 0) = true then 1 else 0 := by
          rw [popc12_eq_card hm.1, ← Finset.card_filter]
          refine Finset.card_bij (fun (v : V) _ => v.val) ?_ ?_ ?_
          · intro v hv
            have hb := (mem_filter.mp hv).2
            exact mem_filter.mpr ⟨mem_range.mpr (hm.2 v.val hb), hb⟩
          · intro v1 _ v2 _ hEq; exact Fin.ext hEq
          · intro u hu
            rcases mem_filter.mp hu with ⟨hr, hb⟩
            have hu12 : u < 12 := by have := mem_range.mp hr; omega
            exact ⟨⟨u, hu12⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        rw [← ihr (fun x hx => hs_m x (List.mem_cons_of_mem _ hx)), hpc_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hbu : ((m &&& (1 <<< u)) != 0) = true <;> simp [hbu, Nat.add_comm]
    calc ∑ u ∈ Finset.range s, (5 - popc12 (get12 adj5 u))
        = ∑ u ∈ Finset.range s, (wMasks.filter fun m => (m &&& (1 <<< u)) != 0).length :=
          Finset.sum_congr rfl fun u hu => hneed_eq u (mem_range.mp hu)
      _ = (wMasks.map popc12).sum := hsum_flt wMasks hsub
  -- Verify avail0 < 1024 and every m ∈ wMasks is in buildValidMasks!
  let avail0 := com_calcAvail0 resInit.2.1 s 0
  have hav_lt : avail0 < 1024 := by
    have hgo : ∀ k av : Nat, k ≤ 10 → av < 1024 → com_calcAvail0 resInit.2.1 k av < 1024 := by
      intro k; induction k with
      | zero => intro av _ h; exact h
      | succ j ih =>
        intro av hj hav
        simp only [com_calcAvail0]
        split_ifs
        · refine ih _ (by omega) ?_
          have hsh : (1 <<< j) < 2 ^ 10 := by
            rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
          exact Nat.or_lt_two_pow hav hsh
        · exact ih av (by omega) hav
    exact hgo s 0 hs10 (by omega)
  have ⟨hbvm_pw, hbvm_in⟩ := buildValidMasks_spec s nw resInit.1 avail0 hav_lt
  have htail_in : ∀ m ∈ tailW, (m, popc12 m) ∈ (buildValidMasks s nw resInit.1 avail0).dropWhile (fun p => p.1 > m0) := by
    intro m hm
    have hm_w : m ∈ wMasks := hwm_eq ▸ List.mem_cons_of_mem _ hm
    have hm_24 := hw24 m hm_w
    have hm_pos : 0 < m := by
      by_contra h0; have hm0' : m = 0 := by omega
      have hpc0 : popc12 0 = 0 := by decide
      rw [hm0', hpc0] at hm_24; omega
    have hm_sub : (m &&& avail0) = m := by
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_and]
      cases hmu : m.testBit u with
      | false => simp
      | true =>
        have hbit : ((m &&& (1 <<< u)) != 0) = true := by rwa [testBit_and_shift_one]
        have hus : u < s := (hsub m hm_w).2 u hbit
        have hpos : get4 resInit.2.1 u > 0 := by
          rw [hneed0 u hus, hneed_eq u hus]
          have : m ∈ wMasks.filter (fun x => (x &&& (1 <<< u)) != 0) := List.mem_filter.mpr ⟨hm_w, hbit⟩
          exact List.length_pos_of_mem this
        have hav_u : ((avail0 &&& (1 <<< u)) != 0) = true := by
          rw [com_calcAvail0_spec]; simp [hus, hpos]
        rw [testBit_and_shift_one] at hav_u; rw [hav_u]; rfl
    -- Show bvm_getMD resInit.1 m s 2 <= popc12 m + nw - 1 using VAL!
    have hmd_le : bvm_getMD resInit.1 m s 2 ≤ popc12 m + nw - 1 := by
      rcases bvm_getMD_spec resInit.1 m s 2 with h2 | ⟨u, hus, hbit, heq⟩
      · omega
      · rw [heq, hdeg54 u hus]
        -- Find index i < nw with wMasks[i] = m!
        obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hm_w
        have hi : i < nw := by omega
        have hm_getD : wMasks.getD i 0 = m := by simp [List.getD_eq_getElem?_getD, hi_len, hi_eq]
        let uV : V := ⟨u, by omega⟩; let wi : V := ⟨s + i, by omega⟩
        have heH : ({uV, wi} : B) ∈ H := (hm0.2.2.2.2.2 uV i (by omega) hi hus).mpr (by rwa [hm_getD])
        have hval := vizing_adjacency_lemma hcrit heH
        have hsub5 : (nb H uV).filter (fun w => w ≠ wi ∧ PairDegree H w = 5) ⊆ nb (edgesInS5 H s) uV := by
          intro w hw
          rcases mem_filter.mp hw with ⟨hnb, _, hd5⟩
          have hwH : ({uV, w} : B) ∈ H := (mem_filter.mp hnb).2
          have hw_lt_s : w.val < s := by
            by_contra hge
            have hw_lt : w.val < s + nw := hvert _ hwH w (by simp)
            have h4 := hdegW (w.val - s) (by omega)
            have hweq : w = ⟨s + (w.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hweq] at hd5; omega
          exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hwH, fun x hx => by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hus; exact hw_lt_s⟩⟩
        have hcard := card_le_card hsub5
        have hnb_eq : (nb (edgesInS5 H s) uV).card = PairDegree (edgesInS5 H s) uV :=
          (deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) uV).symm
        rw [hnb_eq] at hcard
        -- Also PairDegree H wi <= popc12 m + (nw - 1) since wi has at most nw - 1 neighbors in W!
        have hsum := deg_H_eq_H0_add_HW (H := H) s wi
        have hd0 := deg_H0_at_W hsimp hm0 hi
        rw [hm_getD] at hd0
        have hdHW_le : PairDegree (edgesInW H s) wi ≤ nw - 1 := by
          have hdWnb : PairDegree (edgesInW H s) wi = (nb (edgesInW H s) wi).card := deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) wi
          rw [hdWnb]
          have hsubW : nb (edgesInW H s) wi ⊆ (Finset.univ.filter fun v : V => s ≤ v.val ∧ v.val < s + nw).erase wi := by
            intro v hv
            have heW : ({wi, v} : B) ∈ edgesInW H s := (mem_filter.mp hv).2
            have he2 := mem_filter.mp heW
            have hne : v ≠ wi := (pair_card_two_ne (hsimp _ he2.1)).symm
            exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, he2.2 v (by simp), hvert _ he2.1 v (by simp)⟩⟩
          have hcardW : (Finset.univ.filter fun v : V => s ≤ v.val ∧ v.val < s + nw).card = nw := by
            have hcf : (Finset.univ : Finset (Fin nw)).card = nw := by simp
            conv_rhs => rw [← hcf]
            refine Finset.card_bij (fun (v : V) hv => (⟨v.val - s, by
                have h2 := (mem_filter.mp hv).2; omega⟩ : Fin nw)) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro v1 hv1 v2 hv2 hEq
              have h1 := (mem_filter.mp hv1).2; have h2 := (mem_filter.mp hv2).2
              have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
            · intro j _
              have hjlt : j.val < nw := j.isLt
              exact ⟨⟨s + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩
          exact (card_le_card hsubW).trans (by
            rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by dsimp [wi]; omega, by dsimp [wi]; omega⟩), hcardW])
        have hle1 : 6 - PairDegree H wi ≤ PairDegree (edgesInS5 H s) uV := hval.trans hcard
        dsimp only [uV, wi] at hle1 hsum hd0 hdHW_le
        omega
    have hmem_all := hbvm_in m hm_pos hm_sub hm_24.1 hm_24.2 hmd_le
    have hle_m0 : m ≤ m0 := (List.pairwise_cons.mp (hwm_eq ▸ hw_pw)).1 m hm
    -- Any element x with x.1 <= m0 in a descending list survives dropWhile (·.1 > m0)!
    have hdw : ∀ (ls : List (Nat × Nat)) (p : Nat × Nat),
        p ∈ ls → ¬ (p.1 > m0) → p ∈ ls.dropWhile (fun q => q.1 > m0) := by
      intro ls; induction ls with
      | nil => intro _ h; simp at h
      | cons q qs ih =>
        intro p hp hnot
        simp only [List.dropWhile_cons]
        by_cases hq : q.1 > m0
        · rw [if_pos (by simpa using hq)]
          rcases List.mem_cons.mp hp with rfl | hr
          · exact absurd hq hnot
          · exact ih p hr hnot
        · rw [if_neg (by simpa using hq)]; exact hp
    exact hdw _ (m, popc12 m) hmem_all (by omega)
  -- Check dropWhile preserves Pairwise!
  have hdw_pw : ∀ (ls : List (Nat × Nat)) (p : Nat × Nat → Bool),
      ls.Pairwise (fun a b => a.1 > b.1) → (ls.dropWhile p).Pairwise (fun a b => a.1 > b.1) := by
    intro ls p; induction ls with
    | nil => intro _; simp
    | cons q qs ih =>
      intro hpw; simp only [List.dropWhile_cons]
      split_ifs
      · exact ih (List.pairwise_cons.mp hpw).2
      · exact hpw
  -- Finally apply com_dfsW_sound!
  unfold checkOneM0 at hok
  cases hres : com_dfsW s nw adj5 resInit.1 (edgesOfAdj adj5 s) auts (nw - 1)
      ((buildValidMasks s nw resInit.1 avail0).dropWhile fun p => p.1 > m0)
      (resInit.2.2 - popc12 m0) (com_decNeed s m0 resInit.2.1) [m0] (mkBS ws) with
  | mk ok1 b1 =>
    have hok1 : ok1 = true := by
      change (com_dfsW s nw adj5 resInit.1 (edgesOfAdj adj5 s) auts (nw - 1)
        ((buildValidMasks s nw resInit.1 avail0).dropWhile fun p => p.1 > m0)
        (resInit.2.2 - popc12 m0) (com_decNeed s m0 resInit.2.1) [m0] (mkBS ws)).1 = true at hok
      rw [hres] at hok; exact hok
    subst hok1
    have hneed_tail : ∀ u < s, get4 (com_decNeed s m0 resInit.2.1) u = (tailW.filter fun m => (m &&& (1 <<< u)) != 0).length := by
      intro u hu
      rw [com_decNeed_get4 m0 s resInit.2.1 u (fun v hv => by rw [hneed0 v hv]; omega)]
      rw [hneed0 u hu, hneed_eq u hu, hwm_eq, List.filter_cons]
      by_cases hb : (m0 &&& (1 <<< u)) != 0
      · rw [if_pos ⟨hu, hb⟩, if_pos hb]; simp
      · rw [if_neg (fun h => hb h.2), if_neg hb]
    exact com_dfsW_sound hcrit hm0 hS5 hdeg54 hdegW hw24 hminAut (nw - 1)
      ((buildValidMasks s nw resInit.1 avail0).dropWhile fun p => p.1 > m0)
      (resInit.2.2 - popc12 m0) (com_decNeed s m0 resInit.2.1) [m0] (mkBS ws) b1 tailW
      (by simp [hwm_eq]) (by rw [← hlen, hwm_eq]; simp) (List.pairwise_cons.mp (hwm_eq ▸ hw_pw)).2
      (hdw_pw _ _ hbvm_pw) htail_in
      (by rw [htot_eq, hwm_eq]; simp) hneed_tail hres


-- ============================================================
-- Section 7B Part 2: Raw92 Bridge, Automorphism Minimality, Canonicalization & Main Reduction
-- ============================================================

-- 1. CanonH5 structural validity from t_canon_valid
private lemma canon_valid_spec {cid : Nat} (hcid : cid < 77) :
    let (s, _, _, adj, _) := getCanonH5 cid
    4 ≤ s ∧ s ≤ 10 ∧
    (∀ u < 12, ∀ v < 12, u = v → hasEdge adj u v = false) ∧
    (∀ u < s, ∀ v < s, hasEdge adj u v = hasEdge adj v u) ∧
    (∀ u < 12, ∀ v < 12, (s ≤ u ∨ s ≤ v) → hasEdge adj u v = false) := by
  have hgo : ∀ k : Nat, checkCanonValid.go k = true →
      ∀ c < k, let (s, _, _, adj, _) := getCanonH5 c
        4 ≤ s ∧ s ≤ 10 ∧ ccv_goU s adj 12 = true := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro h c hc
      simp only [checkCanonValid.go, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hcm : c = m
      · subst hcm; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
      · exact ih h.2 c (by omega)
  set t := getCanonH5 cid
  have ⟨hs4, hs10, hU12⟩ : 4 ≤ t.1 ∧ t.1 ≤ 10 ∧ ccv_goU t.1 t.2.2.2.1 12 = true := hgo 77 t_canon_valid cid hcid
  have hgoV : ∀ (u k : Nat), ccv_goV t.1 t.2.2.2.1 u (get12 t.2.2.2.1 u) k = true →
      ∀ v < k, (v = u → hasEdge t.2.2.2.1 u v = false) ∧
        (v ≠ u → v < t.1 → hasEdge t.2.2.2.1 u v = hasEdge t.2.2.2.1 v u) ∧
        (v ≠ u → t.1 ≤ v → hasEdge t.2.2.2.1 u v = false) := by
    intro u k; induction k with
    | zero => intro _ _ h; omega
    | succ j ih =>
      intro h v hv
      simp only [ccv_goV, Bool.and_eq_true] at h
      by_cases hvj : v = j
      · subst hvj
        have h1 := h.1
        refine ⟨fun heq => ?_, fun hne hlt => ?_, fun hne hge => ?_⟩
        · simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1; unfold hasEdge; rw [heq]; exact h1
        · rw [if_neg (by simp [hne]), if_pos (by simpa using hlt)] at h1; simpa [hasEdge] using h1
        · rw [if_neg (by simp [hne]), if_neg (by simp; omega)] at h1; simpa [hasEdge] using h1
      · exact ih h.2 v (by omega)
  have hgoU : ∀ k : Nat, ccv_goU t.1 t.2.2.2.1 k = true →
      ∀ u < k, (u < t.1 → ccv_goV t.1 t.2.2.2.1 u (get12 t.2.2.2.1 u) 12 = true) ∧
        (t.1 ≤ u → get12 t.2.2.2.1 u = 0) := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ i ih =>
      intro h u hu
      simp only [ccv_goU, Bool.and_eq_true] at h
      by_cases hui : u = i
      · subst hui
        have h1 := h.1
        refine ⟨fun hlt => by rwa [if_pos (by simpa using hlt)] at h1,
                fun hge => by rw [if_neg (by simp; omega)] at h1; simpa using h1⟩
      · exact ih h.2 u (by omega)
  have hU := hgoU 12 hU12
  change 4 ≤ t.1 ∧ t.1 ≤ 10 ∧
    (∀ u < 12, ∀ v < 12, u = v → hasEdge t.2.2.2.1 u v = false) ∧
    (∀ u < t.1, ∀ v < t.1, hasEdge t.2.2.2.1 u v = hasEdge t.2.2.2.1 v u) ∧
    (∀ u < 12, ∀ v < 12, (t.1 ≤ u ∨ t.1 ≤ v) → hasEdge t.2.2.2.1 u v = false)
  refine ⟨hs4, hs10, fun u hu v hv heq => ?_, fun u hu v hv => ?_, fun u hu v hv hge => ?_⟩
  · subst heq
    by_cases hus : u < t.1
    · exact (hgoV u 12 ((hU u hu).1 hus) u hu).1 rfl
    · have hz := (hU u hu).2 (by omega)
      unfold hasEdge; rw [hz]; simp
  · by_cases huv : u = v
    · subst huv; rfl
    · exact (hgoV u 12 ((hU u (lt_of_lt_of_le hu (hs10.trans (by decide : 10 ≤ 12)))).1 hu) v (lt_of_lt_of_le hv (hs10.trans (by decide : 10 ≤ 12)))).2.1 (Ne.symm huv) hv
  · rcases hge with hus | hvs
    · have hz := (hU u hu).2 hus; unfold hasEdge; rw [hz]; simp
    · by_cases hus : u < t.1
      · exact (hgoV u 12 ((hU u hu).1 hus) v hv).2.2 (by omega) hvs
      · have hz := (hU u hu).2 (by omega); unfold hasEdge; rw [hz]; simp

-- 2. Soundness of checkIsoS (for any s <= 12)
private lemma checkIsoS_sound {s adj1 adj2 p48 : Nat} (hs : s ≤ 12)
    (hok : checkIsoS s adj1 adj2 p48 = true) :
    (∀ u < s, get4 p48 u < s) ∧
    ∃ τ : Equiv.Perm (Fin s), (∀ u : Fin s, (τ u).val = get4 p48 u.val) ∧
      ∀ u v : Fin s, v.val < u.val → hasEdge adj1 u.val v.val = hasEdge adj2 (τ u).val (τ v).val := by
  unfold checkIsoS at hok
  by_cases hbij : checkIsoS.chkBij s p48 s 0 = true
  · rw [hbij] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hchk : ∀ k seen : Nat, checkIsoS.chkBij s p48 k seen = true →
        (∀ u < k, get4 p48 u < s) ∧
        (∀ y < s, seen.testBit y = true ∨ ∃ u < k, get4 p48 u = y) := by
      intro k; induction k with
      | zero =>
        intro seen hs0
        simp only [checkIsoS.chkBij, beq_iff_eq] at hs0
        refine ⟨fun _ h => by omega, fun y hy => Or.inl ?_⟩
        rw [hs0, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hy]
      | succ m ih =>
        intro seen hs0
        simp only [checkIsoS.chkBij] at hs0
        by_cases hge : get4 p48 m ≥ s
        · rw [if_pos (by simpa using hge)] at hs0; exact absurd hs0 (by decide)
        · rw [if_neg (by simpa using hge)] at hs0
          have ⟨h1, h2⟩ := ih (seen ||| (1 <<< get4 p48 m)) hs0
          refine ⟨fun u hu => if hum : u = m then by subst hum; omega else h1 u (by omega), fun y hy => ?_⟩
          rcases h2 y hy with htb | ⟨u, hu, heq⟩
          · rw [Nat.testBit_or, Nat.testBit_shiftLeft] at htb
            rcases Bool.or_eq_true_iff.mp htb with hs' | hb
            · exact Or.inl hs'
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
              have hsub : y - get4 p48 m = 0 := by
                cases hd : y - get4 p48 m with | zero => rfl | succ d => rw [hd] at hb; simp [Nat.testBit_succ] at hb
              exact Or.inr ⟨m, Nat.lt_succ_self m, by omega⟩
          · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, heq⟩
    have ⟨hlt, hsurj⟩ := hchk s 0 hbij
    let f : Fin s → Fin s := fun u => ⟨get4 p48 u.val, hlt u.val u.isLt⟩
    have hf_surj : Function.Surjective f := fun y => by
      rcases hsurj y.val y.isLt with hz | ⟨u, hu, heq⟩
      · rw [Nat.zero_testBit] at hz; exact absurd hz (by decide)
      · exact ⟨⟨u, hu⟩, Fin.ext heq⟩
    let τ : Equiv.Perm (Fin s) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
    have hgoV : ∀ (u k : Nat), checkIsoS_goV p48 (get12 adj1 u) (get12 adj2 (get4 p48 u)) k = true →
        ∀ v < k, hasEdge adj1 u v = hasEdge adj2 (get4 p48 u) (get4 p48 v) := by
      intro u k; induction k with
      | zero => intro _ _ h; omega
      | succ j ih =>
        intro h v hv; simp only [checkIsoS_goV, Bool.and_eq_true, beq_iff_eq] at h
        by_cases hvj : v = j
        · subst hvj; exact h.1
        · exact ih h.2 v (by omega)
    have hgoU : ∀ k : Nat, checkIsoS.goU adj1 adj2 p48 k = true →
        ∀ u < k, ∀ v < u, hasEdge adj1 u v = hasEdge adj2 (get4 p48 u) (get4 p48 v) := by
      intro k; induction k with
      | zero => intro _ _ h; omega
      | succ i ih =>
        intro h u hu v hv; simp only [checkIsoS.goU, Bool.and_eq_true] at h
        by_cases hui : u = i
        · subst hui; exact hgoV u u h.1 v hv
        · exact ih h.2 u (by omega) v hv
    exact ⟨hlt, τ, fun _ => rfl, fun u v hlt' => hgoU s hok u.val u.isLt v.val hlt'⟩
  · simp [hbij] at hok

-- 3. Soundness of adjOfRows!
private lemma adjOfRows_spec (a b : Nat) (hab : a + b ≤ 12) (rows : List Nat) (hlen : rows.length = a) :
    ∀ u v : V, hasEdge (adjOfRows a b rows) u.val v.val = true ↔
      (u.val < a ∧ a ≤ v.val ∧ v.val < a + b ∧ (((rows.getD u.val 0) &&& (1 <<< (v.val - a))) != 0) = true) ∨
      (v.val < a ∧ a ≤ u.val ∧ u.val < a + b ∧ (((rows.getD v.val 0) &&& (1 <<< (u.val - a))) != 0) = true) := by
  have hgoC : ∀ (i m k a0 : Nat), i < a → k ≤ b →
      ∀ u v : V, hasEdge (adjOfRows_goC a i m k a0) u.val v.val = true ↔
        hasEdge a0 u.val v.val = true ∨
        (u.val = i ∧ a ≤ v.val ∧ v.val < a + k ∧ ((m &&& (1 <<< (v.val - a))) != 0) = true) ∨
        (v.val = i ∧ a ≤ u.val ∧ u.val < a + k ∧ ((m &&& (1 <<< (u.val - a))) != 0) = true) := by
    intro i m k; induction k with
    | zero => intro a0 _ _ u v; simp [adjOfRows_goC]; omega
    | succ j ih =>
      intro a0 hi hj u v; simp only [adjOfRows_goC]
      by_cases hbit : (m &&& (1 <<< j)) != 0
      · rw [if_pos hbit, ih _ hi (by omega) u v, hasEdge_or12 (by omega) (by omega) u.isLt v.isLt]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro (((h0 | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv1, hv2, hbv⟩ | ⟨hv, hu1, hu2, hbu⟩)
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨hu, by omega, by omega, by rwa [show v.val - a = j by omega]⟩)
          · exact Or.inr (Or.inr ⟨hv, by omega, by omega, by rwa [show u.val - a = j by omega]⟩)
          · exact Or.inr (Or.inl ⟨hu, hv1, by omega, hbv⟩)
          · exact Or.inr (Or.inr ⟨hv, hu1, by omega, hbu⟩)
        · rintro (h0 | ⟨hu, hv1, hv2, hbv⟩ | ⟨hv, hu1, hu2, hbu⟩)
          · exact Or.inl (Or.inl (Or.inl h0))
          · by_cases hvj : v.val = a + j
            · exact Or.inl (Or.inl (Or.inr ⟨hu, hvj⟩))
            · exact Or.inr (Or.inl ⟨hu, hv1, by omega, hbv⟩)
          · by_cases huj : u.val = a + j
            · exact Or.inl (Or.inr ⟨huj, hv⟩)
            · exact Or.inr (Or.inr ⟨hv, hu1, by omega, hbu⟩)
      · rw [if_neg hbit, ih a0 hi (by omega) u v]
        constructor
        · rintro (h0 | ⟨hu, hv1, hv2, hbv⟩ | ⟨hv, hu1, hu2, hbu⟩)
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨hu, hv1, by omega, hbv⟩)
          · exact Or.inr (Or.inr ⟨hv, hu1, by omega, hbu⟩)
        · rintro (h0 | ⟨hu, hv1, hv2, hbv⟩ | ⟨hv, hu1, hu2, hbu⟩)
          · exact Or.inl h0
          · have hne : v.val ≠ a + j := fun h => hbit (by rwa [show v.val - a = j by omega] at hbv)
            exact Or.inr (Or.inl ⟨hu, hv1, by omega, hbv⟩)
          · have hne : u.val ≠ a + j := fun h => hbit (by rwa [show u.val - a = j by omega] at hbu)
            exact Or.inr (Or.inr ⟨hv, hu1, by omega, hbu⟩)
  have hgoR : ∀ (rs : List Nat) (i0 acc : Nat), i0 + rs.length ≤ a →
      ∀ u v : V, hasEdge (adjOfRows.goR a b i0 rs acc) u.val v.val = true ↔
        hasEdge acc u.val v.val = true ∨
        (i0 ≤ u.val ∧ u.val < i0 + rs.length ∧ a ≤ v.val ∧ v.val < a + b ∧ (((rs.getD (u.val - i0) 0) &&& (1 <<< (v.val - a))) != 0) = true) ∨
        (i0 ≤ v.val ∧ v.val < i0 + rs.length ∧ a ≤ u.val ∧ u.val < a + b ∧ (((rs.getD (v.val - i0) 0) &&& (1 <<< (u.val - a))) != 0) = true) := by
    intro rs; induction rs with
    | nil => intro i0 acc _ u v; simp [adjOfRows.goR]
    | cons m rest ih =>
      intro i0 acc hle u v; simp only [adjOfRows.goR, List.length_cons] at hle ⊢
      rw [ih (i0 + 1) _ (by omega) u v, hgoC i0 m b acc (by omega) le_rfl u v]
      constructor
      · rintro ((h0 | ⟨hu, hv1, hv2, hbv⟩ | ⟨hv, hu1, hu2, hbu⟩) | ⟨hu1, hu2, hv1, hv2, hbv⟩ | ⟨hv1, hv2, hu1, hu2, hbu⟩)
        · exact Or.inl h0
        · refine Or.inr (Or.inl ⟨by omega, by omega, hv1, hv2, ?_⟩); rw [hu, Nat.sub_self]; simpa using hbv
        · refine Or.inr (Or.inr ⟨by omega, by omega, hu1, hu2, ?_⟩); rw [hv, Nat.sub_self]; simpa using hbu
        · refine Or.inr (Or.inl ⟨by omega, by omega, hv1, hv2, ?_⟩)
          have hsub : u.val - i0 = (u.val - (i0 + 1)) + 1 := by omega
          rw [hsub]; simpa using hbv
        · refine Or.inr (Or.inr ⟨by omega, by omega, hu1, hu2, ?_⟩)
          have hsub : v.val - i0 = (v.val - (i0 + 1)) + 1 := by omega
          rw [hsub]; simpa using hbu
      · rintro (h0 | ⟨hu1, hu2, hv1, hv2, hbv⟩ | ⟨hv1, hv2, hu1, hu2, hbu⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hui : u.val = i0
          · rw [hui, Nat.sub_self] at hbv; exact Or.inl (Or.inr (Or.inl ⟨hui, hv1, hv2, by simpa using hbv⟩))
          · have hsub : u.val - i0 = (u.val - (i0 + 1)) + 1 := by omega
            rw [hsub] at hbv; exact Or.inr (Or.inl ⟨by omega, by omega, hv1, hv2, by simpa using hbv⟩)
        · by_cases hvi : v.val = i0
          · rw [hvi, Nat.sub_self] at hbu; exact Or.inl (Or.inr (Or.inr ⟨hvi, hu1, hu2, by simpa using hbu⟩))
          · have hsub : v.val - i0 = (v.val - (i0 + 1)) + 1 := by omega
            rw [hsub] at hbu; exact Or.inr (Or.inr ⟨by omega, by omega, hu1, hu2, by simpa using hbu⟩)
  intro u v
  unfold adjOfRows
  rw [hgoR rows 0 0 (by omega) u v]
  have hz : hasEdge 0 u.val v.val = false := by rw [hasEdge_testBit _ _ _ v.isLt, Nat.zero_testBit]
  simp [hz, hlen]

-- 4. Soundness of checkAllRawCovered (via t_cov92)!
private lemma forRows_sound (f : Nat → List Nat → Bool) :
    ∀ ls : List Nat, forRows f ls = true →
      ∀ m tail, (∃ pref, ls = pref ++ m :: tail) → f m (m :: tail) = true := by
  intro ls; induction ls with
  | nil => intro _ _ _ ⟨pref, h⟩; cases pref <;> simp at h
  | cons x xs ih =>
    intro h m tail ⟨pref, heq⟩
    simp only [forRows, Bool.and_eq_true] at h
    cases pref with
    | nil => simp at heq; rcases heq with ⟨rfl, rfl⟩; exact h.1
    | cons y ys => simp at heq; exact ih h.2 m tail ⟨ys, heq.2⟩

private lemma checkAllRawCovered_sound {s a b nw : Nat} {rows : List Nat}
    (hs4 : 4 ≤ s) (hs10 : s ≤ 10) (hb2 : 2 ≤ b) (h2b : 2 * b ≤ s) (ha : a = s - b)
    (hnw1 : 1 ≤ nw) (hnw_le : nw ≤ 12 - s)
    (hlen : rows.length = a) (hpw : rows.Pairwise (· ≥ ·))
    (hrows : ∀ m ∈ rows, m < 2 ^ b ∧ max 2 (5 - (12 - s)) ≤ popc12 m ∧ popc12 m ≤ 5)
    (hcdeg_lo : ∀ col < b, max 2 (5 - (12 - s)) ≤ (rows.filter fun m => ((m >>> col) &&& 1) == 1).length)
    (hcdeg_hi : ∀ col < b, (rows.filter fun m => ((m >>> col) &&& 1) == 1).length ≤ 5)
    (hcdeg_nw : ∀ col < b, 5 - (rows.filter fun m => ((m >>> col) &&& 1) == 1).length ≤ nw)
    (hcdeg_ord : ∀ col, col + 1 < b →
      (rows.filter fun m => ((m >>> col) &&& 1) == 1).length ≥ (rows.filter fun m => ((m >>> (col + 1)) &&& 1) == 1).length)
    (hneed_lo : 2 * nw ≤ 5 * s - 2 * (rows.map popc12).sum)
    (hneed_hi : 5 * s - 2 * (rows.map popc12).sum ≤ 4 * nw) :
    ∃ cid p48 : Nat, (s, a, b, rows, cid, p48) ∈ raw92Table := by
  let nwMax := 12 - s
  let loD := max 2 (5 - nwMax)
  have hS : ∀ k : Nat, car_loopS k = true → ∀ s' : Nat, 4 ≤ s' → s' < 4 + k →
      car_loopB s' (12 - s') (max 2 (5 - (12 - s'))) (s' / 2) = true := by
    intro k; induction k with
    | zero => intro _ _ h1 h2; omega
    | succ k' ih =>
      intro h s' h1 h2; simp only [car_loopS, Bool.and_eq_true] at h
      by_cases heq : s' = 4 + k'
      · subst heq; exact h.1
      · exact ih h.2 s' h1 (by omega)
  have hB : ∀ j : Nat, car_loopB s nwMax loD j = true → ∀ b' : Nat, 2 ≤ b' → b' < 2 + j → 2 * b' ≤ s →
      car_dfs s (s - b') b' nwMax loD (s - b') ((car_mkValidRows loD (1 <<< b') []).reverse) [] 0 0 = true := by
    intro j; induction j with
    | zero => intro _ _ h1 h2 _; omega
    | succ j' ih =>
      intro h b' h1 h2 h2b'; simp only [car_loopB] at h
      by_cases hgt : 2 * (2 + j') > s
      · rw [if_pos (by simpa using hgt)] at h
        exact ih h b' h1 (by omega) h2b'
      · rw [if_neg (by simpa using hgt)] at h
        simp only [Bool.and_eq_true] at h
        by_cases heq : b' = 2 + j'
        · subst heq; exact h.1
        · exact ih h.2 b' h1 (by omega) h2b'
  have hloopB := hS 7 t_cov92 s hs4 (by omega)
  have hbfs : car_dfs s a b nwMax loD a ((car_mkValidRows loD (1 <<< b) []).reverse) [] 0 0 = true := by
    rw [ha]; exact hB (s / 2) hloopB b hb2 (by omega) h2b
  -- mkValidRows lists all m < 2^b with loD <= popc12 m <= 5 in strictly descending order!
  have hmk : ∀ (k : Nat) (acc : List Nat),
      acc.Pairwise (· < ·) → (∀ x ∈ acc, k ≤ x) →
      (car_mkValidRows loD k acc).Pairwise (· < ·) ∧
      (∀ x ∈ acc, x ∈ car_mkValidRows loD k acc) ∧
      (∀ m < k, loD ≤ popc12 m → popc12 m ≤ 5 → m ∈ car_mkValidRows loD k acc) := by
    intro k; induction k with
    | zero => intro acc hpw _; exact ⟨hpw, fun _ h => h, fun _ h => by omega⟩
    | succ m ih =>
      intro acc hpw hle; simp only [car_mkValidRows]
      by_cases hc : popc12 m ≥ loD ∧ popc12 m ≤ 5
      · have hcond : (decide (popc12 m ≥ loD) && decide (popc12 m ≤ 5)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
        rw [if_pos hcond]
        have hpw' : (m :: acc).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun x hx => by have := hle x hx; omega, hpw⟩
        have ⟨h1, h2, h3⟩ := ih (m :: acc) hpw' (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact le_rfl; have := hle x hr; omega)
        refine ⟨h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), fun x hx hlo hhi => ?_⟩
        by_cases hxm : x = m
        · subst hxm; exact h2 x (List.mem_cons_self ..)
        · exact h3 x (by omega) hlo hhi
      · have hcond : (decide (popc12 m ≥ loD) && decide (popc12 m ≤ 5)) = false := by
          apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hc h
        rw [if_neg (by simp [hcond])]
        have ⟨h1, h2, h3⟩ := ih acc hpw (fun x hx => by have := hle x hx; omega)
        refine ⟨h1, h2, fun x hx hlo hhi => ?_⟩
        have hne : x ≠ m := fun heq => by subst heq; exact hc ⟨hlo, hhi⟩
        exact h3 x (by omega) hlo hhi
  have ⟨hmk_pw, _, hmk_in⟩ := hmk (1 <<< b) [] List.Pairwise.nil (by simp)
  have hv_pw : (car_mkValidRows loD (1 <<< b) []).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]; exact hmk_pw
  have hv_in : ∀ m ∈ rows, m ∈ (car_mkValidRows loD (1 <<< b) []).reverse := fun m hm => by
    rw [List.mem_reverse]
    have hrm := hrows m hm
    exact hmk_in m (by rw [Nat.shiftLeft_eq, one_mul]; exact hrm.1) hrm.2.1 hrm.2.2
  -- updC spec
  have hupdC : ∀ (rem m k cd : Nat),
      (∀ col < k, get4 cd col + ((m >>> col) &&& 1) ≤ 5 ∧ loD ≤ get4 cd col + ((m >>> col) &&& 1) + rem) →
      (car_updC loD rem m k cd).1 = true ∧
      (∀ col < k, get4 (car_updC loD rem m k cd).2 col = get4 cd col + ((m >>> col) &&& 1)) := by
    intro rem m k; induction k with
    | zero => intro cd _; exact ⟨rfl, fun _ h => by omega⟩
    | succ c ih =>
      intro cd hok; simp only [car_updC]
      have hc := hok c (Nat.lt_succ_self c)
      have hnot : (decide (get4 cd c + ((m >>> c) &&& 1) > 5) || decide (get4 cd c + ((m >>> c) &&& 1) + rem < loD)) = false := by
        apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have hlt16 : get4 cd c + ((m >>> c) &&& 1) < 16 := by omega
      have hpres : ∀ (k0 cd0 x : Nat), (∀ col < k0, get4 cd0 col + ((m >>> col) &&& 1) ≤ 5 ∧ loD ≤ get4 cd0 col + ((m >>> col) &&& 1) + rem) →
          k0 ≤ x → get4 (car_updC loD rem m k0 cd0).2 x = get4 cd0 x := by
        intro k0; induction k0 with
        | zero => intro _ _ _ _; rfl
        | succ c0 ihp =>
          intro cd0 x h0 hcx; simp only [car_updC]
          have hc0 := h0 c0 (Nat.lt_succ_self c0)
          have hnot0 : (decide (get4 cd0 c0 + ((m >>> c0) &&& 1) > 5) || decide (get4 cd0 c0 + ((m >>> c0) &&& 1) + rem < loD)) = false := by
            apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
          simp only [hnot0, Bool.false_eq_true, ↓reduceIte]
          have hlt0 : get4 cd0 c0 + ((m >>> c0) &&& 1) < 16 := by omega
          rw [ihp (set4 cd0 c0 _) x (fun col hcol => by
            rw [get4_set4 _ _ _ _ hlt0, if_neg (by omega)]; exact h0 col (Nat.lt_succ_of_lt hcol)) (by omega),
            get4_set4 _ _ _ _ hlt0, if_neg (by omega)]
      have ⟨h1, h2⟩ := ih (set4 cd c (get4 cd c + ((m >>> c) &&& 1))) (fun col hcol => by
        rw [get4_set4 _ _ _ _ hlt16, if_neg (by omega)]; exact hok col (Nat.lt_succ_of_lt hcol))
      refine ⟨h1, fun col hcol => ?_⟩
      by_cases hcc : col = c
      · subst hcc
        rw [hpres col (set4 cd col _) col (fun j hj => by
          rw [get4_set4 _ _ _ _ hlt16, if_neg (by omega)]; exact hok j (Nat.lt_succ_of_lt hj)) le_rfl,
          get4_set4 _ _ _ _ hlt16, if_pos rfl]
      · rw [h2 col (by omega), get4_set4 _ _ _ _ hlt16, if_neg (by omega)]
  -- Walk car_dfs down to rem = 0 along rows!
  have hdfs : ∀ (rem : Nat) (cands revR : List Nat) (cdeg totE : Nat) (tailR : List Nat),
      rows = revR.reverse ++ tailR → tailR.length = rem →
      tailR.Pairwise (· ≥ ·) → cands.Pairwise (· > ·) → (∀ m ∈ tailR, m ∈ cands) →
      totE = (revR.map popc12).sum →
      (∀ col < b, get4 cdeg col = (revR.filter fun m => ((m >>> col) &&& 1) == 1).length) →
      car_dfs s a b nwMax loD rem cands revR cdeg totE = true →
      ∃ cid p48 : Nat, (s, a, b, rows, cid, p48) ∈ raw92Table := by
    intro rem; induction rem with
    | zero =>
      intro cands revR cdeg totE tailR hreq htl _ _ _ htot hcd hok
      have hnil : tailR = [] := List.eq_nil_of_length_eq_zero htl
      subst hnil; simp only [List.append_nil] at hreq
      have hcd_rows : ∀ col < b, get4 cdeg col = (rows.filter fun m => ((m >>> col) &&& 1) == 1).length := fun col hcol => by
        rw [hcd col hcol, hreq, List.filter_reverse, List.length_reverse]
      have htot_rows : totE = (rows.map popc12).sum := by
        rw [htot, hreq, List.map_reverse, List.sum_reverse]
      simp only [car_dfs] at hok
      have hchkC : car_chkC b loD cdeg b = true := by
        have hgo : ∀ k ≤ b, car_chkC b loD cdeg k = true := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ c ih =>
            intro hc; simp only [car_chkC, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨by rw [hcd_rows c (by omega)]; exact hcdeg_lo c (by omega),
                      by rw [hcd_rows c (by omega)]; exact hcdeg_hi c (by omega)⟩, ?_⟩, ih (by omega)⟩
            by_cases hlt : c + 1 < b
            · rw [if_pos hlt]; simp only [decide_eq_true_eq, hcd_rows c (by omega), hcd_rows (c + 1) hlt]; exact hcdeg_ord c hlt
            · rw [if_neg hlt]; trivial
        exact hgo b le_rfl
      rw [hchkC] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hany : car_anyNw b cdeg (5 * s - 2 * totE) nwMax = true := by
        have hchkNw : car_chkNwC cdeg nw b = true := by
          have hgo : ∀ k ≤ b, car_chkNwC cdeg nw k = true := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ c ih =>
              intro hc; simp only [car_chkNwC, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by rw [hcd_rows c (by omega)]; exact hcdeg_nw c (by omega), ih (by omega)⟩
          exact hgo b le_rfl
        have hgo : ∀ k, nw ≤ k → car_anyNw b cdeg (5 * s - 2 * totE) k = true := by
          intro k; induction k with
          | zero => intro h; omega
          | succ k' ih =>
            intro h; simp only [car_anyNw, Bool.or_eq_true]
            by_cases heq : nw = k' + 1
            · left; rw [← heq, htot_rows]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hneed_lo, hneed_hi⟩, hchkNw⟩
            · right; exact ih (by omega)
        exact hgo nwMax hnw_le
      rw [hany] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rw [← hreq] at hok
      rw [List.any_eq_true] at hok
      rcases hok with ⟨⟨s', a', b', r', cid, p48⟩, hmem, hcond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨cid, p48, hmem⟩
    | succ r ih =>
      intro cands revR cdeg totE tailR hreq htl htw_pw hc_pw htw_in htot hcd hok
      cases tailR with
      | nil => simp at htl
      | cons m rest =>
        simp only [List.length_cons, Nat.succ.injEq] at htl
        simp only [car_dfs] at hok
        obtain ⟨pref, tailC, hsplit⟩ := List.append_of_mem (htw_in m (List.mem_cons_self ..))
        have hstep := forRows_sound _ cands hok m tailC ⟨pref, hsplit⟩
        have hcol_ok : ∀ col < b, get4 cdeg col + ((m >>> col) &&& 1) ≤ 5 ∧ loD ≤ get4 cdeg col + ((m >>> col) &&& 1) + r := by
          intro col hcol
          have hbit_eq : ((m >>> col) &&& 1) = if (((m >>> col) &&& 1) == 1) = true then 1 else 0 := by
            have hle1 : (m >>> col) &&& 1 ≤ 1 := Nat.and_le_right
            cases h : (m >>> col) &&& 1 <;> simp_all <;> omega
          have hrows_len : (rows.filter fun x => ((x >>> col) &&& 1) == 1).length =
              get4 cdeg col + ((m >>> col) &&& 1) + (rest.filter fun x => ((x >>> col) &&& 1) == 1).length := by
            rw [hcd col hcol, hreq, List.filter_append, List.length_append, List.filter_reverse, List.length_reverse, List.filter_cons]
            by_cases hb : (((m >>> col) &&& 1) == 1) = true
            · rw [if_pos hb, hbit_eq, if_pos hb]; simp; omega
            · rw [if_neg hb, hbit_eq, if_neg hb]; simp
          have hrest_le : (rest.filter fun x => ((x >>> col) &&& 1) == 1).length ≤ r :=
            (List.length_filter_le _ _).trans (by omega)
          have hlo := hcdeg_lo col hcol; have hhi := hcdeg_hi col hcol
          omega
        have ⟨hokC, hcd'⟩ := hupdC r m b cdeg hcol_ok
        set resU := car_updC loD r m b cdeg
        change (if !resU.1 then true else _) = true at hstep
        rw [hokC] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have htail_pw : (m :: tailC).Pairwise (· > ·) := by rw [hsplit] at hc_pw; exact (List.pairwise_append.mp hc_pw).2.1
        have hrest_in : ∀ x ∈ rest, x ∈ m :: tailC := fun x hx => by
          have hle_m : m ≥ x := (List.pairwise_cons.mp htw_pw).1 x hx
          have hx_in : x ∈ pref ++ m :: tailC := hsplit ▸ htw_in x (List.mem_cons_of_mem _ hx)
          rcases List.mem_append.mp hx_in with hp | ht
          · rw [hsplit] at hc_pw
            have hgt : x > m := (List.pairwise_append.mp hc_pw).2.2 x hp m (List.mem_cons_self ..)
            omega
          · exact ht
        refine ih (m :: tailC) (m :: revR) resU.2 (totE + popc12 m) rest ?_ htl
          (List.pairwise_cons.mp htw_pw).2 htail_pw hrest_in (by simp [htot, Nat.add_comm]) ?_ hstep
        · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; exact hreq
        · intro col hcol
          rw [hcd' col hcol, hcd col hcol, List.filter_cons]
          have hle1 : (m >>> col) &&& 1 ≤ 1 := Nat.and_le_right
          cases h : (m >>> col) &&& 1
          · simp
          · rename_i k; have hk0 : k = 0 := by omega
            subst hk0; simp
  exact hdfs a ((car_mkValidRows loD (1 <<< b) []).reverse) [] 0 0 rows (by simp) hlen hpw hv_pw hv_in rfl (fun _ _ => by simp [get4]) hbfs

-- 5. encodeMasks, lexLt, sortDesc, applyAutMask bridge!
private def encodeMasks (ms : List Nat) : Nat :=
  ms.foldl (fun acc m => acc * 1024 + m) 0

private lemma foldl_encode_mono :
    ∀ (xs ys : List Nat) (a b : Nat),
      xs.length = ys.length → (∀ x ∈ xs, x < 1024) → (∀ y ∈ ys, y < 1024) → a < b →
      xs.foldl (fun acc m => acc * 1024 + m) a < ys.foldl (fun acc m => acc * 1024 + m) b := by
  intro xs; induction xs with
  | nil => intro ys a b hlen _ _ hab; cases ys with | nil => exact hab | cons _ _ => simp at hlen
  | cons x xr ih =>
    intro ys a b hlen hxs hys hab
    cases ys with
    | nil => simp at hlen
    | cons y yr =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.foldl_cons]
      have hx := hxs x (List.mem_cons_self ..)
      exact ih yr (a * 1024 + x) (b * 1024 + y) hlen (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (by omega)

private lemma lexLt_encodeMasks :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ x ∈ xs, x < 1024) → (∀ y ∈ ys, y < 1024) →
      lexLt xs ys = true → encodeMasks xs < encodeMasks ys := by
  have hgen : ∀ (xs ys : List Nat) (a : Nat), xs.length = ys.length →
      (∀ x ∈ xs, x < 1024) → (∀ y ∈ ys, y < 1024) →
      lexLt xs ys = true →
      xs.foldl (fun acc m => acc * 1024 + m) a < ys.foldl (fun acc m => acc * 1024 + m) a := by
    intro xs; induction xs with
    | nil => intro ys _ _ _ _ h; simp [lexLt] at h
    | cons x xr ih =>
      intro ys a hlen hxs hys hlt
      cases ys with
      | nil => simp at hlen
      | cons y yr =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [lexLt] at hlt
        simp only [List.foldl_cons]
        by_cases h1 : x < y
        · exact foldl_encode_mono xr yr (a * 1024 + x) (a * 1024 + y) hlen
            (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (by omega)
        · rw [if_neg h1] at hlt
          by_cases h2 : x > y
          · rw [if_pos h2] at hlt; exact absurd hlt (by decide)
          · rw [if_neg h2] at hlt
            have hxy : x = y := by omega
            subst hxy
            exact ih yr (a * 1024 + x) hlen (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
              (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hlt
  intro xs ys hlen hxs hys hlt; exact hgen xs ys 0 hlen hxs hys hlt

private lemma insertDesc_perm (x : Nat) : ∀ xs : List Nat, (insertDesc x xs).Perm (x :: xs) := by
  intro xs; induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortDesc_perm : ∀ xs : List Nat, (sortDesc xs).Perm xs := by
  intro xs; induction xs with
  | nil => simp [sortDesc]
  | cons x rest ih => exact (insertDesc_perm x (sortDesc rest)).trans (List.Perm.cons x ih)

private lemma insertDesc_pairwise (x : Nat) : ∀ xs : List Nat, xs.Pairwise (· ≥ ·) → (insertDesc x xs).Pairwise (· ≥ ·) := by
  intro xs; induction xs with
  | nil => intro _; simp [insertDesc]
  | cons y ys ih =>
    intro hpw; simp only [insertDesc]
    have hcons := List.pairwise_cons.mp hpw
    by_cases hge : x ≥ y
    · rw [if_pos hge]
      exact List.pairwise_cons.mpr ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hge; exact le_trans (hcons.1 z hr) hge, hpw⟩
    · rw [if_neg hge]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hcons.2⟩
      have hmem := (insertDesc_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hr
      · omega
      · exact hcons.1 z hr

private lemma sortDesc_pairwise : ∀ xs : List Nat, (sortDesc xs).Pairwise (· ≥ ·) := by
  intro xs; induction xs with
  | nil => simp [sortDesc]
  | cons x rest ih => exact insertDesc_pairwise x (sortDesc rest) ih

private lemma eq_of_perm_pairwise_ge : ∀ xs ys : List Nat, xs.Perm ys → xs.Pairwise (· ≥ ·) → ys.Pairwise (· ≥ ·) → xs = ys := by
  intro xs; induction xs with
  | nil => intro ys hp _ _; exact (List.perm_nil.mp hp.symm).symm
  | cons x xr ih =>
    intro ys hp hpx hpy
    cases ys with
    | nil => exact absurd (List.perm_nil.mp hp) (by simp)
    | cons y yr =>
      have hx_in : x ∈ y :: yr := hp.mem_iff.mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xr := hp.symm.mem_iff.mp (List.mem_cons_self ..)
      have hle1 : y ≥ x := by rcases List.mem_cons.mp hx_in with rfl | hr; exact le_rfl; exact (List.pairwise_cons.mp hpy).1 x hr
      have hle2 : x ≥ y := by rcases List.mem_cons.mp hy_in with rfl | hr; exact le_rfl; exact (List.pairwise_cons.mp hpx).1 y hr
      have hxy : x = y := by omega
      subst hxy
      exact congrArg (x :: ·) (ih yr ((List.perm_cons x).mp hp) (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2)

private lemma sortDesc_eq_of_perm {xs ys : List Nat} (hp : xs.Perm ys) : sortDesc xs = sortDesc ys :=
  eq_of_perm_pairwise_ge _ _ ((sortDesc_perm xs).trans (hp.trans (sortDesc_perm ys).symm))
    (sortDesc_pairwise xs) (sortDesc_pairwise ys)

private lemma applyAutMask_spec {s p m : Nat} {τ : Equiv.Perm (Fin s)}
    (hs10 : s ≤ 10) (hτ : ∀ u : Fin s, (τ u).val = get4 p u.val)
    (hm : ∀ u : Nat, ((m &&& (1 <<< u)) != 0) = true → u < s) :
    applyAutMask s p m < 1024 ∧
    ∀ v : Nat, ((applyAutMask s p m &&& (1 <<< v)) != 0) = true ↔
      ∃ u : Fin s, (τ u).val = v ∧ ((m &&& (1 <<< u.val)) != 0) = true := by
  have hgo : ∀ k acc : Nat, k ≤ s → acc < 1024 →
      applyAutMask.go p m k acc < 1024 ∧
      ∀ v : Nat, ((applyAutMask.go p m k acc &&& (1 <<< v)) != 0) = true ↔
        ((acc &&& (1 <<< v)) != 0) = true ∨ ∃ u : Fin s, u.val < k ∧ (τ u).val = v ∧ ((m &&& (1 <<< u.val)) != 0) = true := by
    intro k; induction k with
    | zero => intro acc _ hacc; exact ⟨hacc, fun v => ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨_, hlt, _⟩ => by omega)⟩⟩
    | succ u ih =>
      intro acc hu hacc; simp only [applyAutMask.go]
      have hu_lt : u < s := by omega
      by_cases hb : (m &&& (1 <<< u)) != 0
      · rw [if_pos hb]
        have hpu : get4 p u < s := by rw [← hτ ⟨u, hu_lt⟩]; exact (τ ⟨u, hu_lt⟩).isLt
        have hsh : (1 <<< get4 p u) < 2 ^ 10 := by
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
        have ⟨h1, h2⟩ := ih (acc ||| (1 <<< get4 p u)) (by omega) (Nat.or_lt_two_pow hacc hsh)
        refine ⟨h1, fun v => ?_⟩
        rw [h2 v, testBit_and_shift_one, Nat.testBit_or, Nat.testBit_shiftLeft, ← testBit_and_shift_one, Bool.or_eq_true]
        constructor
        · rintro ((ha | hsh_v) | ⟨x, hx, hτx, hbx⟩)
          · exact Or.inl ha
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_v
            have hsub : v - get4 p u = 0 := by cases hd : v - get4 p u with | zero => rfl | succ d => rw [hd] at hsh_v; simp [Nat.testBit_succ] at hsh_v
            exact Or.inr ⟨⟨u, hu_lt⟩, Nat.lt_succ_self u, by rw [hτ ⟨u, hu_lt⟩]; dsimp only; have := hsh_v.1; omega, hb⟩
          · exact Or.inr ⟨x, Nat.lt_succ_of_lt hx, hτx, hbx⟩
        · rintro (ha | ⟨x, hx, hτx, hbx⟩)
          · exact Or.inl (Or.inl ha)
          · by_cases hxu : x.val = u
            · have hxv : v = get4 p u := by rw [← hτx, ← hτ ⟨u, hu_lt⟩]; exact congrArg (fun z : Fin s => z.val) (congrArg τ (Fin.ext hxu))
              subst hxv; exact Or.inl (Or.inr (by simp))
            · exact Or.inr ⟨x, by omega, hτx, hbx⟩
      · rw [if_neg hb]
        have ⟨h1, h2⟩ := ih acc (by omega) hacc
        refine ⟨h1, fun v => ?_⟩
        rw [h2 v]
        constructor
        · rintro (ha | ⟨x, hx, hτx, hbx⟩); exact Or.inl ha; exact Or.inr ⟨x, Nat.lt_succ_of_lt hx, hτx, hbx⟩
        · rintro (ha | ⟨x, hx, hτx, hbx⟩)
          · exact Or.inl ha
          · have hne : x.val ≠ u := fun h => hb (h ▸ hbx)
            exact Or.inr ⟨x, by omega, hτx, hbx⟩
  have ⟨h1, h2⟩ := hgo s 0 le_rfl (by omega)
  refine ⟨h1, fun v => ?_⟩
  unfold applyAutMask; rw [h2 v]; simp only [Nat.zero_and, bne_self_eq_false, Bool.false_eq_true, false_or]
  exact ⟨fun ⟨u, _, hτu, hb⟩ => ⟨u, hτu, hb⟩, fun ⟨u, hτu, hb⟩ => ⟨u, u.isLt, hτu, hb⟩⟩

-- 6. VAL corollary: every non-isolated vertex in a 5-critical graph has >= 2 neighbors of degree 5!
private lemma deg_S5_ge_two {H : S} (hcrit : FiveCritical H) {v : V} (hv : 0 < PairDegree H v) :
    2 ≤ ((nb H v).filter fun w => PairDegree H w = 5).card := by
  rw [deg_eq_card_nb hcrit.1 v] at hv
  obtain ⟨x, hx⟩ := card_pos.mp hv
  have hxv : ({v, x} : B) ∈ H := (mem_filter.mp hx).2
  have hval := vizing_adjacency_lemma hcrit hxv
  have hle5 := hcrit.2.1 x
  by_cases hx5 : PairDegree H x = 5
  · have h1 : 1 ≤ ((nb H v).filter fun w => w ≠ x ∧ PairDegree H w = 5).card := by omega
    obtain ⟨y, hy⟩ := card_pos.mp h1
    rcases mem_filter.mp hy with ⟨hy_nb, hne, hy5⟩
    have hsub : ({x, y} : Finset V) ⊆ (nb H v).filter fun w => PairDegree H w = 5 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hx, hx5⟩
      · exact mem_filter.mpr ⟨hy_nb, hy5⟩
    have hc := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hc; exact hc
  · have hsub : ((nb H v).filter fun w => w ≠ x ∧ PairDegree H w = 5) ⊆ (nb H v).filter fun w => PairDegree H w = 5 :=
      fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.2⟩
    have hc := card_le_card hsub; omega

-- 7. Generic descending insertion sort by a Nat key (for ordering B0 and A0 and W!)
private def insertByKey {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≥ key y then x :: y :: ys else y :: insertByKey key x ys

private def sortByKey {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

private lemma insertByKey_perm {α : Type} (key : α → Nat) (x : α) :
    ∀ xs : List α, (insertByKey key x xs).Perm (x :: xs) := by
  intro xs; induction xs with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    simp only [insertByKey]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortByKey_perm {α : Type} (key : α → Nat) : ∀ xs : List α, (sortByKey key xs).Perm xs := by
  intro xs; induction xs with
  | nil => simp [sortByKey]
  | cons x rest ih => exact (insertByKey_perm key x (sortByKey key rest)).trans (List.Perm.cons x ih)

private lemma insertByKey_pairwise {α : Type} (key : α → Nat) (x : α) :
    ∀ xs : List α, xs.Pairwise (fun a b => key a ≥ key b) → (insertByKey key x xs).Pairwise (fun a b => key a ≥ key b) := by
  intro xs; induction xs with
  | nil => intro _; simp [insertByKey]
  | cons y ys ih =>
    intro hpw; simp only [insertByKey]
    have hcons := List.pairwise_cons.mp hpw
    by_cases hge : key x ≥ key y
    · rw [if_pos hge]
      exact List.pairwise_cons.mpr ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl | hr; exact hge; exact le_trans (hcons.1 z hr) hge, hpw⟩
    · rw [if_neg hge]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hcons.2⟩
      have hmem := (insertByKey_perm key x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hr
      · omega
      · exact hcons.1 z hr

private lemma sortByKey_pairwise {α : Type} (key : α → Nat) :
    ∀ xs : List α, (sortByKey key xs).Pairwise (fun a b => key a ≥ key b) := by
  intro xs; induction xs with
  | nil => simp [sortByKey]
  | cons x rest ih => exact insertByKey_pairwise key x (sortByKey key rest) ih

-- 8. CidCovered predicate and checkCidEmpty soundness!
private def CidCovered (cid : Nat) : Prop :=
  let (s, _, _, adj5, auts) := getCanonH5 cid
  let (deg54, need0, tot0) := com_initDeg adj5 s 0 0 0
  let avail0 := com_calcAvail0 need0 s 0
  ∀ nw : Nat, 1 ≤ nw → s + nw ≤ 12 → 2 * nw ≤ tot0 → tot0 ≤ 4 * nw →
    (∀ u < s, get4 need0 u ≤ nw) →
    ∀ m0 : Nat, (m0, popc12 m0) ∈ buildValidMasks s nw deg54 avail0 →
      2 * (nw - 1) ≤ tot0 - popc12 m0 → tot0 - popc12 m0 ≤ 4 * (nw - 1) →
      (∀ u < s, get4 (com_decNeed s m0 need0) u ≤ nw - 1) →
      ∃ ws : List Nat, checkOneM0 s nw adj5 m0 auts ws = true

private lemma cidCovered_of_forall (cid : Nat) (nonemptyKeys : List (Nat × Nat))
    (h1 : ∀ p ∈ nonemptyKeys, ∃ ws : List Nat,
      let (s, _, _, adj5, auts) := getCanonH5 cid
      checkOneM0 s p.1 adj5 p.2 auts ws = true)
    (h2 : checkCidEmpty cid nonemptyKeys = true) :
    CidCovered cid := by
  unfold CidCovered
  unfold checkCidEmpty at h2
  generalize ht : getCanonH5 cid = t at h1 h2 ⊢
  rcases t with ⟨s, aC, bC, adj5, auts⟩
  dsimp only at h1 h2 ⊢
  generalize hinit : com_initDeg adj5 s 0 0 0 = init at h2 ⊢
  rcases init with ⟨deg54, need0, tot0⟩
  dsimp only at h2 ⊢
  set avail0 := com_calcAvail0 need0 s 0
  intro nw hnw1 hsnw htot_lo htot_hi hneed_nw m0 hm0 hrem_lo hrem_hi hdec_nw
  have hgo : ∀ k : Nat, checkCidEmpty.goNw nonemptyKeys s adj5 auts deg54 need0 tot0 avail0 k = true →
      ∀ n : Nat, 1 ≤ n → n ≤ k →
        (2 * n ≤ tot0 ∧ tot0 ≤ 4 * n ∧ (∀ u < s, get4 need0 u ≤ n)) →
        ∀ m pc, (m, pc) ∈ buildValidMasks s n deg54 avail0 →
          (2 * (n - 1) ≤ tot0 - pc ∧ tot0 - pc ≤ 4 * (n - 1) ∧ (∀ u < s, get4 (com_decNeed s m need0) u ≤ n - 1)) →
          (nonemptyKeys.any (fun p => p.1 == n && p.2 == m) = true ∨ checkOneM0 s n adj5 m auts [] = true) := by
    intro k; induction k with
    | zero => intro _ _ h1' h2'; omega
    | succ k' ih =>
      intro hok n hn1 hnk hnt m pc hm hrem
      simp only [checkCidEmpty.goNw, Bool.and_eq_true] at hok
      by_cases hneq : n = k' + 1
      · subst hneq
        have hcond1 : (decide (2 * (k' + 1) ≤ tot0) = true ∧ decide (tot0 ≤ 4 * (k' + 1)) = true) ∧
            ((List.range s).all fun u => decide (get4 need0 u ≤ k' + 1)) = true := by
          simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range]
          exact ⟨⟨hnt.1, hnt.2.1⟩, fun u hu => hnt.2.2 u hu⟩
        have h1' := hok.1
        rw [if_pos hcond1] at h1'
        have hm' := List.all_eq_true.mp h1' (m, pc) hm
        dsimp only at hm'
        have hcond2 : (decide (2 * k' ≤ tot0 - pc) = true ∧ decide (tot0 - pc ≤ 4 * k') = true) ∧
            ((List.range s).all fun u => decide (get4 (com_decNeed s m need0) u ≤ k')) = true := by
          simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range]
          exact ⟨⟨by simpa using hrem.1, by simpa using hrem.2.1⟩, fun u hu => by simpa using hrem.2.2 u hu⟩
        rw [if_pos hcond2] at hm'
        by_cases hany : nonemptyKeys.any (fun p => p.1 == k' + 1 && p.2 == m) = true
        · exact Or.inl hany
        · rw [if_neg hany] at hm'; exact Or.inr hm'
      · exact ih hok.2 n hn1 (by omega) hnt m pc hm hrem
  have hsnw' : s + nw ≤ 12 := hsnw
  rcases hgo (12 - s) h2 nw hnw1 (by omega) ⟨htot_lo, htot_hi, hneed_nw⟩ m0 (popc12 m0) hm0 ⟨hrem_lo, hrem_hi, hdec_nw⟩ with hany | hemp
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨⟨nw', m0'⟩, hmem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, rfl⟩
    exact h1 (nw', m0') hmem
  · exact ⟨[], hemp⟩

-- 9. Helper: relabeling a graph H by a permutation σ : Equiv.Perm V preserves FiveCritical!
private def relabelGraph (σ : Equiv.Perm V) (H : S) : S :=
  H.image fun e => e.image σ

private lemma mem_relabelGraph {σ : Equiv.Perm V} {H : S} {u v : V} :
    ({u, v} : B) ∈ relabelGraph σ H ↔ ({σ.symm u, σ.symm v} : B) ∈ H := by
  unfold relabelGraph
  simp only [mem_image]
  constructor
  · rintro ⟨e, heH, hEq⟩
    have he_eq : e = {σ.symm u, σ.symm v} := by
      ext x; constructor
      · intro hx
        have : σ x ∈ ({u, v} : B) := hEq ▸ mem_image_of_mem σ hx
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with h1 | h2
        · left; exact σ.injective (by simpa using h1)
        · right; exact σ.injective (by simpa using h2)
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        have hmem : σ x ∈ e.image σ := by
          rw [hEq]; rcases hx with rfl | rfl <;> simp
        rcases mem_image.mp hmem with ⟨y, hy, hyx⟩
        exact (σ.injective hyx) ▸ hy
    exact he_eq ▸ heH
  · intro heH
    refine ⟨{σ.symm u, σ.symm v}, heH, ?_⟩
    ext x; simp [mem_image]

private lemma fiveCritical_relabel {σ : Equiv.Perm V} {H : S} (hcrit : FiveCritical H) :
    FiveCritical (relabelGraph σ H) := by
  have hcol_iff : ∀ G : S, FiveEdgeColorable (relabelGraph σ G) ↔ FiveEdgeColorable G := fun G => by
    constructor
    · rintro ⟨col, hcol⟩
      refine ⟨fun e => col (e.image σ), fun e1 h1 e2 h2 hne ⟨x, hx⟩ => ?_⟩
      apply hcol (e1.image σ) (mem_image_of_mem _ h1) (e2.image σ) (mem_image_of_mem _ h2)
      · intro hEq; apply hne; ext y
        have hiff : σ y ∈ e1.image σ ↔ σ y ∈ e2.image σ := by rw [hEq]
        simp only [mem_image] at hiff
        exact ⟨fun hy => by obtain ⟨z, hz, hzy⟩ := hiff.mp ⟨y, hy, rfl⟩; exact (σ.injective hzy) ▸ hz,
               fun hy => by obtain ⟨z, hz, hzy⟩ := hiff.mpr ⟨y, hy, rfl⟩; exact (σ.injective hzy) ▸ hz⟩
      · exact ⟨σ x, mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1, mem_image_of_mem _ (mem_inter.mp hx).2⟩⟩
    · rintro ⟨col, hcol⟩
      refine ⟨fun e => col (e.image σ.symm), fun e1 h1 e2 h2 hne ⟨x, hx⟩ => ?_⟩
      rcases mem_image.mp h1 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp h2 with ⟨a2, ha2, rfl⟩
      have hback : ∀ a : B, (a.image σ).image σ.symm = a := fun a => by ext y; simp [mem_image]
      dsimp only; rw [hback a1, hback a2]
      apply hcol a1 ha1 a2 ha2 (fun h => hne (h ▸ rfl))
      obtain ⟨y1, hy1, h1x⟩ := mem_image.mp (mem_inter.mp hx).1
      obtain ⟨y2, hy2, h2x⟩ := mem_image.mp (mem_inter.mp hx).2
      have : y1 = y2 := σ.injective (h1x.trans h2x.symm)
      exact ⟨y1, mem_inter.mpr ⟨hy1, this ▸ hy2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; rcases mem_image.mp he with ⟨a, ha, rfl⟩
    rw [card_image_of_injective _ σ.injective]; exact hcrit.1 a ha
  · intro v
    have hdeg : PairDegree (relabelGraph σ H) v = PairDegree H (σ.symm v) := by
      unfold PairDegree relabelGraph
      refine Finset.card_bij (fun e _ => e.image σ.symm) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hv⟩
        rcases mem_image.mp hm with ⟨a, ha, rfl⟩
        have hback : (a.image σ).image σ.symm = a := by ext y; simp [mem_image]
        rw [hback]; refine mem_filter.mpr ⟨ha, ?_⟩
        rcases mem_image.mp hv with ⟨y, hy, hyv⟩
        exact (show y = σ.symm v from σ.injective (by simpa using hyv)) ▸ hy
      · intro e1 h1 e2 h2 hEq
        rcases mem_image.mp (mem_filter.mp h1).1 with ⟨a1, _, rfl⟩
        rcases mem_image.mp (mem_filter.mp h2).1 with ⟨a2, _, rfl⟩
        have hback : ∀ a : B, (a.image σ).image σ.symm = a := fun a => by ext y; simp [mem_image]
        rw [hback, hback] at hEq; rw [hEq]
      · intro a ha
        rcases mem_filter.mp ha with ⟨haH, hva⟩
        have hback : (a.image σ).image σ.symm = a := by ext y; simp [mem_image]
        exact ⟨a.image σ, mem_filter.mpr ⟨mem_image_of_mem _ haH, by simpa using mem_image_of_mem σ hva⟩, hback⟩
    rw [hdeg]; exact hcrit.2.1 (σ.symm v)
  · intro h5; exact hcrit.2.2.1 ((hcol_iff H).mp h5)
  · intro e he
    rcases mem_image.mp he with ⟨a, ha, rfl⟩
    have her : (relabelGraph σ H).erase (a.image σ) = relabelGraph σ (H.erase a) := by
      ext b; unfold relabelGraph; simp only [mem_erase, mem_image]
      constructor
      · rintro ⟨hne, c, hc, rfl⟩
        exact ⟨c, ⟨fun h => hne (h ▸ rfl), hc⟩, rfl⟩
      · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
        refine ⟨fun hEq => hne ?_, c, hc, rfl⟩
        ext y
        have hiff : σ y ∈ c.image σ ↔ σ y ∈ a.image σ := by rw [hEq]
        simp only [mem_image] at hiff
        exact ⟨fun hy => by obtain ⟨z, hz, hzy⟩ := hiff.mp ⟨y, hy, rfl⟩; exact (σ.injective hzy) ▸ hz,
               fun hy => by obtain ⟨z, hz, hzy⟩ := hiff.mpr ⟨y, hy, rfl⟩; exact (σ.injective hzy) ▸ hz⟩
    rw [her]; exact (hcol_iff (H.erase a)).mpr (hcrit.2.2.2 a ha)

-- 10. Main canonicalization theorem: FiveCritical H -> HasBipS5 H -> (∀ cid < 77, CidCovered cid) -> H ≅ some g in overfull54!
private lemma deg_relabelGraph {σ : Equiv.Perm V} {H : S} (v : V) :
    PairDegree (relabelGraph σ H) v = PairDegree H (σ.symm v) := by
  unfold PairDegree relabelGraph
  refine Finset.card_bij (fun e _ => e.image σ.symm) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨hm, hv⟩
    rcases mem_image.mp hm with ⟨a, ha, rfl⟩
    have hback : (a.image σ).image σ.symm = a := by ext y; simp [mem_image]
    rw [hback]; refine mem_filter.mpr ⟨ha, ?_⟩
    rcases mem_image.mp hv with ⟨y, hy, hyv⟩
    exact (show y = σ.symm v from σ.injective (by simpa using hyv)) ▸ hy
  · intro e1 h1 e2 h2 hEq
    rcases mem_image.mp (mem_filter.mp h1).1 with ⟨a1, _, rfl⟩
    rcases mem_image.mp (mem_filter.mp h2).1 with ⟨a2, _, rfl⟩
    have hback : ∀ a : B, (a.image σ).image σ.symm = a := fun a => by ext y; simp [mem_image]
    rw [hback, hback] at hEq; rw [hEq]
  · intro a ha
    rcases mem_filter.mp ha with ⟨haH, hva⟩
    have hback : (a.image σ).image σ.symm = a := by ext y; simp [mem_image]
    exact ⟨a.image σ, mem_filter.mpr ⟨mem_image_of_mem _ haH, by simpa using mem_image_of_mem σ hva⟩, hback⟩

-- Helper: build a permutation of V from an injection on a disjoint pair of Lists!
private lemma exists_perm_of_list {L : List V} (hnd : L.Nodup) :
    ∃ σ : Equiv.Perm V, ∀ (i : Nat) (hi : i < L.length), σ (L[i]'hi) = ⟨i, by
      have : L.length ≤ 12 := by
        have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
        have h2 : L.toFinset.card ≤ (Finset.univ : Finset V).card := card_le_card (subset_univ _)
        simp [V] at h2; omega
      omega⟩ := by
  let rest := (Finset.univ \ L.toFinset).toList
  have hnd_rest : rest.Nodup := Finset.nodup_toList _
  have hdisj : ∀ x ∈ L, x ∉ rest := fun x hx hr => by
    have := Finset.mem_toList.mp hr; exact (mem_sdiff.mp this).2 (List.mem_toFinset.mpr hx)
  let full := L ++ rest
  have hnd_full : full.Nodup := List.nodup_append.mpr ⟨hnd, hnd_rest, fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
  have hlen_full : full.length = 12 := by
    have h1 : rest.length = (Finset.univ \ L.toFinset).card := Finset.length_toList _
    have h2 : (Finset.univ \ L.toFinset).card + L.toFinset.card = (Finset.univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have h3 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
    simp [full, V] at h2 ⊢; omega
  let f : V → V := fun i => full[i.val]'(by omega)
  have hf_inj : Function.Injective f := fun i j hEq => Fin.ext (by
    exact (List.Nodup.getElem_inj_iff hnd_full).mp hEq)
  let σ : Equiv.Perm V := (Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩).symm
  have hL_le : L.length ≤ 12 := by
    have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
    have h2 : L.toFinset.card ≤ (Finset.univ : Finset V).card := card_le_card (subset_univ _)
    simp [V] at h2; omega
  refine ⟨σ, fun i hi => ?_⟩
  have hi12 : i < 12 := by omega
  have hfeq : f ⟨i, hi12⟩ = L[i]'hi := by
    dsimp only [f, full]; exact List.getElem_append_left hi
  change (Equiv.ofBijective f _).symm (L[i]'hi) = ⟨i, hi12⟩
  rw [← hfeq]; exact Equiv.symm_apply_apply _ _

set_option maxHeartbeats 600000 in
private lemma canonicalize_H5 {H : S} (hcrit : FiveCritical H) (hbip : HasBipS5 H)
    (hcov : ∀ cid < 77, CidCovered cid) :
    ∃ g ∈ overfull54, ∃ σ : Equiv.Perm V,
      ∀ u v : V, ({u, v} : B) ∈ H ↔ ({σ u, σ v} : B) ∈ graphOfEdges g.2 := by
  have hsimp := hcrit.1; have hdeg5 := hcrit.2.1; have hnot5 := hcrit.2.2.1
  let S5 : Finset V := Finset.univ.filter fun v => PairDegree H v = 5
  let W : Finset V := Finset.univ.filter fun v => 0 < PairDegree H v ∧ PairDegree H v < 5
  let s := S5.card; let nw := W.card
  have hdisj_SW : Disjoint S5 W := by
    rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsnw : s + nw ≤ 12 := by
    have h1 := card_union_of_disjoint hdisj_SW
    have h2 : (S5 ∪ W).card ≤ (Finset.univ : Finset V).card := card_le_card (subset_univ _)
    simp [V] at h2; omega
  -- nw >= 1 (otherwise H = H[S5] is bipartite -> 5-edge-colorable!)
  have hnw1 : 1 ≤ nw := by
    by_contra h0; have hW0 : W = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨side, hside⟩ := hbip
    apply hnot5; apply bipartite_fiveEdgeColorable hsimp hdeg5
    refine ⟨side, fun u v huv => ?_⟩
    have hu_pos : 0 < PairDegree H u := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨huv, mem_insert_self _ _⟩⟩
    have hv_pos : 0 < PairDegree H v := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨huv, by simp⟩⟩
    have hu5 : PairDegree H u = 5 := by
      by_contra hne; have : u ∈ W := mem_filter.mpr ⟨mem_univ _, hu_pos, by have := hdeg5 u; omega⟩
      rw [hW0] at this; exact notMem_empty _ this
    have hv5 : PairDegree H v = 5 := by
      by_contra hne; have : v ∈ W := mem_filter.mpr ⟨mem_univ _, hv_pos, by have := hdeg5 v; omega⟩
      rw [hW0] at this; exact notMem_empty _ this
    exact hside u v hu5 hv5 huv
  -- Pick bipartition of S5 with |A0| >= |B0| >= 2!
  obtain ⟨side0, hside0⟩ := hbip
  let side : V → Bool := if (S5.filter fun v => side0 v = true).card ≥ (S5.filter fun v => side0 v = false).card
    then side0 else fun v => !side0 v
  have hside : ∀ u v : V, PairDegree H u = 5 → PairDegree H v = 5 → ({u, v} : B) ∈ H → side u ≠ side v := by
    intro u v hu hv huv; dsimp only [side]
    split_ifs
    · exact hside0 u v hu hv huv
    · intro hEq; exact hside0 u v hu hv huv (by cases h1 : side0 u <;> cases h2 : side0 v <;> simp_all)
  let A0 := S5.filter fun v => side v = true
  let B0 := S5.filter fun v => side v = false
  have hAB_disj : Disjoint A0 B0 := by
    rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; simp_all
  have hAB_union : A0 ∪ B0 = S5 := by
    ext v; simp only [A0, B0, mem_union, mem_filter]; cases side v <;> simp
  have hab_sum : A0.card + B0.card = s := by rw [← card_union_of_disjoint hAB_disj, hAB_union]
  have ha_ge_b : B0.card ≤ A0.card := by
    dsimp only [A0, B0, side]
    split_ifs with hge
    · exact hge
    · have h1 : (S5.filter fun v => (!side0 v) = true) = (S5.filter fun v => side0 v = false) := by
        ext v; simp only [mem_filter]; cases side0 v <;> simp
      have h2 : (S5.filter fun v => (!side0 v) = false) = (S5.filter fun v => side0 v = true) := by
        ext v; simp only [mem_filter]; cases side0 v <;> simp
      rw [h1, h2]; omega
  -- S5 is nonempty (since W is nonempty -> pick w in W -> deg_S5(w) >= 2!)
  have hS5_nonempty : S5.Nonempty := by
    obtain ⟨w, hw⟩ := card_pos.mp hnw1
    have h2 := deg_S5_ge_two hcrit (mem_filter.mp hw).2.1
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((nb H w).filter fun x => PairDegree H x = 5).card)
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩⟩
  -- Every u in A0 has >= 2 neighbors in B0, and vice versa -> |A0| >= 2, |B0| >= 2!
  have hB0_ge2 : 2 ≤ B0.card := by
    have hA_ne : A0.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : A0.card = 0 := by rw [hemp, card_empty]
      have : B0.card = 0 := by omega
      have : S5.card = 0 := by omega
      exact (card_pos.mpr hS5_nonempty).ne' this
    obtain ⟨u, hu⟩ := hA_ne
    have hu5 : PairDegree H u = 5 := (mem_filter.mp (mem_filter.mp hu).1).2
    have h2 := deg_S5_ge_two hcrit (v := u) (by omega)
    refine h2.trans (card_le_card fun v hv => ?_)
    rcases mem_filter.mp hv with ⟨hnb, hv5⟩
    have hne := hside u v hu5 hv5 (mem_filter.mp hnb).2
    have hus : side u = true := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv5⟩, by cases hv_s : side v <;> simp_all⟩
  have hA0_ge2 : 2 ≤ A0.card := by omega
  let a := A0.card; let b := B0.card
  have hs4 : 4 ≤ s := by omega
  have h2b : 2 * b ≤ s := by omega
  -- Prove s <= 10 (rule out s = 11 by edge-count in H[S5]!)
  have hE_sum : 2 * (H.filter fun e => ∀ x ∈ e, x ∈ S5).card = ∑ u ∈ S5, ((nb H u).filter fun v => v ∈ S5).card := by
    let HS5 := H.filter fun e => ∀ x ∈ e, x ∈ S5
    have h1 : ∑ e ∈ HS5, e.card = ∑ u ∈ S5, PairDegree HS5 u := by
      unfold PairDegree
      calc ∑ e ∈ HS5, e.card
          = ∑ e ∈ HS5, (S5.filter fun u => u ∈ e).card := Finset.sum_congr rfl fun e he => by
            congr 1; ext u; simp only [mem_filter]
            exact ⟨fun hu => ⟨(mem_filter.mp he).2 u hu, hu⟩, fun h => h.2⟩
        _ = ∑ e ∈ HS5, ∑ u ∈ S5, if u ∈ e then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ u ∈ S5, ∑ e ∈ HS5, if u ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ S5, (HS5.filter fun e => u ∈ e).card := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
    have h2 : ∑ e ∈ HS5, e.card = 2 * HS5.card := by
      rw [Finset.sum_congr rfl fun e he => hsimp e (mem_filter.mp he).1, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [deg_eq_card_nb (fun e he => hsimp e (mem_filter.mp he).1) u]
    congr 1; ext v; simp only [nb, HS5, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨heH, hall⟩; exact ⟨heH, hall v (by simp)⟩
    · rintro ⟨heH, hvS⟩; exact ⟨heH, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu; exact hvS⟩
  have hW_sum : ∑ u ∈ S5, (5 - ((nb H u).filter fun v => v ∈ S5).card) = ∑ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card := by
    have hu_eq : ∀ u ∈ S5, 5 - ((nb H u).filter fun v => v ∈ S5).card = ((nb H u).filter fun w => w ∈ W).card := fun u hu => by
      have hu5 : PairDegree H u = 5 := (mem_filter.mp hu).2
      rw [deg_eq_card_nb hsimp u] at hu5
      have hun : nb H u = ((nb H u).filter fun v => v ∈ S5) ∪ ((nb H u).filter fun w => w ∈ W) := by
        ext v; simp only [mem_union, mem_filter]; constructor
        · intro hnb
          have hv_pos : 0 < PairDegree H v := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨(mem_filter.mp hnb).2, by simp⟩⟩
          have hv5 := hdeg5 v
          by_cases h5 : PairDegree H v = 5
          · exact Or.inl ⟨hnb, mem_filter.mpr ⟨mem_univ _, h5⟩⟩
          · exact Or.inr ⟨hnb, mem_filter.mpr ⟨mem_univ _, hv_pos, by omega⟩⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdj : Disjoint ((nb H u).filter fun v => v ∈ S5) ((nb H u).filter fun w => w ∈ W) := by
        rw [disjoint_left]; intro v h1 h2; exact Finset.disjoint_left.mp hdisj_SW (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [hun, card_union_of_disjoint hdj] at hu5; omega
    calc ∑ u ∈ S5, (5 - ((nb H u).filter fun v => v ∈ S5).card)
        = ∑ u ∈ S5, ((nb H u).filter fun w => w ∈ W).card := Finset.sum_congr rfl hu_eq
      _ = ∑ u ∈ S5, ∑ w ∈ W, if ({u, w} : B) ∈ H then 1 else 0 := Finset.sum_congr rfl fun u _ => by
          rw [← Finset.card_filter]; congr 1; ext w; simp [nb, and_comm]
      _ = ∑ w ∈ W, ∑ u ∈ S5, if ({w, u} : B) ∈ H then 1 else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by rw [E19H4Absorb7Pd9.pair_comm]
      _ = ∑ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card := Finset.sum_congr rfl fun w _ => by
          rw [← Finset.card_filter]; congr 1; ext u; simp [nb, and_comm]
  have hW_deg_le4 : ∀ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card ≤ 4 := fun w hw => by
    have h4 : PairDegree H w < 5 := (mem_filter.mp hw).2.2
    rw [deg_eq_card_nb hsimp w] at h4
    exact (card_le_card (filter_subset _ _)).trans (by omega)
  have hW_deg_ge2 : ∀ w ∈ W, 2 ≤ ((nb H w).filter fun u => u ∈ S5).card := fun w hw => by
    have h2 := deg_S5_ge_two hcrit (mem_filter.mp hw).2.1
    convert h2 using 2; ext u; simp [S5]
  have htot_need_bounds : 2 * nw ≤ 5 * s - 2 * (H.filter fun e => ∀ x ∈ e, x ∈ S5).card ∧
      5 * s - 2 * (H.filter fun e => ∀ x ∈ e, x ∈ S5).card ≤ 4 * nw := by
    have hsum_sub : 5 * s - 2 * (H.filter fun e => ∀ x ∈ e, x ∈ S5).card = ∑ u ∈ S5, (5 - ((nb H u).filter fun v => v ∈ S5).card) := by
      rw [hE_sum]
      have hle : ∀ u ∈ S5, ((nb H u).filter fun v => v ∈ S5).card ≤ 5 := fun u hu => by
        have hu5 := (mem_filter.mp hu).2; rw [deg_eq_card_nb hsimp u] at hu5
        exact (card_le_card (filter_subset _ _)).trans (by omega)
      have hadd : ∑ u ∈ S5, (5 - ((nb H u).filter fun v => v ∈ S5).card) + ∑ u ∈ S5, ((nb H u).filter fun v => v ∈ S5).card = 5 * s := by
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ S5, (5 - ((nb H u).filter fun v => v ∈ S5).card + ((nb H u).filter fun v => v ∈ S5).card)
            = ∑ _u ∈ S5, 5 := Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hle u hu)
          _ = 5 * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    rw [hsum_sub, hW_sum]
    have hlo : 2 * nw ≤ ∑ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card := by
      calc 2 * nw = ∑ _w ∈ W, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card := Finset.sum_le_sum hW_deg_ge2
    have hhi : ∑ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card ≤ 4 * nw := by
      calc ∑ w ∈ W, ((nb H w).filter fun u => u ∈ S5).card
          ≤ ∑ _w ∈ W, 4 := Finset.sum_le_sum hW_deg_le4
        _ = 4 * nw := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact ⟨hlo, hhi⟩
  -- Also |E(H[S5])| = ∑_{u ∈ A0} deg_{S5}(u) = ∑_{v ∈ B0} deg_{S5}(v) <= 5 * b!
  have hE_eq_B : (H.filter fun e => ∀ x ∈ e, x ∈ S5).card = ∑ v ∈ B0, ((nb H v).filter fun u => u ∈ S5).card := by
    have hA_eq_B : ∑ u ∈ A0, ((nb H u).filter fun v => v ∈ S5).card = ∑ v ∈ B0, ((nb H v).filter fun u => u ∈ S5).card := by
      calc ∑ u ∈ A0, ((nb H u).filter fun v => v ∈ S5).card
          = ∑ u ∈ A0, ∑ v ∈ B0, if ({u, v} : B) ∈ H then 1 else 0 := Finset.sum_congr rfl fun u hu => by
            rw [← Finset.card_filter]; congr 1; ext v; simp only [nb, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨huv, hvS⟩
              have hne := hside u v (mem_filter.mp (mem_filter.mp hu).1).2 (mem_filter.mp hvS).2 huv
              have hus : side u = true := (mem_filter.mp hu).2
              exact ⟨mem_filter.mpr ⟨hvS, by cases hs : side v <;> simp_all⟩, huv⟩
            · rintro ⟨hvB, huv⟩; exact ⟨huv, (mem_filter.mp hvB).1⟩
        _ = ∑ v ∈ B0, ∑ u ∈ A0, if ({v, u} : B) ∈ H then 1 else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [E19H4Absorb7Pd9.pair_comm]
        _ = ∑ v ∈ B0, ((nb H v).filter fun u => u ∈ S5).card := Finset.sum_congr rfl fun v hv => by
            rw [← Finset.card_filter]; congr 1; ext u; simp only [nb, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨huA, hvu⟩; exact ⟨hvu, (mem_filter.mp huA).1⟩
            · rintro ⟨hvu, huS⟩
              have hne := hside v u (mem_filter.mp (mem_filter.mp hv).1).2 (mem_filter.mp huS).2 hvu
              have hvs : side v = false := (mem_filter.mp hv).2
              exact ⟨mem_filter.mpr ⟨huS, by cases hs : side u <;> simp_all⟩, hvu⟩
    have hsplit : ∑ u ∈ S5, ((nb H u).filter fun v => v ∈ S5).card =
        ∑ u ∈ A0, ((nb H u).filter fun v => v ∈ S5).card + ∑ v ∈ B0, ((nb H v).filter fun u => u ∈ S5).card := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
    omega
  have hs10 : s ≤ 10 := by
    by_contra h11
    have hs_eq : s = 11 := by omega
    have hnw_eq : nw = 1 := by omega
    have hb_le5 : b ≤ 5 := by omega
    have hE_le : (H.filter fun e => ∀ x ∈ e, x ∈ S5).card ≤ 5 * b := by
      rw [hE_eq_B]
      calc ∑ v ∈ B0, ((nb H v).filter fun u => u ∈ S5).card
          ≤ ∑ _v ∈ B0, 5 := Finset.sum_le_sum fun v hv => by
            have hv5 := (mem_filter.mp (mem_filter.mp hv).1).2; rw [deg_eq_card_nb hsimp v] at hv5
            exact (card_le_card (filter_subset _ _)).trans (by omega)
        _ = 5 * b := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hhi := htot_need_bounds.2; omega
  -- Order B0 by descending deg_{S5}, and A0 by descending row-mask!
  let degS5 : V → Nat := fun u => ((nb H u).filter fun v => v ∈ S5).card
  let Blist := sortByKey degS5 B0.toList
  have hB_perm : Blist.Perm B0.toList := sortByKey_perm degS5 B0.toList
  have hB_len : Blist.length = b := by rw [hB_perm.length_eq]; exact Finset.length_toList B0
  have hB_nd : Blist.Nodup := hB_perm.nodup_iff.mpr (Finset.nodup_toList B0)
  have hB_pw : Blist.Pairwise (fun x y => degS5 x ≥ degS5 y) := sortByKey_pairwise degS5 B0.toList
  have hB_mem : ∀ v, v ∈ Blist ↔ v ∈ B0 := fun v => by rw [hB_perm.mem_iff, Finset.mem_toList]
  let rowMask : V → Nat := fun u =>
    (Finset.range b).sum fun j => if ({u, Blist.getD j 0} : B) ∈ H then 1 <<< j else 0
  have hrowMask_spec : ∀ u : V, rowMask u < 2 ^ b ∧
      (∀ col < b, (((rowMask u) >>> col) &&& 1) = if ({u, Blist.getD col 0} : B) ∈ H then 1 else 0) ∧
      (∀ col : Nat, ((rowMask u &&& (1 <<< col)) != 0) = true ↔ col < b ∧ ({u, Blist.getD col 0} : B) ∈ H) := by
    intro u
    have hsum_bits : ∀ k : Nat, k ≤ b →
        ((Finset.range k).sum fun j => if ({u, Blist.getD j 0} : B) ∈ H then 1 <<< j else 0) < 2 ^ k ∧
        ∀ col : Nat, (((Finset.range k).sum fun j => if ({u, Blist.getD j 0} : B) ∈ H then 1 <<< j else 0).testBit col = true ↔
          col < k ∧ ({u, Blist.getD col 0} : B) ∈ H) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ j ih =>
        intro hj; have ⟨hlt, htb⟩ := ih (by omega)
        set S0 := (Finset.range j).sum fun i => if ({u, Blist.getD i 0} : B) ∈ H then 1 <<< i else 0
        rw [Finset.sum_range_succ]
        have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        by_cases he : ({u, Blist.getD j 0} : B) ∈ H
        · rw [if_pos he, Nat.shiftLeft_eq, one_mul]
          refine ⟨by omega, fun col => ?_⟩
          have hadd_bit : (S0 + 2 ^ j).testBit col = (S0.testBit col || decide (col = j)) := by
            by_cases hc : col < j
            · have hp : 2 ^ j = 2 ^ col * (2 * 2 ^ (j - col - 1)) := by
                rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hp,
                  Nat.add_mul_div_left _ _ (Nat.two_pow_pos col),
                  show (S0 / 2 ^ col + 2 * 2 ^ (j - col - 1)) % 2 = (S0 / 2 ^ col) % 2 by omega]
              simp [show col ≠ j by omega]
            · by_cases hcj : col = j
              · subst hcj
                rw [Nat.testBit_eq_decide_div_mod_eq, show S0 + 2 ^ col = S0 + 2 ^ col * 1 by ring,
                    Nat.add_mul_div_left _ _ (Nat.two_pow_pos col), Nat.div_eq_of_lt hlt]
                simp
              · have hgt : j < col := by omega
                have hlt2 : S0 + 2 ^ j < 2 ^ col := lt_of_lt_of_le (by omega : S0 + 2 ^ j < 2 ^ (j + 1)) (Nat.pow_le_pow_right (by omega) (by omega))
                rw [Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
                simp [hcj]
          rw [hadd_bit, Bool.or_eq_true, decide_eq_true_eq, htb col]
          constructor
          · rintro (⟨h1, h2⟩ | rfl); exact ⟨by omega, h2⟩; exact ⟨Nat.lt_succ_self col, he⟩
          · rintro ⟨h1, h2⟩; by_cases hc : col = j; · exact Or.inr hc
            · exact Or.inl ⟨by omega, h2⟩
        · rw [if_neg he, Nat.add_zero]
          refine ⟨by omega, fun col => ?_⟩
          rw [htb col]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; have hne : col ≠ j := fun h => he (h ▸ h2); exact ⟨by omega, h2⟩
    have ⟨hlt, htb⟩ := hsum_bits b le_rfl
    refine ⟨hlt, fun col hcol => ?_, fun col => by rw [testBit_and_shift_one]; exact htb col⟩
    have hb0 : ((rowMask u >>> col) &&& 1).testBit 0 = (rowMask u).testBit col := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; simp
    rw [Nat.testBit_zero] at hb0
    have hle1 : (rowMask u >>> col) &&& 1 ≤ 1 := Nat.and_le_right
    by_cases he : ({u, Blist.getD col 0} : B) ∈ H
    · rw [if_pos he]
      have ht : (rowMask u).testBit col = true := (htb col).mpr ⟨hcol, he⟩
      rw [ht] at hb0
      cases hval : (rowMask u >>> col) &&& 1 <;> simp_all <;> omega
    · rw [if_neg he]
      have hf : (rowMask u).testBit col = false := Bool.eq_false_iff.mpr fun ht => he ((htb col).mp ht).2
      rw [hf] at hb0
      cases hval : (rowMask u >>> col) &&& 1 <;> simp_all <;> omega
  have hrowMask_popc : ∀ u ∈ A0, popc12 (rowMask u) = degS5 u := fun u hu => by
    have ⟨hlt, _, hbit⟩ := hrowMask_spec u
    have hb_le12 : b ≤ 12 := by omega
    have hb12 : 2 ^ b ≤ 4096 := Nat.pow_le_pow_right (by omega : 0 < 2) hb_le12
    rw [popc12_eq_card (by omega)]
    dsimp only [degS5]
    refine Finset.card_bij (fun (v : V) hv => Blist.getD v.val 0) ?_ ?_ ?_
    · intro v hv
      have ⟨hvb, heH⟩ := (hbit v.val).mp (mem_filter.mp hv).2
      have hv_len : v.val < Blist.length := by omega
      have hget : Blist.getD v.val 0 = Blist[v.val]'hv_len := by simp [List.getD_eq_getElem?_getD, hv_len]
      have hmemB : Blist.getD v.val 0 ∈ B0 := (hB_mem _).mp (hget ▸ List.getElem_mem hv_len)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heH⟩, (mem_filter.mp hmemB).1⟩
    · intro v1 hv1 v2 hv2 hEq
      have h1 := ((hbit v1.val).mp (mem_filter.mp hv1).2).1
      have h2 := ((hbit v2.val).mp (mem_filter.mp hv2).2).1
      have hl1 : v1.val < Blist.length := by omega
      have hl2 : v2.val < Blist.length := by omega
      have hg1 : Blist.getD v1.val 0 = Blist[v1.val]'hl1 := by simp [List.getD_eq_getElem?_getD, hl1]
      have hg2 : Blist.getD v2.val 0 = Blist[v2.val]'hl2 := by simp [List.getD_eq_getElem?_getD, hl2]
      rw [hg1, hg2] at hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hB_nd).mp hEq)
    · intro w hw
      rcases mem_filter.mp hw with ⟨hnb, hwS⟩
      have hwH : ({u, w} : B) ∈ H := (mem_filter.mp hnb).2
      have hne := hside u w (mem_filter.mp (mem_filter.mp hu).1).2 (mem_filter.mp hwS).2 hwH
      have hus : side u = true := (mem_filter.mp hu).2
      have hwB : w ∈ B0 := mem_filter.mpr ⟨hwS, by cases hs : side w <;> simp_all⟩
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp ((hB_mem w).mpr hwB)
      have hj12 : j < 12 := by omega
      have hget : Blist.getD j 0 = w := by simp [List.getD_eq_getElem?_getD, hj_len, hj_eq]
      exact ⟨⟨j, hj12⟩, mem_filter.mpr ⟨mem_univ _, (hbit j).mpr ⟨by omega, hget.symm ▸ hwH⟩⟩, hget⟩
  let Alist := sortByKey rowMask A0.toList
  have hA_perm : Alist.Perm A0.toList := sortByKey_perm rowMask A0.toList
  have hA_len : Alist.length = a := by rw [hA_perm.length_eq]; exact Finset.length_toList A0
  have hA_nd : Alist.Nodup := hA_perm.nodup_iff.mpr (Finset.nodup_toList A0)
  have hA_pw : Alist.Pairwise (fun x y => rowMask x ≥ rowMask y) := sortByKey_pairwise rowMask A0.toList
  have hA_mem : ∀ u, u ∈ Alist ↔ u ∈ A0 := fun u => by rw [hA_perm.mem_iff, Finset.mem_toList]
  let rows : List Nat := Alist.map rowMask
  -- Verify all hypotheses of checkAllRawCovered_sound!
  have hdegS5_bounds : ∀ u ∈ S5, max 2 (5 - (12 - s)) ≤ degS5 u ∧ degS5 u ≤ 5 ∧ 5 - degS5 u ≤ nw := fun u hu => by
    have h2 := deg_S5_ge_two hcrit (v := u) (by have := (mem_filter.mp hu).2; omega)
    have h2' : 2 ≤ degS5 u := by convert h2 using 2; ext v; simp [S5]
    have hu5 := (mem_filter.mp hu).2; rw [deg_eq_card_nb hsimp u] at hu5
    have h5 : degS5 u ≤ 5 := (card_le_card (filter_subset _ _)).trans (by omega)
    have hW_nb : 5 - degS5 u = ((nb H u).filter fun w => w ∈ W).card := by
      have hun : nb H u = ((nb H u).filter fun v => v ∈ S5) ∪ ((nb H u).filter fun w => w ∈ W) := by
        ext v; simp only [mem_union, mem_filter]; constructor
        · intro hnb
          have hv_pos : 0 < PairDegree H v := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨(mem_filter.mp hnb).2, by simp⟩⟩
          have hv5 := hdeg5 v
          by_cases h5' : PairDegree H v = 5
          · exact Or.inl ⟨hnb, mem_filter.mpr ⟨mem_univ _, h5'⟩⟩
          · exact Or.inr ⟨hnb, mem_filter.mpr ⟨mem_univ _, hv_pos, by omega⟩⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdj : Disjoint ((nb H u).filter fun v => v ∈ S5) ((nb H u).filter fun w => w ∈ W) := by
        rw [disjoint_left]; intro v h1 h2; exact Finset.disjoint_left.mp hdisj_SW (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [hun, card_union_of_disjoint hdj] at hu5; dsimp only [degS5]; omega
    have hnw_le' : 5 - degS5 u ≤ nw := by
      rw [hW_nb]; exact card_le_card fun w hw => (mem_filter.mp hw).2
    omega
  have hcolDeg_eq : ∀ col < b, (rows.filter fun m => ((m >>> col) &&& 1) == 1).length = degS5 (Blist.getD col 0) := fun col hcol => by
    have hcl : col < Blist.length := by omega
    have hvB : Blist.getD col 0 ∈ B0 := (hB_mem _).mp (by rw [List.getD_eq_getElem?_getD]; simp [hcl])
    let v := Blist.getD col 0
    have hflt_map : (rows.filter fun m => ((m >>> col) &&& 1) == 1).length =
        (Alist.filter fun u => decide (({u, v} : B) ∈ H)).length := by
      dsimp only [rows]; rw [List.filter_map, List.length_map]
      congr 1; refine List.filter_congr fun u _ => ?_
      dsimp only [Function.comp]
      have h1 := (hrowMask_spec u).2.1 col hcol
      dsimp only [v]; rw [h1]; by_cases h : ({u, Blist.getD col 0} : B) ∈ H
      · simp only [h, ↓reduceIte, decide_true]; rfl
      · simp only [h, ↓reduceIte, decide_false]; rfl
    rw [hflt_map]
    have hperm_flt := (hA_perm.filter (fun u => decide (({u, v} : B) ∈ H))).length_eq
    rw [hperm_flt]
    have hcard_flt : (A0.toList.filter fun u => decide (({u, v} : B) ∈ H)).length = (A0.filter fun u => ({u, v} : B) ∈ H).card := by
      have hnd0 : (A0.toList.filter fun u => decide (({u, v} : B) ∈ H)).Nodup := (Finset.nodup_toList A0).filter _
      rw [← List.toFinset_card_of_nodup hnd0]; congr 1; ext u; simp
    rw [hcard_flt]; dsimp only [degS5]
    congr 1; ext u; simp only [nb, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨huA, huv⟩; exact ⟨E19H4Absorb7Pd9.pair_comm u v ▸ huv, (mem_filter.mp huA).1⟩
    · rintro ⟨hvu, huS⟩
      have huv : ({u, v} : B) ∈ H := E19H4Absorb7Pd9.pair_comm v u ▸ hvu
      have hne := hside v u (mem_filter.mp (mem_filter.mp hvB).1).2 (mem_filter.mp huS).2 hvu
      have hvs : side v = false := (mem_filter.mp hvB).2
      exact ⟨mem_filter.mpr ⟨huS, by cases hs : side u <;> simp_all⟩, huv⟩
  have hsum_rows : (rows.map popc12).sum = (H.filter fun e => ∀ x ∈ e, x ∈ S5).card := by
    have h1 : (rows.map popc12).sum = (Alist.map degS5).sum := by
      dsimp only [rows]; rw [List.map_map]
      congr 1; refine List.map_congr_left fun u hu => ?_
      exact hrowMask_popc u ((hA_mem u).mp hu)
    rw [h1, (hA_perm.map degS5).sum_eq]
    have hsumA : (A0.toList.map degS5).sum = ∑ u ∈ A0, degS5 u := by
      simpa using (Finset.sum_toList A0 degS5).symm
    rw [hsumA]
    have hsplit : ∑ u ∈ S5, degS5 u = ∑ u ∈ A0, degS5 u + ∑ v ∈ B0, degS5 v := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
    have hE_sum' : 2 * (H.filter fun e => ∀ x ∈ e, x ∈ S5).card = ∑ u ∈ S5, degS5 u := hE_sum
    have hE_eq_B' : (H.filter fun e => ∀ x ∈ e, x ∈ S5).card = ∑ v ∈ B0, degS5 v := hE_eq_B
    omega
  have ha_sub : a = s - b := by dsimp only [a, b, s]; omega
  obtain ⟨cid, p48, hraw_mem⟩ := checkAllRawCovered_sound hs4 hs10 hB0_ge2 h2b ha_sub hnw1 (by omega)
    (by simp [rows, hA_len]) (List.Pairwise.map _ (fun _ _ h => h) hA_pw)
    (fun m hm => by
      rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
      have huA := (hA_mem u).mp hu
      have hbnd := hdegS5_bounds u (mem_filter.mp huA).1
      rw [hrowMask_popc u huA]
      exact ⟨(hrowMask_spec u).1, hbnd.1, hbnd.2.1⟩)
    (fun col hcol => by
      rw [hcolDeg_eq col hcol]
      have hcl : col < Blist.length := by omega
      have hvB : Blist.getD col 0 ∈ B0 := (hB_mem _).mp (by rw [List.getD_eq_getElem?_getD]; simp [hcl])
      exact (hdegS5_bounds _ (mem_filter.mp hvB).1).1)
    (fun col hcol => by
      rw [hcolDeg_eq col hcol]
      have hcl : col < Blist.length := by omega
      have hvB : Blist.getD col 0 ∈ B0 := (hB_mem _).mp (by rw [List.getD_eq_getElem?_getD]; simp [hcl])
      exact (hdegS5_bounds _ (mem_filter.mp hvB).1).2.1)
    (fun col hcol => by
      rw [hcolDeg_eq col hcol]
      have hcl : col < Blist.length := by omega
      have hvB : Blist.getD col 0 ∈ B0 := (hB_mem _).mp (by rw [List.getD_eq_getElem?_getD]; simp [hcl])
      exact (hdegS5_bounds _ (mem_filter.mp hvB).1).2.2)
    (fun col hcol => by
      rw [hcolDeg_eq col (by omega), hcolDeg_eq (col + 1) hcol]
      have h1 : col < Blist.length := by omega
      have h2 : col + 1 < Blist.length := by omega
      have hg1 : Blist.getD col 0 = Blist[col]'h1 := by simp [List.getD_eq_getElem?_getD, h1]
      have hg2 : Blist.getD (col + 1) 0 = Blist[col + 1]'h2 := by simp [List.getD_eq_getElem?_getD, h2]
      rw [hg1, hg2]
      exact List.pairwise_iff_getElem.mp hB_pw col (col + 1) h1 h2 (by omega))
    (by rw [hsum_rows]; exact htot_need_bounds.1)
    (by rw [hsum_rows]; exact htot_need_bounds.2)
  -- Connect (s, a, b, rows, cid, p48) ∈ raw92Table to canonH5[cid] via t_raw92!
  have hraw_ok := List.all_eq_true.mp t_raw92 _ hraw_mem
  unfold checkRaw92Entry at hraw_ok
  dsimp only at hraw_ok
  have hcid77 : cid < 77 := by
    by_contra hge; rw [if_pos (by simpa using hge)] at hraw_ok; exact absurd hraw_ok (by decide)
  rw [if_neg (by simp; omega)] at hraw_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hraw_ok
  have hcv := canon_valid_spec hcid77
  have hgoA_all : (getCanonH5 cid).2.2.2.2.all (fun q => checkIsoS (getCanonH5 cid).1 (getCanonH5 cid).2.2.2.1 (getCanonH5 cid).2.2.2.1 q) = true := by
    have hgoA : ∀ k : Nat, checkAutsValid.go k = true → ∀ c < k, (getCanonH5 c).2.2.2.2.all (fun q => checkIsoS (getCanonH5 c).1 (getCanonH5 c).2.2.2.1 (getCanonH5 c).2.2.2.1 q) = true := by
      intro k; induction k with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro h c hc; simp only [checkAutsValid.go, Bool.and_eq_true] at h
        by_cases hcm : c = m; subst hcm; exact h.1; exact ih h.2 c (by omega)
    exact hgoA 77 t_auts cid hcid77
  have hcov_cid : CidCovered cid := hcov cid hcid77
  unfold CidCovered at hcov_cid
  generalize htC_eq : getCanonH5 cid = tC at hraw_ok hcv hgoA_all hcov_cid
  rcases tC with ⟨sC, aC, bC, cadj, auts⟩
  dsimp only at hraw_ok hcv hgoA_all hcov_cid
  have hcs : sC = s := hraw_ok.1
  subst hcs
  have ⟨hp48_lt, τ_raw, hτ_raw_val, hτ_raw_edge⟩ := checkIsoS_sound (by omega) hraw_ok.2
  -- Build bijection e1 : Fin s -> V mapping canonH5[cid] vertices to S5!
  let Slist := Alist ++ Blist
  have hS_len : Slist.length = s := by simp only [Slist, List.length_append, hA_len, hB_len]; exact hab_sum
  have hS_nd : Slist.Nodup := List.nodup_append.mpr ⟨hA_nd, hB_nd, fun x hx y hy heq =>
    Finset.disjoint_left.mp hAB_disj ((hA_mem x).mp hx) ((hB_mem x).mp (heq ▸ hy))⟩
  have hS_mem : ∀ v, v ∈ Slist ↔ v ∈ S5 := fun v => by
    simp only [Slist, List.mem_append, hA_mem, hB_mem, ← hAB_union, mem_union]
  -- Slist matches adjOfRows a b rows!
  have hS_adj : ∀ i j : Fin s, (({Slist[i.val]'(by omega), Slist[j.val]'(by omega)} : B) ∈ H) ↔
      hasEdge (adjOfRows a b rows) i.val j.val = true := fun i j => by
    have hi12 : i.val < 12 := by omega
    have hj12 : j.val < 12 := by omega
    rw [adjOfRows_spec a b (by omega) rows (by simp [rows, hA_len]) ⟨i.val, hi12⟩ ⟨j.val, hj12⟩]
    dsimp only
    by_cases hi : i.val < a
    · have huA : Slist[i.val]'(by omega) ∈ A0 := (hA_mem _).mp (by rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _)
      by_cases hj : j.val < a
      · have hvA : Slist[j.val]'(by omega) ∈ A0 := (hA_mem _).mp (by rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _)
        constructor
        · intro heH
          exfalso; have hne := hside _ _ (mem_filter.mp (mem_filter.mp huA).1).2 (mem_filter.mp (mem_filter.mp hvA).1).2 heH
          rw [(mem_filter.mp huA).2, (mem_filter.mp hvA).2] at hne; exact hne rfl
        · rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩) <;> omega
      · have hjb : j.val - a < b := by omega
        have hAi : Slist[i.val]'(by omega) = Alist[i.val]'(by omega) := List.getElem_append_left (by omega)
        have hBj : Slist[j.val]'(by omega) = Blist[j.val - a]'(by omega) := by
          dsimp only [Slist]; rw [List.getElem_append_right (by omega)]; congr 1; omega
        have hgetR : rows.getD i.val 0 = rowMask (Alist[i.val]'(by omega)) := by
          have hlA : i.val < Alist.length := by omega
          simp only [rows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlA, Option.map_some, Option.getD_some]
        have hgetB : Blist.getD (j.val - a) 0 = Blist[j.val - a]'(by omega) := by
          have hl : j.val - a < Blist.length := by omega
          simp [List.getD_eq_getElem?_getD, hl]
        rw [hAi, hBj, hgetR]
        constructor
        · intro heH; left; exact ⟨hi, by omega, by omega, ((hrowMask_spec _).2.2 (j.val - a)).mpr ⟨hjb, hgetB.symm ▸ heH⟩⟩
        · rintro (⟨_, _, _, hb⟩ | ⟨_, h1, _⟩)
          · exact hgetB ▸ (((hrowMask_spec _).2.2 (j.val - a)).mp hb).2
          · omega
    · have huB : Slist[i.val]'(by omega) ∈ B0 := (hB_mem _).mp (by
        dsimp only [Slist]; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _)
      by_cases hj : j.val < a
      · have hib : i.val - a < b := by omega
        have hAj : Slist[j.val]'(by omega) = Alist[j.val]'(by omega) := List.getElem_append_left (by omega)
        have hBi : Slist[i.val]'(by omega) = Blist[i.val - a]'(by omega) := by
          dsimp only [Slist]; rw [List.getElem_append_right (by omega)]; congr 1; omega
        have hgetR : rows.getD j.val 0 = rowMask (Alist[j.val]'(by omega)) := by
          have hlA : j.val < Alist.length := by omega
          simp only [rows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlA, Option.map_some, Option.getD_some]
        have hgetB : Blist.getD (i.val - a) 0 = Blist[i.val - a]'(by omega) := by
          have hl : i.val - a < Blist.length := by omega
          simp [List.getD_eq_getElem?_getD, hl]
        rw [hBi, hAj, hgetR]
        constructor
        · intro heH; right; exact ⟨hj, by omega, by omega, ((hrowMask_spec _).2.2 (i.val - a)).mpr ⟨hib, hgetB.symm ▸ (E19H4Absorb7Pd9.pair_comm _ _ ▸ heH)⟩⟩
        · rintro (⟨h1, _⟩ | ⟨_, _, _, hb⟩)
          · omega
          · exact E19H4Absorb7Pd9.pair_comm _ _ ▸ (hgetB ▸ (((hrowMask_spec _).2.2 (i.val - a)).mp hb).2)
      · have hvB : Slist[j.val]'(by omega) ∈ B0 := (hB_mem _).mp (by
          dsimp only [Slist]; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _)
        constructor
        · intro heH
          exfalso; have hne := hside _ _ (mem_filter.mp (mem_filter.mp huB).1).2 (mem_filter.mp (mem_filter.mp hvB).1).2 heH
          rw [(mem_filter.mp huB).2, (mem_filter.mp hvB).2] at hne; exact hne rfl
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
  -- Define e1 : Fin s -> V by e1 k = Slist[(τ_raw.symm k).val] (matches cadj!)
  let e1 : Fin s → V := fun k => Slist[(τ_raw.symm k).val]'(by omega)
  have he1_edge : ∀ u v : Fin s, (({e1 u, e1 v} : B) ∈ H) ↔ hasEdge cadj u.val v.val = true := fun u v => by
    rw [hS_adj (τ_raw.symm u) (τ_raw.symm v)]
    by_cases huv : u = v
    · subst huv
      have h1 : hasEdge (adjOfRows a b rows) (τ_raw.symm u).val (τ_raw.symm u).val = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        have := (adjOfRows_spec a b (by omega) rows (by simp [rows, hA_len]) ⟨(τ_raw.symm u).val, by omega⟩ ⟨(τ_raw.symm u).val, by omega⟩).mp ht
        dsimp at this; rcases this with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
      have h2 : hasEdge cadj u.val u.val = false := hcv.2.2.1 u.val (by omega) u.val (by omega) rfl
      rw [h1, h2]
    · have hne : τ_raw.symm u ≠ τ_raw.symm v := fun h => huv (τ_raw.symm.injective h)
      have hneV : (τ_raw.symm u).val ≠ (τ_raw.symm v).val := fun h => hne (Fin.ext h)
      by_cases hlt : (τ_raw.symm v).val < (τ_raw.symm u).val
      · have he := hτ_raw_edge (τ_raw.symm u) (τ_raw.symm v) hlt
        simp only [Equiv.apply_symm_apply] at he; rw [he]
      · have hgt : (τ_raw.symm u).val < (τ_raw.symm v).val := by omega
        have he := hτ_raw_edge (τ_raw.symm v) (τ_raw.symm u) hgt
        simp only [Equiv.apply_symm_apply] at he
        have hsym_r : hasEdge (adjOfRows a b rows) (τ_raw.symm u).val (τ_raw.symm v).val =
            hasEdge (adjOfRows a b rows) (τ_raw.symm v).val (τ_raw.symm u).val := by
          cases h1 : hasEdge (adjOfRows a b rows) (τ_raw.symm u).val (τ_raw.symm v).val <;>
            cases h2 : hasEdge (adjOfRows a b rows) (τ_raw.symm v).val (τ_raw.symm u).val <;> try rfl
          · have := (hS_adj (τ_raw.symm v) (τ_raw.symm u)).mpr h2
            rw [E19H4Absorb7Pd9.pair_comm] at this
            have := (hS_adj (τ_raw.symm u) (τ_raw.symm v)).mp this; rw [h1] at this; exact absurd this (by decide)
          · have := (hS_adj (τ_raw.symm u) (τ_raw.symm v)).mpr h1
            rw [E19H4Absorb7Pd9.pair_comm] at this
            have := (hS_adj (τ_raw.symm v) (τ_raw.symm u)).mp this; rw [h2] at this; exact absurd this (by decide)
        rw [hsym_r, he, hcv.2.2.2.1 v.val (by omega) u.val (by omega)]
  -- Automorphism minimization over AutSet = {τ : Perm (Fin s) | preserves cadj}!
  let AutSet : Finset (Equiv.Perm (Fin s)) := Finset.univ.filter fun τ =>
    ∀ u v : Fin s, hasEdge cadj u.val v.val = hasEdge cadj (τ u).val (τ v).val
  have h1_aut : (1 : Equiv.Perm (Fin s)) ∈ AutSet := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
  let maskOf : Equiv.Perm (Fin s) → V → Nat := fun τ w =>
    (Finset.range s).sum fun u => if h : u < s then if ({e1 (τ.symm ⟨u, h⟩), w} : B) ∈ H then 1 <<< u else 0 else 0
  have hmaskOf_spec : ∀ (τ : Equiv.Perm (Fin s)) (w : V), maskOf τ w < 2 ^ s ∧
      ∀ u : Nat, ((maskOf τ w &&& (1 <<< u)) != 0) = true ↔ ∃ hu : u < s, ({e1 (τ.symm ⟨u, hu⟩), w} : B) ∈ H := by
    intro τ w
    have hsum : ∀ k : Nat, k ≤ s →
        ((Finset.range k).sum fun u => if h : u < s then if ({e1 (τ.symm ⟨u, h⟩), w} : B) ∈ H then 1 <<< u else 0 else 0) < 2 ^ k ∧
        ∀ u : Nat, (((Finset.range k).sum fun i => if h : i < s then if ({e1 (τ.symm ⟨i, h⟩), w} : B) ∈ H then 1 <<< i else 0 else 0).testBit u = true ↔
          ∃ hu : u < s, u < k ∧ ({e1 (τ.symm ⟨u, hu⟩), w} : B) ∈ H) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        obtain ⟨hlt, htb⟩ := ih (by omega)
        set S0 := (Finset.range j).sum fun i => if h : i < s then if ({e1 (τ.symm ⟨i, h⟩), w} : B) ∈ H then 1 <<< i else 0 else 0
        rw [Finset.sum_range_succ]
        have hjs : j < s := by omega
        simp only [hjs, dite_true]
        have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        by_cases he : ({e1 (τ.symm ⟨j, hjs⟩), w} : B) ∈ H
        · rw [if_pos he, Nat.shiftLeft_eq, one_mul]
          refine ⟨by omega, fun u => ?_⟩
          have hadd_bit : (S0 + 2 ^ j).testBit u = (S0.testBit u || decide (u = j)) := by
            by_cases hu : u < j
            · have hp : 2 ^ j = 2 ^ u * (2 * 2 ^ (j - u - 1)) := by
                rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hp,
                  Nat.add_mul_div_left _ _ (Nat.two_pow_pos u),
                  show (S0 / 2 ^ u + 2 * 2 ^ (j - u - 1)) % 2 = (S0 / 2 ^ u) % 2 by omega]
              simp [show u ≠ j by omega]
            · by_cases huj : u = j
              · subst huj
                rw [Nat.testBit_eq_decide_div_mod_eq, show S0 + 2 ^ u = S0 + 2 ^ u * 1 by ring,
                    Nat.add_mul_div_left _ _ (Nat.two_pow_pos u), Nat.div_eq_of_lt hlt]
                simp
              · have hlt2 : S0 + 2 ^ j < 2 ^ u := lt_of_lt_of_le (by omega : S0 + 2 ^ j < 2 ^ (j + 1)) (Nat.pow_le_pow_right (by omega) (by omega))
                rw [Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
                simp [huj]
          rw [hadd_bit, Bool.or_eq_true, decide_eq_true_eq, htb u]
          constructor
          · rintro (⟨hus, huk, h2⟩ | rfl); exact ⟨hus, by omega, h2⟩; exact ⟨hjs, Nat.lt_succ_self u, he⟩
          · rintro ⟨hus, huk, h2⟩; by_cases huj : u = j; · exact Or.inr huj
            · exact Or.inl ⟨hus, by omega, h2⟩
        · rw [if_neg he, Nat.add_zero]
          refine ⟨by omega, fun u => ?_⟩
          rw [htb u]; constructor
          · rintro ⟨hus, huk, h2⟩; exact ⟨hus, by omega, h2⟩
          · rintro ⟨hus, huk, h2⟩
            have hne : u ≠ j := fun h => by subst h; exact he h2
            exact ⟨hus, by omega, h2⟩
    obtain ⟨hlt, htb⟩ := hsum s le_rfl
    refine ⟨hlt, fun u => ?_⟩
    rw [testBit_and_shift_one, htb u]
    exact ⟨fun ⟨hus, _, h2⟩ => ⟨hus, h2⟩, fun ⟨hus, h2⟩ => ⟨hus, hus, h2⟩⟩
  let wMasksOf : Equiv.Perm (Fin s) → List Nat := fun τ => sortDesc (W.toList.map (maskOf τ))
  obtain ⟨τstar, hτstar_in, hτstar_min⟩ := Finset.exists_min_image AutSet (fun τ => encodeMasks (wMasksOf τ)) ⟨1, h1_aut⟩
  -- Prove hminAut for wMasks = wMasksOf τstar!
  have hminAut : ∀ p ∈ auts, lexLt (sortDesc ((wMasksOf τstar).map (applyAutMask s p))) (wMasksOf τstar) = false := by
    intro p hp
    have hp_iso : checkIsoS s cadj cadj p = true := List.all_eq_true.mp hgoA_all p hp
    obtain ⟨_, τp, hτp_val, hτp_edge⟩ := checkIsoS_sound (by omega) hp_iso
    have hτp_aut : τp ∈ AutSet := by
      refine mem_filter.mpr ⟨mem_univ _, fun u v => ?_⟩
      by_cases huv : u = v
      · subst huv; rw [hcv.2.2.1 u.val (by omega) u.val (by omega) rfl, hcv.2.2.1 (τp u).val (by omega) (τp u).val (by omega) rfl]
      · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        by_cases hlt : v.val < u.val
        · exact hτp_edge u v hlt
        · rw [hcv.2.2.2.1 u.val (by omega) v.val (by omega), hτp_edge v u (by omega),
              hcv.2.2.2.1 (τp v).val (by omega) (τp u).val (by omega)]
    have hcomp_aut : τp * τstar ∈ AutSet := mem_filter.mpr ⟨mem_univ _, fun u v => by
      have h1 := (mem_filter.mp hτstar_in).2 u v
      have h2 := (mem_filter.mp hτp_aut).2 (τstar u) (τstar v)
      exact h1.trans h2⟩
    -- Show applyAutMask s p (maskOf τstar w) = maskOf (τp * τstar) w!
    have hmap_eq : ∀ w : V, applyAutMask s p (maskOf τstar w) = maskOf (τp * τstar) w := fun w => by
      have ⟨_, hspec⟩ := applyAutMask_spec hs10 hτp_val (fun u hu => ((hmaskOf_spec τstar w).2 u).mp hu |>.1)
      apply Nat.eq_of_testBit_eq; intro v
      rw [← testBit_and_shift_one, ← testBit_and_shift_one]
      cases h1 : ((applyAutMask s p (maskOf τstar w) &&& (1 <<< v)) != 0) <;>
        cases h2 : ((maskOf (τp * τstar) w &&& (1 <<< v)) != 0) <;> try rfl
      · exfalso
        obtain ⟨hv_lt, heH⟩ := (hmaskOf_spec (τp * τstar) w).2 v |>.mp h2
        let u := τp.symm ⟨v, hv_lt⟩
        have hτu : (τp u).val = v := by simp [u]
        have hbu : ((maskOf τstar w &&& (1 <<< u.val)) != 0) = true := (hmaskOf_spec τstar w).2 u.val |>.mpr ⟨u.isLt, by
          have : τstar.symm u = (τp * τstar).symm ⟨v, hv_lt⟩ := by simp [u, Equiv.Perm.mul_def]
          rwa [this]⟩
        have ht := (hspec v).mpr ⟨u, hτu, hbu⟩
        rw [h1] at ht; exact absurd ht (by decide)
      · exfalso
        obtain ⟨u, hτu, hbu⟩ := (hspec v).mp h1
        obtain ⟨_, heH⟩ := (hmaskOf_spec τstar w).2 u.val |>.mp hbu
        have hv_lt : v < s := hτu ▸ (τp u).isLt
        have heq : (τp * τstar).symm ⟨v, hv_lt⟩ = τstar.symm u := by
          have hvu : (⟨v, hv_lt⟩ : Fin s) = τp u := Fin.ext hτu.symm
          rw [hvu]; simp [Equiv.Perm.mul_def]
        have ht := (hmaskOf_spec (τp * τstar) w).2 v |>.mpr ⟨hv_lt, heq ▸ heH⟩
        rw [h2] at ht; exact absurd ht (by decide)
    have hsort_eq : sortDesc ((wMasksOf τstar).map (applyAutMask s p)) = wMasksOf (τp * τstar) := by
      have hp1 : ((wMasksOf τstar).map (applyAutMask s p)).Perm ((W.toList.map (maskOf τstar)).map (applyAutMask s p)) :=
        (sortDesc_perm _).map _
      rw [sortDesc_eq_of_perm hp1, List.map_map]
      congr 1; exact List.map_congr_left fun w _ => hmap_eq w
    have hle := hτstar_min (τp * τstar) hcomp_aut
    rw [hsort_eq]
    by_contra hlt_ne
    have hlt_t : lexLt (wMasksOf (τp * τstar)) (wMasksOf τstar) = true := by
      cases h : lexLt (wMasksOf (τp * τstar)) (wMasksOf τstar) <;> simp_all
    have hlen_eq : (wMasksOf (τp * τstar)).length = (wMasksOf τstar).length := by
      rw [(sortDesc_perm _).length_eq, (sortDesc_perm _).length_eq]; simp
    have hlt1024 : ∀ τ : Equiv.Perm (Fin s), ∀ x ∈ wMasksOf τ, x < 1024 := fun τ x hx => by
      have hmem := (sortDesc_perm _).mem_iff.mp hx
      rcases List.mem_map.mp hmem with ⟨w, _, rfl⟩
      exact lt_of_lt_of_le (hmaskOf_spec τ w).1 (Nat.pow_le_pow_right (by omega) hs10)
    have hlt_enc := lexLt_encodeMasks _ _ hlen_eq (hlt1024 (τp * τstar)) (hlt1024 τstar) hlt_t
    omega
  -- Now relabel V so S5 is 0..s-1 (via e1 ∘ τstar.symm) and W is s..s+nw-1 (sorted by descending maskOf τstar)!
  let Wlist := sortByKey (maskOf τstar) W.toList
  have hW_perm : Wlist.Perm W.toList := sortByKey_perm (maskOf τstar) W.toList
  have hW_len : Wlist.length = nw := by rw [hW_perm.length_eq]; exact Finset.length_toList W
  have hW_nd : Wlist.Nodup := hW_perm.nodup_iff.mpr (Finset.nodup_toList W)
  have hW_pw : Wlist.Pairwise (fun x y => maskOf τstar x ≥ maskOf τstar y) := sortByKey_pairwise (maskOf τstar) W.toList
  have hW_mem : ∀ w, w ∈ Wlist ↔ w ∈ W := fun w => by rw [hW_perm.mem_iff, Finset.mem_toList]
  let Slist_opt : List V := (List.finRange s).map (fun u => e1 (τstar.symm u))
  have hSopt_len : Slist_opt.length = s := by simp [Slist_opt]
  have hSopt_nd : Slist_opt.Nodup := by
    refine (List.nodup_finRange s).map ?_
    intro u1 u2 hEq
    have h1 : (τ_raw.symm (τstar.symm u1)).val = (τ_raw.symm (τstar.symm u2)).val :=
      (List.Nodup.getElem_inj_iff hS_nd).mp hEq
    exact τstar.symm.injective (τ_raw.symm.injective (Fin.ext h1))
  have hSopt_mem : ∀ v, v ∈ Slist_opt ↔ v ∈ S5 := fun v => by
    constructor
    · intro hv; rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
      exact (hS_mem _).mp (List.getElem_mem _)
    · intro hv
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hS_mem v).mpr hv)
      refine List.mem_map.mpr ⟨τstar (τ_raw ⟨k, by omega⟩), List.mem_finRange _, ?_⟩
      dsimp only [e1]; simp [hkeq]
  let Lall := Slist_opt ++ Wlist
  have hLall_nd : Lall.Nodup := List.nodup_append.mpr ⟨hSopt_nd, hW_nd, fun x hx y hy heq => by
    subst heq; exact Finset.disjoint_left.mp hdisj_SW ((hSopt_mem x).mp hx) ((hW_mem x).mp hy)⟩
  obtain ⟨σ0, hσ0⟩ := exists_perm_of_list hLall_nd
  let H' := relabelGraph σ0 H
  have hcrit' : FiveCritical H' := fiveCritical_relabel hcrit
  have hσ0_S : ∀ (u : Fin s), σ0.symm ⟨u.val, by omega⟩ = e1 (τstar.symm u) := fun u => by
    have hu_len : u.val < Lall.length := by simp [Lall, hSopt_len, hW_len]; omega
    have h1 := hσ0 u.val hu_len
    have hget : Lall[u.val]'hu_len = e1 (τstar.symm u) := by
      dsimp only [Lall]; rw [List.getElem_append_left (by omega)]
      simp [Slist_opt]
    rw [hget] at h1
    exact (Equiv.symm_apply_eq σ0).mpr h1.symm
  have hσ0_W : ∀ (i : Nat) (hi : i < nw), σ0.symm ⟨s + i, by omega⟩ = Wlist[i]'(by omega) := fun i hi => by
    have hi_len : s + i < Lall.length := by simp [Lall, hSopt_len, hW_len]; omega
    have h1 := hσ0 (s + i) hi_len
    have hget : Lall[s + i]'hi_len = Wlist[i]'(by omega) := by
      dsimp only [Lall]; rw [List.getElem_append_right (by omega)]
      congr 1; omega
    rw [hget] at h1
    exact (Equiv.symm_apply_eq σ0).mpr h1.symm
  -- Check wMasks = Wlist.map (maskOf τstar) = wMasksOf τstar!
  let wMasks := Wlist.map (maskOf τstar)
  have hwm_eq_opt : wMasks = wMasksOf τstar := eq_of_perm_pairwise_ge _ _
    ((hW_perm.map _).trans (sortDesc_perm _).symm)
    (List.Pairwise.map _ (fun _ _ h => h) hW_pw) (sortDesc_pairwise _)
  -- Verify MatchesH0 H' s nw cadj wMasks!
  have hm0' : MatchesH0 H' s nw cadj wMasks := by
    refine ⟨hsnw, by simp [wMasks, hW_len], ?_, ?_, ?_, ?_⟩
    · intro e he x hx
      rcases mem_image.mp he with ⟨a, ha, rfl⟩
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      have hy_pos : 0 < PairDegree H y := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hy⟩⟩
      have hy_in : y ∈ Lall := by
        by_cases h5 : PairDegree H y = 5
        · exact List.mem_append_left _ ((hSopt_mem y).mpr (mem_filter.mpr ⟨mem_univ _, h5⟩))
        · exact List.mem_append_right _ ((hW_mem y).mpr (mem_filter.mpr ⟨mem_univ _, hy_pos, by have := hdeg5 y; omega⟩))
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hy_in
      have h1 := hσ0 k hk
      rw [hkeq] at h1; rw [h1]; dsimp
      simp only [Lall, List.length_append, hSopt_len, hW_len] at hk; exact hk
    · intro m hm
      rcases List.mem_map.mp hm with ⟨w, _, rfl⟩
      have hsp := hmaskOf_spec τstar w
      exact ⟨lt_of_lt_of_le hsp.1 (show 2 ^ s ≤ 4096 from Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s ≤ 12)), fun u hu => (hsp.2 u).mp hu |>.1⟩
    · intro u v
      by_cases hu : u.val < s
      · by_cases hv : v.val < s
        · simp only [edgesInS5, H', mem_filter, mem_relabelGraph]
          have hsu : σ0.symm u = e1 (τstar.symm ⟨u.val, hu⟩) := hσ0_S ⟨u.val, hu⟩
          have hsv : σ0.symm v = e1 (τstar.symm ⟨v.val, hv⟩) := hσ0_S ⟨v.val, hv⟩
          constructor
          · rintro ⟨heH, _⟩
            rw [hsu, hsv, he1_edge] at heH
            have h1 := (mem_filter.mp hτstar_in).2 (τstar.symm ⟨u.val, hu⟩) (τstar.symm ⟨v.val, hv⟩)
            simp only [Equiv.apply_symm_apply] at h1; rwa [h1] at heH
          · intro hcadj
            refine ⟨?_, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
            rw [hsu, hsv, he1_edge]
            have h1 := (mem_filter.mp hτstar_in).2 (τstar.symm ⟨u.val, hu⟩) (τstar.symm ⟨v.val, hv⟩)
            simp only [Equiv.apply_symm_apply] at h1; rwa [← h1] at hcadj
        · have hf : hasEdge cadj u.val v.val = false := hcv.2.2.2.2 u.val u.isLt v.val v.isLt (Or.inr (by omega))
          rw [hf]; simp only [Bool.false_eq_true, iff_false]
          intro h5; have := (mem_filter.mp h5).2 v (by simp); omega
      · have hf : hasEdge cadj u.val v.val = false := hcv.2.2.2.2 u.val u.isLt v.val v.isLt (Or.inl (by omega))
        rw [hf]; simp only [Bool.false_eq_true, iff_false]
        intro h5; have := (mem_filter.mp h5).2 u (mem_insert_self _ _); omega
    · intro u i hsi hi hus
      rw [mem_relabelGraph, hσ0_S ⟨u.val, hus⟩, hσ0_W i hi]
      have hl : i < wMasks.length := by simp [wMasks, hW_len]; exact hi
      have hget : wMasks.getD i 0 = maskOf τstar (Wlist[i]'(by omega)) := by
        have hlW : i < Wlist.length := by omega
        simp only [wMasks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlW, Option.map_some, Option.getD_some]
      rw [hget]
      exact ⟨fun h => (hmaskOf_spec τstar _).2 u.val |>.mpr ⟨hus, h⟩, fun h => ((hmaskOf_spec τstar _).2 u.val |>.mp h).2⟩
  -- Check S5, degW, hw24, head m0 for H'!
  have hS5' : ∀ u : V, u.val < s → PairDegree H' u = 5 := fun u hu => by
    rw [deg_relabelGraph, hσ0_S ⟨u.val, hu⟩]
    exact (mem_filter.mp ((hS_mem _).mp (List.getElem_mem _))).2
  have hdegW' : ∀ (i : Nat) (hi : i < nw), PairDegree H' ⟨s + i, by omega⟩ ≤ 4 := fun i hi => by
    dsimp only [H']; rw [deg_relabelGraph, hσ0_W i hi]
    have hw : Wlist[i]'(by omega) ∈ W := (hW_mem _).mp (List.getElem_mem _)
    have := (mem_filter.mp hw).2.2; omega
  have hw24' : ∀ m ∈ wMasks, 2 ≤ popc12 m ∧ popc12 m ≤ 4 := fun m hm => by
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hm
    have hi : i < nw := by simp [wMasks, hW_len] at hi_len; exact hi_len
    have hget : wMasks.getD i 0 = m := by simp [List.getD_eq_getElem?_getD, hi_len, hi_eq]
    have hd0 := deg_H0_at_W hcrit'.1 hm0' hi
    rw [hget] at hd0
    have hsum := deg_H_eq_H0_add_HW (H := H') s ⟨s + i, by omega⟩
    have h4 := hdegW' i hi
    have hpos : 0 < PairDegree H' ⟨s + i, by omega⟩ := by
      rw [deg_relabelGraph, hσ0_W i hi]; exact (mem_filter.mp ((hW_mem _).mp (List.getElem_mem _))).2.1
    have h2_S5 := deg_S5_ge_two hcrit' hpos
    have hsub0 : ((nb H' ⟨s + i, by omega⟩).filter fun v => PairDegree H' v = 5) ⊆ nb (edgesNotInW H' s) ⟨s + i, by omega⟩ := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hnb, hv5⟩
      have hv_lt_s : v.val < s := by
        by_contra hge
        have hv_lt : v.val < s + nw := hm0'.2.2.1 _ (mem_filter.mp hnb).2 v (by simp)
        have h4v := hdegW' (v.val - s) (by omega)
        have hveq : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hveq] at hv5; omega
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨(mem_filter.mp hnb).2, v, by simp, hv_lt_s⟩⟩
    have hle2 := h2_S5.trans (card_le_card hsub0)
    have hdeg_nb0 := deg_eq_card_nb (H := edgesNotInW H' s) (fun e he => hcrit'.1 e (mem_filter.mp he).1) ⟨s + i, by omega⟩
    rw [← hdeg_nb0] at hle2
    omega
  cases hwm_cons : wMasks with
  | nil => have : wMasks.length = nw := hm0'.2.1; rw [hwm_cons] at this; simp at this; omega
  | cons m0 tailW =>
    -- Obtain ws from hcov cid hcid77!
    have hdeg5_eq' : ∀ (u : Nat) (hu : u < s), popc12 (get12 cadj u) = PairDegree (edgesInS5 H' s) ⟨u, by omega⟩ := by
      intro u hu
      have hd5nb : PairDegree (edgesInS5 H' s) ⟨u, by omega⟩ = (nb (edgesInS5 H' s) ⟨u, by omega⟩).card :=
        deg_eq_card_nb (fun e he => hcrit'.1 e (mem_filter.mp he).1) _
      rw [popc12_eq_card (get12_lt cadj u), hd5nb]
      congr 1; ext v; simp only [nb, mem_filter, mem_univ, true_and]
      exact ⟨fun hb => (hm0'.2.2.2.2.1 ⟨u, by omega⟩ v).mpr hb, fun he5 => (hm0'.2.2.2.2.1 ⟨u, by omega⟩ v).mp he5⟩
    have hdeg5_le5' : ∀ u < s, popc12 (get12 cadj u) ≤ 5 := fun u hu => by
      rw [hdeg5_eq' u hu]
      have hsub : PairDegree (edgesInS5 H' s) ⟨u, by omega⟩ ≤ PairDegree H' ⟨u, by omega⟩ :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      have h5 := hS5' ⟨u, by omega⟩ hu; omega
    have ⟨hd54', hneed0', htot0'⟩ := com_initDeg_spec cadj s 0 0 0 hdeg5_le5'
    set init' := com_initDeg cadj s 0 0 0
    -- Use checkOneM0_sound's exact facts: need0 u = (wMasks.filter (bit u)).length, tot0 = (wMasks.map popc12).sum, m0 in buildValidMasks!
    have hneed_w : ∀ u < s, get4 init'.2.1 u = (wMasks.filter fun m => (m &&& (1 <<< u)) != 0).length := fun u hu => by
      rw [hneed0' u hu, hdeg5_eq' u hu]
      let uV : V := ⟨u, by omega⟩
      have h5 := hS5' uV hu
      have hd1 : PairDegree H' uV = (nb H' uV).card := deg_eq_card_nb hcrit'.1 uV
      have hd2 : PairDegree (edgesInS5 H' s) uV = (nb (edgesInS5 H' s) uV).card :=
        deg_eq_card_nb (fun e he => hcrit'.1 e (mem_filter.mp he).1) uV
      have hpart : (nb H' uV).card = (nb (edgesInS5 H' s) uV).card + (Finset.univ.filter fun i : Fin nw => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
        let nbS5 := (nb H' uV).filter fun v => v.val < s
        let nbW := (nb H' uV).filter fun v => s ≤ v.val
        have hun : nb H' uV = nbS5 ∪ nbW := by
          ext v; simp only [nbS5, nbW, mem_union, mem_filter]
          exact ⟨fun hv => if hlt : v.val < s then Or.inl ⟨hv, hlt⟩ else Or.inr ⟨hv, by omega⟩, fun h => h.elim And.left And.left⟩
        have hdj : Disjoint nbS5 nbW := by rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        rw [hun, card_union_of_disjoint hdj]
        have hS5_eq : nbS5 = nb (edgesInS5 H' s) uV := by
          ext v; simp only [nbS5, nb, edgesInS5, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨heH, hvs⟩ => ⟨heH, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu; exact hvs⟩,
                 fun ⟨heH, hall⟩ => ⟨heH, hall v (by simp)⟩⟩
        have hW_card : nbW.card = (Finset.univ.filter fun i : Fin nw => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
          refine Finset.card_bij (fun v hv => ⟨v.val - s, by
              have hlt := hm0'.2.2.1 _ (mem_filter.mp (mem_filter.mp hv).1).2 v (by simp)
              have hge := (mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
          · intro v hv
            have hvH : ({uV, v} : B) ∈ H' := (mem_filter.mp (mem_filter.mp hv).1).2
            have hge := (mem_filter.mp hv).2; have hlt := hm0'.2.2.1 _ hvH v (by simp)
            have hveq : v = ⟨s + (v.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
            exact mem_filter.mpr ⟨mem_univ _, (hm0'.2.2.2.2.2 uV (v.val - s) (by omega) (by omega) hu).mp (hveq ▸ hvH)⟩
          · intro v1 h1 v2 h2 hEq; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
            have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
          · intro i hi
            let wi : V := ⟨s + i.val, by omega⟩
            have heH : ({uV, wi} : B) ∈ H' := (hm0'.2.2.2.2.2 uV i.val (by omega) i.isLt hu).mpr (mem_filter.mp hi).2
            exact ⟨wi, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heH⟩, by dsimp [wi]; omega⟩, Fin.ext (by dsimp [wi]; omega)⟩
        rw [hS5_eq, hW_card]
      have hflt_len : ∀ (ls : List Nat) (p : Nat → Bool),
          (ls.filter p).length = (Finset.univ.filter fun i : Fin ls.length => p (ls.getD i.val 0) = true).card := by
        intro ls p; induction ls with
        | nil => simp
        | cons x xs ih =>
          rw [List.filter_cons]
          have hbij : (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true).card =
              (if p x = true then 1 else 0) + (Finset.univ.filter fun i : Fin xs.length => p (xs.getD i.val 0) = true).card := by
            let S0 := (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true).filter fun i => i.val = 0
            let Spos := (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true).filter fun i => i.val ≠ 0
            have hu' : (Finset.univ.filter fun i : Fin (x :: xs).length => p ((x :: xs).getD i.val 0) = true) = S0 ∪ Spos := by
              ext i; simp only [S0, Spos, mem_union, mem_filter]; tauto
            have hd' : Disjoint S0 Spos := by rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
            rw [hu', card_union_of_disjoint hd']
            have hc0 : S0.card = if p x = true then 1 else 0 := by
              by_cases hpx : p x = true
              · rw [if_pos hpx]
                have : S0 = {⟨0, by simp⟩} := by
                  ext i; simp only [S0, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
                  exact ⟨fun h => h.2, fun h0 => ⟨by rw [h0]; simpa using hpx, h0⟩⟩
                rw [this, card_singleton]
              · rw [if_neg hpx, card_eq_zero, eq_empty_iff_forall_notMem]
                intro i hi; rcases mem_filter.mp hi with ⟨h1, h0⟩
                have := (mem_filter.mp h1).2; rw [h0] at this; exact hpx (by simpa using this)
            have hcp : Spos.card = (Finset.univ.filter fun i : Fin xs.length => p (xs.getD i.val 0) = true).card := by
              refine Finset.card_bij (fun i hi => ⟨i.val - 1, by have := i.isLt; have := (mem_filter.mp hi).2; simp at *; omega⟩) ?_ ?_ ?_
              · intro i hi; have h1 := (mem_filter.mp (mem_filter.mp hi).1).2; have hne := (mem_filter.mp hi).2
                have hsub : i.val = (i.val - 1) + 1 := by omega
                rw [hsub] at h1; exact mem_filter.mpr ⟨mem_univ _, by simpa using h1⟩
              · intro i1 h1 i2 h2 hEq; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
                have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
              · intro j hj
                exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩, by simp⟩, Fin.ext (by simp)⟩
            rw [hc0, hcp]
          rw [hbij, ← ih]; by_cases hpx : p x = true
          · simp [hpx, Nat.add_comm]
          · simp [hpx]
      have hfl := hflt_len wMasks (fun m => (m &&& (1 <<< u)) != 0)
      have hlen_w : wMasks.length = nw := hm0'.2.1
      have hcast : (Finset.univ.filter fun i : Fin nw => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card =
          (Finset.univ.filter fun i : Fin wMasks.length => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
        have hfn : ∀ n, wMasks.length = n → (Finset.univ.filter fun i : Fin n => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card =
            (Finset.univ.filter fun i : Fin wMasks.length => (((wMasks.getD i.val 0) &&& (1 <<< u)) != 0) = true).card := by
          intro n hn; subst hn; rfl
        exact hfn nw hlen_w
      rw [hcast, ← hfl] at hpart; dsimp only [uV] at hd1 hd2 h5 hpart; omega
    have htot_w : init'.2.2 = (wMasks.map popc12).sum := by
      rw [htot0', Nat.zero_add]
      have hsum_flt : ∀ (ls : List Nat), (∀ m ∈ ls, m < 4096 ∧ ∀ u : Nat, ((m &&& (1 <<< u)) != 0) = true → u < s) →
          ∑ u ∈ Finset.range s, (ls.filter fun m => (m &&& (1 <<< u)) != 0).length = (ls.map popc12).sum := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons m rest ihr =>
          intro hsm; have hm := hsm m (List.mem_cons_self ..)
          have hpc_eq : popc12 m = ∑ u ∈ Finset.range s, if ((m &&& (1 <<< u)) != 0) = true then 1 else 0 := by
            rw [popc12_eq_card hm.1, ← Finset.card_filter]
            refine Finset.card_bij (fun (v : V) _ => v.val) ?_ ?_ ?_
            · intro v hv; exact mem_filter.mpr ⟨mem_range.mpr (hm.2 v.val (mem_filter.mp hv).2), (mem_filter.mp hv).2⟩
            · intro v1 _ v2 _ hEq; exact Fin.ext hEq
            · intro u hu; rcases mem_filter.mp hu with ⟨hr, hb⟩
              have hu12 : u < 12 := by have := mem_range.mp hr; omega
              exact ⟨⟨u, hu12⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rw [← ihr (fun x hx => hsm x (List.mem_cons_of_mem _ hx)), hpc_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hbu : ((m &&& (1 <<< u)) != 0) = true <;> simp [hbu, Nat.add_comm]
      calc ∑ u ∈ Finset.range s, (5 - popc12 (get12 cadj u))
          = ∑ u ∈ Finset.range s, (wMasks.filter fun m => (m &&& (1 <<< u)) != 0).length :=
            Finset.sum_congr rfl fun u hu => by rw [← hneed0' u (mem_range.mp hu), hneed_w u (mem_range.mp hu)]
        _ = (wMasks.map popc12).sum := hsum_flt wMasks hm0'.2.2.2.1
    have hbounds_sum : ∀ ls : List Nat, (∀ m ∈ ls, 2 ≤ popc12 m ∧ popc12 m ≤ 4) →
        2 * ls.length ≤ (ls.map popc12).sum ∧ (ls.map popc12).sum ≤ 4 * ls.length := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h24; have hx := h24 x (List.mem_cons_self ..); have hxs := ih (fun y hy => h24 y (List.mem_cons_of_mem _ hy))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have htot_b := hbounds_sum wMasks hw24'
    have htail_b := hbounds_sum tailW (fun m hm => hw24' m (hwm_cons ▸ List.mem_cons_of_mem _ hm))
    have htail_len : tailW.length = nw - 1 := by have := hm0'.2.1; rw [hwm_cons] at this; simp at this; omega
    have htot_split : init'.2.2 = popc12 m0 + (tailW.map popc12).sum := by rw [htot_w, hwm_cons]; simp
    have hneed_nw : ∀ u < s, get4 init'.2.1 u ≤ nw := fun u hu => by
      rw [hneed_w u hu]; exact (List.length_filter_le _ _).trans (by have := hm0'.2.1; omega)
    have hdec_nw : ∀ u < s, get4 (com_decNeed s m0 init'.2.1) u ≤ nw - 1 := fun u hu => by
      rw [com_decNeed_get4 m0 s init'.2.1 u (fun v hv => by have := hneed_nw v hv; omega)]
      rw [hneed_w u hu, hwm_cons, List.filter_cons]
      have hle_t : (tailW.filter fun m => (m &&& (1 <<< u)) != 0).length ≤ nw - 1 := (List.length_filter_le _ _).trans (by omega)
      by_cases hb : (m0 &&& (1 <<< u)) != 0
      · rw [if_pos ⟨hu, hb⟩, if_pos hb]; simp; omega
      · rw [if_neg (fun h => hb h.2), if_neg hb]; exact hle_t
    -- Show (m0, popc12 m0) ∈ buildValidMasks s nw init'.1 (com_calcAvail0 init'.2.1 s 0)!
    let avail0' := com_calcAvail0 init'.2.1 s 0
    have hav_lt' : avail0' < 1024 := by
      have hgo : ∀ k av : Nat, k ≤ 10 → av < 1024 → com_calcAvail0 init'.2.1 k av < 1024 := by
        intro k; induction k with
        | zero => intro av _ h; exact h
        | succ j ih =>
          intro av hj hav; simp only [com_calcAvail0]; split_ifs
          · refine ih _ (by omega) (Nat.or_lt_two_pow (n := 10) hav ?_)
            rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
          · exact ih av (by omega) hav
      exact hgo s 0 hs10 (by omega)
    have hm0_24 := hw24' m0 (hwm_cons ▸ List.mem_cons_self ..)
    have hm0_pos : 0 < m0 := by
      by_contra h0; have hm0z : m0 = 0 := by omega
      have hpc0 : popc12 0 = 0 := by decide
      rw [hm0z, hpc0] at hm0_24; omega
    have hm0_sub : (m0 &&& avail0') = m0 := by
      apply Nat.eq_of_testBit_eq; intro u; rw [Nat.testBit_and]
      cases hmu : m0.testBit u with
      | false => simp
      | true =>
        have hbit : ((m0 &&& (1 <<< u)) != 0) = true := by rwa [testBit_and_shift_one]
        have hus : u < s := (hm0'.2.2.2.1 m0 (hwm_cons ▸ List.mem_cons_self ..)).2 u hbit
        have hpos : get4 init'.2.1 u > 0 := by
          rw [hneed_w u hus, hwm_cons, List.filter_cons, if_pos hbit]; simp
        have hav_u : ((avail0' &&& (1 <<< u)) != 0) = true := by rw [com_calcAvail0_spec]; simp [hus, hpos]
        rw [testBit_and_shift_one] at hav_u; rw [hav_u]; rfl
    have hm0_md : bvm_getMD init'.1 m0 s 2 ≤ popc12 m0 + nw - 1 := by
      rcases bvm_getMD_spec init'.1 m0 s 2 with h2 | ⟨u, hus, hbit, heq⟩
      · omega
      · rw [heq, hd54' u hus, hdeg5_eq' u hus]
        let uV : V := ⟨u, by omega⟩; let w0 : V := ⟨s + 0, by omega⟩
        have hget0 : wMasks.getD 0 0 = m0 := by rw [hwm_cons]; simp
        have heH : ({uV, w0} : B) ∈ H' := (hm0'.2.2.2.2.2 uV 0 (by omega) hnw1 hus).mpr (by rwa [hget0])
        have hval := vizing_adjacency_lemma hcrit' heH
        have hsub5 : (nb H' uV).filter (fun w => w ≠ w0 ∧ PairDegree H' w = 5) ⊆ nb (edgesInS5 H' s) uV := by
          intro w hw; rcases mem_filter.mp hw with ⟨hnb, _, hd5⟩
          have hwH : ({uV, w} : B) ∈ H' := (mem_filter.mp hnb).2
          have hw_lt_s : w.val < s := by
            by_contra hge
            have hw_lt : w.val < s + nw := hm0'.2.2.1 _ hwH w (by simp)
            have h4 := hdegW' (w.val - s) (by omega)
            have hweq : w = ⟨s + (w.val - s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hweq] at hd5; omega
          exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hwH, fun x hx => by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hus; exact hw_lt_s⟩⟩
        have hcard := card_le_card hsub5
        have hdeg_nb5 := deg_eq_card_nb (H := edgesInS5 H' s) (fun e he => hcrit'.1 e (mem_filter.mp he).1) uV
        rw [← hdeg_nb5] at hcard
        have hsum := deg_H_eq_H0_add_HW (H := H') s w0
        have hd0 := deg_H0_at_W hcrit'.1 hm0' hnw1; rw [hget0] at hd0
        have hdHW_le : PairDegree (edgesInW H' s) w0 ≤ nw - 1 := by
          have hdWnb : PairDegree (edgesInW H' s) w0 = (nb (edgesInW H' s) w0).card :=
            deg_eq_card_nb (fun e he => hcrit'.1 e (mem_filter.mp he).1) w0
          rw [hdWnb]
          have hsubW : nb (edgesInW H' s) w0 ⊆ (Finset.univ.filter fun v : V => s ≤ v.val ∧ v.val < s + nw).erase w0 := by
            intro v hv; have heW : ({w0, v} : B) ∈ edgesInW H' s := (mem_filter.mp hv).2
            have he2 := mem_filter.mp heW
            exact mem_erase.mpr ⟨(pair_card_two_ne (hcrit'.1 _ he2.1)).symm, mem_filter.mpr ⟨mem_univ _, he2.2 v (by simp), hm0'.2.2.1 _ he2.1 v (by simp)⟩⟩
          have hcardW : (Finset.univ.filter fun v : V => s ≤ v.val ∧ v.val < s + nw).card = nw := by
            have hcf : (Finset.univ : Finset (Fin nw)).card = nw := by simp
            conv_rhs => rw [← hcf]
            refine Finset.card_bij (fun (v : V) hv => (⟨v.val - s, by have h2 := (mem_filter.mp hv).2; omega⟩ : Fin nw)) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro v1 h1 v2 h2 hEq; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
              have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
            · intro j _; have hjlt : j.val < nw := j.isLt
              exact ⟨⟨s + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
          exact (card_le_card hsubW).trans (by
            rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by dsimp [w0]; omega, by dsimp [w0]; omega⟩), hcardW])
        have hle1 : 6 - PairDegree H' w0 ≤ PairDegree (edgesInS5 H' s) uV := hval.trans hcard
        dsimp only [uV, w0] at hle1 hsum hd0 hdHW_le
        omega
    have hm0_bvm : (m0, popc12 m0) ∈ buildValidMasks s nw init'.1 avail0' :=
      (buildValidMasks_spec s nw init'.1 avail0' hav_lt').2 m0 hm0_pos hm0_sub hm0_24.1 hm0_24.2 hm0_md
    have hws_ex : ∃ ws : List Nat, checkOneM0 s nw cadj m0 auts ws = true :=
      hcov_cid nw hnw1 hsnw (by rw [htot_w, hm0'.2.1] at *; exact htot_b.1)
        (by rw [htot_w, hm0'.2.1] at *; exact htot_b.2) hneed_nw m0 hm0_bvm
        (by change 2 * (nw - 1) ≤ init'.2.2 - popc12 m0; have := htail_b.1; omega)
        (by change init'.2.2 - popc12 m0 ≤ 4 * (nw - 1); have := htail_b.2; omega) hdec_nw
    obtain ⟨ws, hws⟩ := hws_ex
    obtain ⟨g, hg, σ1, hσ1⟩ := checkOneM0_sound hcrit' hm0' hS5' hdegW' hw24' ⟨tailW, hwm_cons⟩
      (by rw [hwm_eq_opt]; exact sortDesc_pairwise _) (by rw [hwm_eq_opt]; exact hminAut) hs10 hws
    refine ⟨g, hg, σ1 * σ0, fun u v => ?_⟩
    have h1 := hσ1 (σ0 u) (σ0 v)
    rw [mem_relabelGraph] at h1
    simpa [Equiv.Perm.mul_apply] using h1

private abbrev H1_prop : Prop := ∀ cid ∈ cids0, CidCovered cid
private abbrev H2_prop : Prop := ∀ cid ∈ cids1, CidCovered cid
private abbrev H3_prop : Prop := ∀ cid ∈ cids2, CidCovered cid
private abbrev H4_prop : Prop := ∀ cid ∈ cids3, CidCovered cid

private lemma all_cids_covered (h1 : H1_prop) (h2 : H2_prop) (h3 : H3_prop) (h4 : H4_prop) :
    ∀ cid < 77, CidCovered cid := by
  have hgo : ∀ k : Nat, checkCidsCovered.go (cids0 ++ cids1 ++ cids2 ++ cids3) k = true →
      ∀ cid < k, cid ∈ cids0 ++ cids1 ++ cids2 ++ cids3 := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro h cid hc
      simp only [checkCidsCovered.go, Bool.and_eq_true] at h
      by_cases hcm : cid = m
      · subst hcm; exact List.mem_of_elem_eq_true h.1
      · exact ih h.2 cid (by omega)
  intro cid hcid
  have hmem := hgo 77 t_cids_cov cid hcid
  simp only [List.mem_append] at hmem
  rcases hmem with ((hc0 | hc1) | hc2) | hc3
  · exact h1 cid hc0
  · exact h2 cid hc1
  · exact h3 cid hc2
  · exact h4 cid hc3

end
end E19H3VAL

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop := E19H3VAL.H1_prop
def H2 : Prop := E19H3VAL.H2_prop
def H3 : Prop := E19H3VAL.H3_prop
def H4 : Prop := E19H3VAL.H4_prop

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 H hcrit hbip
  exact E19H3VAL.canonicalize_H5 hcrit hbip (E19H3VAL.all_cids_covered h1 h2 h3 h4)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

