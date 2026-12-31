import OMAStatements.S_arxiv_1907_03194_c2
import Mathlib

open scoped BigOperators

namespace Arxiv190703194C2Proof

open OMA.S_arxiv_1907_03194_c2

/-- Adjacency matrix of `C_3 + C_4` on `Fin 7` (`{0,1,2}` = `C_3`, `{3,4,5,6}` = `C_4`). -/
private def adjC3C4 (u w : Fin 7) : Bool :=
  (u.val < 3 && w.val < 3 && u != w) ||
  (3 ≤ u.val && 3 ≤ w.val &&
    ((u.val - 3 + 1) % 4 == w.val - 3 || (w.val - 3 + 1) % 4 == u.val - 3))

/-- Complement graph `K_7 - (C_3 + C_4)` on `Fin 7`: connected (diameter 2) and 4-regular. -/
private def adjComp (u w : Fin 7) : Bool :=
  (u != w) && !(adjC3C4 u w)

private lemma adjComp_irrefl (u : Fin 7) : adjComp u u = false := by
  decide +revert

private lemma adjComp_symm (u w : Fin 7) : adjComp u w = adjComp w u := by
  decide +revert

private lemma adjComp_deg (u : Fin 7) :
    (Finset.univ.filter fun w : Fin 7 => adjComp u w = true).card = 4 := by
  decide +revert

private lemma adjComp_step_left (u : Fin 7) (hu : u.val < 3) : adjComp u 3 = true := by
  decide +revert

private lemma adjComp_step_right (u : Fin 7) (hu : 3 ≤ u.val) : adjComp u 0 = true := by
  decide +revert

private lemma adjComp_connected : Connected adjComp := by
  have step : ∀ {u w : Fin 7}, adjComp u w = true →
      Relation.ReflTransGen (fun x y => adjComp x y = true) u w :=
    fun h => Relation.ReflTransGen.single h
  intro u w
  by_cases hu : u.val < 3 <;> by_cases hw : w.val < 3
  · have h1 : adjComp u 3 = true := adjComp_step_left u hu
    have h2 : adjComp 3 w = true := by rw [adjComp_symm]; exact adjComp_step_left w hw
    exact (step h1).trans (step h2)
  · have h1 : adjComp u 3 = true := adjComp_step_left u hu
    have h2 : adjComp 3 0 = true := by decide
    have h3 : adjComp 0 w = true := by
      rw [adjComp_symm]; exact adjComp_step_right w (by omega)
    exact ((step h1).trans (step h2)).trans (step h3)
  · have h1 : adjComp u 0 = true := adjComp_step_right u (by omega)
    have h2 : adjComp 0 3 = true := by decide
    have h3 : adjComp 3 w = true := by rw [adjComp_symm]; exact adjComp_step_left w hw
    exact ((step h1).trans (step h2)).trans (step h3)
  · have h1 : adjComp u 0 = true := adjComp_step_right u (by omega)
    have h2 : adjComp 0 w = true := by
      rw [adjComp_symm]; exact adjComp_step_right w (by omega)
    exact (step h1).trans (step h2)

private lemma qInteger_2_2 : qInteger 2 2 = 3 := by decide
private lemma qInteger_2_3 : qInteger 2 3 = 7 := by decide
private lemma qInteger_2_4 : qInteger 2 4 = 15 := by decide

/-- Complement identity for edge difference counts over a 7-element `(15, 7, 3)` difference set. -/
private lemma edgeDiff_C3C4_eq_one
    (D : Finset (ZMod 15)) (hcard : D.card = 7)
    (hdiff : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3)
    (f : Fin 7 → ZMod 15) (hinj : Function.Injective f) (hmem : ∀ u, f u ∈ D)
    (hgrace : ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount adjComp f δ = 2) :
    ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount adjC3C4 f δ = 1 := by
  have himg_sub : Finset.univ.image f ⊆ D := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hmem u
  have himg_card : (Finset.univ.image f).card = D.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
  have himg_eq : Finset.univ.image f = D := Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  intro δ hδ
  have hall :
      ((Finset.univ.product Finset.univ).filter fun p : Fin 7 × Fin 7 => f p.1 - f p.2 = δ).card =
      setDifferenceCount D δ := by
    unfold setDifferenceCount
    refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hmem p.1, hmem p.2⟩, hp⟩
    · intro p₁ _ p₂ _ heq
      have h1 : f p₁.1 = f p₂.1 := congrArg Prod.fst heq
      have h2 : f p₁.2 = f p₂.2 := congrArg Prod.snd heq
      exact Prod.ext (hinj h1) (hinj h2)
    · intro q hq
      simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product] at hq
      have hx : q.1 ∈ Finset.univ.image f := himg_eq.symm ▸ hq.1.1
      have hy : q.2 ∈ Finset.univ.image f := himg_eq.symm ▸ hq.1.2
      rcases Finset.mem_image.mp hx with ⟨u, _, hu⟩
      rcases Finset.mem_image.mp hy with ⟨w, _, hw⟩
      refine ⟨(u, w), ?_, Prod.ext hu hw⟩
      simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hu, hw]
      exact hq.2
  have hpart :
      ((Finset.univ.product Finset.univ).filter fun p : Fin 7 × Fin 7 => f p.1 - f p.2 = δ).card =
      edgeDifferenceCount adjComp f δ + edgeDifferenceCount adjC3C4 f δ := by
    unfold edgeDifferenceCount
    have hdisj : Disjoint
        ((Finset.univ.product Finset.univ).filter fun p : Fin 7 × Fin 7 =>
          adjComp p.1 p.2 = true ∧ f p.1 - f p.2 = δ)
        ((Finset.univ.product Finset.univ).filter fun p : Fin 7 × Fin 7 =>
          adjC3C4 p.1 p.2 = true ∧ f p.1 - f p.2 = δ) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      have h1 := hp1.2.1
      rw [adjComp] at h1
      simp [hp2.2.1] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.product_eq_sprod, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hne : p.1 ≠ p.2 := by
        intro heq
        rw [heq, sub_self] at hp
        exact hδ hp.symm
      cases hc : adjC3C4 p.1 p.2
      · left
        refine ⟨?_, hp⟩
        simp [adjComp, hne, hc]
      · right
        exact ⟨rfl, hp⟩
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
  have h3 := hdiff δ hδ
  have h2 := hgrace δ hδ
  omega

/-- Number of elements in `D ⊆ ZMod 15` congruent to `r` mod `m`. -/
private def cntMod (D : Finset (ZMod 15)) (m r : ℕ) : ℕ :=
  (D.filter fun x => x.val % m = r).card

private lemma shift_card (D : Finset (ZMod 15)) (s : ZMod 15) :
    (D.image (· - s)).card = D.card := by
  exact Finset.card_image_of_injective D (fun a b h => by simpa using h)

private lemma shift_diff (D : Finset (ZMod 15)) (s δ : ZMod 15) :
    setDifferenceCount (D.image (· - s)) δ = setDifferenceCount D δ := by
  unfold setDifferenceCount
  refine Finset.card_bij (fun p _ => (p.1 + s, p.2 + s)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp.1.1 with ⟨a, ha, ha_eq⟩
    rcases hp.1.2 with ⟨b, hb, hb_eq⟩
    rw [← ha_eq, ← hb_eq]
    refine ⟨⟨by simpa using ha, by simpa using hb⟩, ?_⟩
    have hsub : a - s + s - (b - s + s) = a - s - (b - s) := by ring
    rw [hsub, ha_eq, hb_eq]
    exact hp.2
  · intro p₁ _ p₂ _ h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  · intro q hq
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    refine ⟨(q.1 - s, q.2 - s), ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, ?_⟩, ?_⟩
    · have : q.1 - s - (q.2 - s) = q.1 - q.2 := by ring
      rw [this]; exact hq.2
    · exact Prod.ext (sub_add_cancel q.1 s) (sub_add_cancel q.2 s)

private lemma sum_diff_eq_pairs (D : Finset (ZMod 15)) (S : Finset (ZMod 15)) :
    ((D.product D).filter fun p => p.1 - p.2 ∈ S).card =
    ∑ δ ∈ S, setDifferenceCount D δ := by
  unfold setDifferenceCount
  have := Finset.card_eq_sum_card_fiberwise
    (s := (D.product D).filter fun p => p.1 - p.2 ∈ S)
    (t := S) (f := fun p => p.1 - p.2)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [this]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, hδ]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, h ▸ hδ⟩, h⟩

private lemma mod3_pairs_eq_sum_sq (D : Finset (ZMod 15)) :
    ((D.product D).filter fun p => (p.1 - p.2) ∈ ({0, 3, 6, 9, 12} : Finset (ZMod 15))).card =
    cntMod D 3 0 ^ 2 + cntMod D 3 1 ^ 2 + cntMod D 3 2 ^ 2 := by
  have hiff : ∀ x y : ZMod 15,
      x - y ∈ ({0, 3, 6, 9, 12} : Finset (ZMod 15)) ↔ x.val % 3 = y.val % 3 := by decide
  have hcard : ∀ r : ℕ,
      ((D.product D).filter fun p => p.1.val % 3 = r ∧ p.2.val % 3 = r).card = cntMod D 3 r ^ 2 := by
    intro r
    unfold cntMod
    rw [sq, ← Finset.card_product]
    congr 1
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [← hcard 0, ← hcard 1, ← hcard 2]
  have hd01 : Disjoint
      ((D.product D).filter fun p => p.1.val % 3 = 0 ∧ p.2.val % 3 = 0)
      ((D.product D).filter fun p => p.1.val % 3 = 1 ∧ p.2.val % 3 = 1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hd012 : Disjoint
      (((D.product D).filter fun p => p.1.val % 3 = 0 ∧ p.2.val % 3 = 0) ∪
       ((D.product D).filter fun p => p.1.val % 3 = 1 ∧ p.2.val % 3 = 1))
      ((D.product D).filter fun p => p.1.val % 3 = 2 ∧ p.2.val % 3 = 2) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, hiff]
  constructor
  · rintro ⟨hp, heq⟩
    have hm : p.1.val % 3 = 0 ∨ p.1.val % 3 = 1 ∨ p.1.val % 3 = 2 := by omega
    rcases hm with h | h | h
    · left; left; exact ⟨hp, h, heq.symm.trans h⟩
    · left; right; exact ⟨hp, h, heq.symm.trans h⟩
    · right; exact ⟨hp, h, heq.symm.trans h⟩
  · rintro ((⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) <;>
      exact ⟨hp, h1.trans h2.symm⟩

private lemma mod5_pairs_eq_sum_sq (D : Finset (ZMod 15)) :
    ((D.product D).filter fun p => (p.1 - p.2) ∈ ({0, 5, 10} : Finset (ZMod 15))).card =
    cntMod D 5 0 ^ 2 + cntMod D 5 1 ^ 2 + cntMod D 5 2 ^ 2 + cntMod D 5 3 ^ 2 + cntMod D 5 4 ^ 2 := by
  have hiff : ∀ x y : ZMod 15,
      x - y ∈ ({0, 5, 10} : Finset (ZMod 15)) ↔ x.val % 5 = y.val % 5 := by decide
  have hcard : ∀ r : ℕ,
      ((D.product D).filter fun p => p.1.val % 5 = r ∧ p.2.val % 5 = r).card = cntMod D 5 r ^ 2 := by
    intro r
    unfold cntMod
    rw [sq, ← Finset.card_product]
    congr 1
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [← hcard 0, ← hcard 1, ← hcard 2, ← hcard 3, ← hcard 4]
  have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint
      ((D.product D).filter fun p => p.1.val % 5 = a ∧ p.2.val % 5 = a)
      ((D.product D).filter fun p => p.1.val % 5 = b ∧ p.2.val % 5 = b) := by
    intro a b hab; rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hsum :
      (((D.product D).filter fun p => p.1.val % 5 = 0 ∧ p.2.val % 5 = 0) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 1 ∧ p.2.val % 5 = 1) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 2 ∧ p.2.val % 5 = 2) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 3 ∧ p.2.val % 5 = 3) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 4 ∧ p.2.val % 5 = 4)).card =
      ((D.product D).filter fun p => p.1.val % 5 = 0 ∧ p.2.val % 5 = 0).card +
      ((D.product D).filter fun p => p.1.val % 5 = 1 ∧ p.2.val % 5 = 1).card +
      ((D.product D).filter fun p => p.1.val % 5 = 2 ∧ p.2.val % 5 = 2).card +
      ((D.product D).filter fun p => p.1.val % 5 = 3 ∧ p.2.val % 5 = 3).card +
      ((D.product D).filter fun p => p.1.val % 5 = 4 ∧ p.2.val % 5 = 4).card := by
    rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨⟨hdisj 0 4 (by omega), hdisj 1 4 (by omega)⟩, hdisj 2 4 (by omega)⟩, hdisj 3 4 (by omega)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hdisj 0 3 (by omega), hdisj 1 3 (by omega)⟩, hdisj 2 3 (by omega)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨hdisj 0 2 (by omega), hdisj 1 2 (by omega)⟩),
        Finset.card_union_of_disjoint (hdisj 0 1 (by omega))]
  rw [← hsum]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, hiff]
  constructor
  · rintro ⟨hp, heq⟩
    have hm : p.1.val % 5 = 0 ∨ p.1.val % 5 = 1 ∨ p.1.val % 5 = 2 ∨ p.1.val % 5 = 3 ∨ p.1.val % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · left; left; left; left; exact ⟨hp, h, heq.symm.trans h⟩
    · left; left; left; right; exact ⟨hp, h, heq.symm.trans h⟩
    · left; left; right; exact ⟨hp, h, heq.symm.trans h⟩
    · left; right; exact ⟨hp, h, heq.symm.trans h⟩
    · right; exact ⟨hp, h, heq.symm.trans h⟩
  · rintro ((((⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) <;>
      exact ⟨hp, h1.trans h2.symm⟩

private lemma mod5_shift1_eq (D : Finset (ZMod 15)) :
    ((D.product D).filter fun p => (p.1 - p.2) ∈ ({1, 6, 11} : Finset (ZMod 15))).card =
    cntMod D 5 1 * cntMod D 5 0 + cntMod D 5 2 * cntMod D 5 1 +
    cntMod D 5 3 * cntMod D 5 2 + cntMod D 5 4 * cntMod D 5 3 +
    cntMod D 5 0 * cntMod D 5 4 := by
  have hiff : ∀ x y : ZMod 15,
      x - y ∈ ({1, 6, 11} : Finset (ZMod 15)) ↔ x.val % 5 = (y.val % 5 + 1) % 5 := by decide
  have hcard : ∀ a b : ℕ,
      ((D.product D).filter fun p => p.1.val % 5 = a ∧ p.2.val % 5 = b).card =
      cntMod D 5 a * cntMod D 5 b := by
    intro a b
    unfold cntMod
    rw [← Finset.card_product]
    congr 1
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [← hcard 1 0, ← hcard 2 1, ← hcard 3 2, ← hcard 4 3, ← hcard 0 4]
  have hdisj : ∀ a₁ b₁ a₂ b₂ : ℕ, b₁ ≠ b₂ → Disjoint
      ((D.product D).filter fun p => p.1.val % 5 = a₁ ∧ p.2.val % 5 = b₁)
      ((D.product D).filter fun p => p.1.val % 5 = a₂ ∧ p.2.val % 5 = b₂) := by
    intro a₁ b₁ a₂ b₂ hb; rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hsum :
      (((D.product D).filter fun p => p.1.val % 5 = 1 ∧ p.2.val % 5 = 0) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 2 ∧ p.2.val % 5 = 1) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 3 ∧ p.2.val % 5 = 2) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 4 ∧ p.2.val % 5 = 3) ∪
       ((D.product D).filter fun p => p.1.val % 5 = 0 ∧ p.2.val % 5 = 4)).card =
      ((D.product D).filter fun p => p.1.val % 5 = 1 ∧ p.2.val % 5 = 0).card +
      ((D.product D).filter fun p => p.1.val % 5 = 2 ∧ p.2.val % 5 = 1).card +
      ((D.product D).filter fun p => p.1.val % 5 = 3 ∧ p.2.val % 5 = 2).card +
      ((D.product D).filter fun p => p.1.val % 5 = 4 ∧ p.2.val % 5 = 3).card +
      ((D.product D).filter fun p => p.1.val % 5 = 0 ∧ p.2.val % 5 = 4).card := by
    rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨⟨hdisj 1 0 0 4 (by omega), hdisj 2 1 0 4 (by omega)⟩, hdisj 3 2 0 4 (by omega)⟩, hdisj 4 3 0 4 (by omega)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hdisj 1 0 4 3 (by omega), hdisj 2 1 4 3 (by omega)⟩, hdisj 3 2 4 3 (by omega)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨hdisj 1 0 3 2 (by omega), hdisj 2 1 3 2 (by omega)⟩),
        Finset.card_union_of_disjoint (hdisj 1 0 2 1 (by omega))]
  rw [← hsum]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, hiff]
  constructor
  · rintro ⟨hp, heq⟩
    have hm : p.2.val % 5 = 0 ∨ p.2.val % 5 = 1 ∨ p.2.val % 5 = 2 ∨ p.2.val % 5 = 3 ∨ p.2.val % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · left; left; left; left; exact ⟨hp, by omega, h⟩
    · left; left; left; right; exact ⟨hp, by omega, h⟩
    · left; left; right; exact ⟨hp, by omega, h⟩
    · left; right; exact ⟨hp, by omega, h⟩
    · right; exact ⟨hp, by omega, h⟩
  · rintro ((((⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) <;>
      exact ⟨hp, by omega⟩

private lemma setDiff_zero (D : Finset (ZMod 15)) : setDifferenceCount D 0 = D.card := by
  unfold setDifferenceCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p₁ hp₁ p₂ hp₂ h1
    have h₁ : p₁.1 = p₁.2 := sub_eq_zero.mp (Finset.mem_filter.mp hp₁).2
    have h₂ : p₂.1 = p₂.2 := sub_eq_zero.mp (Finset.mem_filter.mp hp₂).2
    exact Prod.ext h1 (h₁.symm.trans (h1.trans h₂))
  · intro x hx
    exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩

private lemma mod3_sum (D : Finset (ZMod 15)) :
    cntMod D 3 0 + cntMod D 3 1 + cntMod D 3 2 = D.card := by
  unfold cntMod
  have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint
      (D.filter fun x => x.val % 3 = a) (D.filter fun x => x.val % 3 = b) := by
    intro a b hab; rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint (hdisj 0 1 (by omega)),
      ← Finset.card_union_of_disjoint (by
        simp only [Finset.disjoint_union_left]
        exact ⟨hdisj 0 2 (by omega), hdisj 1 2 (by omega)⟩)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · intro hx
    have hm : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hm with h | h | h
    · left; left; exact ⟨hx, h⟩
    · left; right; exact ⟨hx, h⟩
    · right; exact ⟨hx, h⟩

private lemma mod5_sum (D : Finset (ZMod 15)) :
    cntMod D 5 0 + cntMod D 5 1 + cntMod D 5 2 + cntMod D 5 3 + cntMod D 5 4 = D.card := by
  unfold cntMod
  have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint
      (D.filter fun x => x.val % 5 = a) (D.filter fun x => x.val % 5 = b) := by
    intro a b hab; rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hsum :
      ((D.filter fun x => x.val % 5 = 0) ∪ (D.filter fun x => x.val % 5 = 1) ∪
       (D.filter fun x => x.val % 5 = 2) ∪ (D.filter fun x => x.val % 5 = 3) ∪
       (D.filter fun x => x.val % 5 = 4)).card =
      (D.filter fun x => x.val % 5 = 0).card + (D.filter fun x => x.val % 5 = 1).card +
      (D.filter fun x => x.val % 5 = 2).card + (D.filter fun x => x.val % 5 = 3).card +
      (D.filter fun x => x.val % 5 = 4).card := by
    rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨⟨hdisj 0 4 (by omega), hdisj 1 4 (by omega)⟩, hdisj 2 4 (by omega)⟩, hdisj 3 4 (by omega)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hdisj 0 3 (by omega), hdisj 1 3 (by omega)⟩, hdisj 2 3 (by omega)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨hdisj 0 2 (by omega), hdisj 1 2 (by omega)⟩),
        Finset.card_union_of_disjoint (hdisj 0 1 (by omega))]
  rw [← hsum]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · intro hx
    have hm : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨ x.val % 5 = 3 ∨ x.val % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · left; left; left; left; exact ⟨hx, h⟩
    · left; left; left; right; exact ⟨hx, h⟩
    · left; left; right; exact ⟨hx, h⟩
    · left; right; exact ⟨hx, h⟩
    · right; exact ⟨hx, h⟩

private lemma mod5_le_three (D : Finset (ZMod 15)) (j : ℕ) (hj : j < 5) :
    cntMod D 5 j ≤ 3 := by
  unfold cntMod
  have hsub : (D.filter fun x => x.val % 5 = j) ⊆ (Finset.univ.filter fun x : ZMod 15 => x.val % 5 = j) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
  have h3 : (Finset.univ.filter fun x : ZMod 15 => x.val % 5 = j).card = 3 := by
    interval_cases j <;> decide
  exact (Finset.card_le_card hsub).trans h3.le

private lemma mod3_exists_one :
    ∀ a0 a1 a2 : Fin 8,
      a0.val + a1.val + a2.val = 7 →
      a0.val ^ 2 + a1.val ^ 2 + a2.val ^ 2 = 19 →
      a0.val = 1 ∨ a1.val = 1 ∨ a2.val = 1 := by
  decide

private lemma mod5_class_bool :
    (List.finRange 4).all (fun b0 =>
      (List.finRange 4).all (fun b1 =>
        (List.finRange 4).all (fun b2 =>
          (List.finRange 4).all (fun b3 =>
            (List.finRange 4).all (fun b4 =>
              !(b0.val + b1.val + b2.val + b3.val + b4.val == 7 &&
                b0.val * b0.val + b1.val * b1.val + b2.val * b2.val + b3.val * b3.val + b4.val * b4.val == 13 &&
                b1.val * b0.val + b2.val * b1.val + b3.val * b2.val + b4.val * b3.val + b0.val * b4.val == 9) ||
              (b0.val == 3 || b1.val == 3 || b2.val == 3 || b3.val == 3 || b4.val == 3)))))) = true := by
  decide

private lemma mod5_class :
    ∀ b0 b1 b2 b3 b4 : Fin 4,
      b0.val + b1.val + b2.val + b3.val + b4.val = 7 →
      b0.val ^ 2 + b1.val ^ 2 + b2.val ^ 2 + b3.val ^ 2 + b4.val ^ 2 = 13 →
      b1.val * b0.val + b2.val * b1.val + b3.val * b2.val + b4.val * b3.val + b0.val * b4.val = 9 →
      b0.val = 3 ∨ b1.val = 3 ∨ b2.val = 3 ∨ b3.val = 3 ∨ b4.val = 3 := by
  intro b0 b1 b2 b3 b4 h1 h2 h3
  have hb := mod5_class_bool
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq] at hb
  have hs : ∀ x : ℕ, x * x = x ^ 2 := fun x => (sq x).symm
  rcases hb b0 b1 b2 b3 b4 with ((hne | hne) | hne) | hok
  · exact absurd h1 hne
  · simp only [hs] at hne; exact absurd h2 hne
  · exact absurd h3 hne
  · simpa [or_assoc] using hok

private lemma crt_shift_exists :
    ∀ r j : Fin 5, r.val < 3 →
      ∃ s : ZMod 15, s.val % 3 = r.val ∧ s.val % 5 = j.val := by
  decide

private lemma cntMod_shift (D : Finset (ZMod 15)) (s : ZMod 15) (m : ℕ) (hm : m = 3 ∨ m = 5) :
    cntMod (D.image (· - s)) m 0 = cntMod D m (s.val % m) := by
  unfold cntMod
  refine Finset.card_bij (fun x _ => x + s) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    rcases hx.1 with ⟨y, hy, rfl⟩
    have hy_eq : y - s + s = y := sub_add_cancel y s
    rw [hy_eq]
    refine ⟨hy, ?_⟩
    rcases hm with rfl | rfl
    · have : ∀ a b : ZMod 15, (a - b).val % 3 = 0 → a.val % 3 = b.val % 3 := by decide
      exact this y s hx.2
    · have : ∀ a b : ZMod 15, (a - b).val % 5 = 0 → a.val % 5 = b.val % 5 := by decide
      exact this y s hx.2
  · intro x₁ _ x₂ _ h
    exact add_right_cancel h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    refine ⟨y - s, ⟨⟨y, hy.1, rfl⟩, ?_⟩, sub_add_cancel y s⟩
    rcases hm with rfl | rfl
    · have : ∀ a b : ZMod 15, a.val % 3 = b.val % 3 → (a - b).val % 3 = 0 := by decide
      exact this y s hy.2
    · have : ∀ a b : ZMod 15, a.val % 5 = b.val % 5 → (a - b).val % 5 = 0 := by decide
      exact this y s hy.2

private def mkCand (c1 c2 c3 c4 : Bool) : List (ZMod 15) :=
  [0, 5, 10, if c1 then 1 else 11, if c2 then 2 else 7, if c3 then 8 else 13, if c4 then 4 else 14]

private def candDiffOk (c1 c2 c3 c4 : Bool) : Bool :=
  let L := mkCand c1 c2 c3 c4
  (List.finRange 15).all fun δ =>
    δ.val == 0 ||
    (L.map fun x => L.countP fun y => x - y == (δ.val : ZMod 15)).sum == 3

private lemma cand_unique :
    ∀ c1 c2 c3 c4 : Bool, candDiffOk c1 c2 c3 c4 = true →
      (c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true) ∨
      (c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false) := by
  decide

private lemma cand_nodup : ∀ c1 c2 c3 c4 : Bool, (mkCand c1 c2 c3 c4).Nodup := by
  decide

private lemma list_sum_countP_eq_setDiff (L : List (ZMod 15)) (hnd : L.Nodup) (δ : ZMod 15) :
    (L.map fun x => L.countP fun y => x - y == δ).sum = setDifferenceCount L.toFinset δ := by
  unfold setDifferenceCount
  have h1 : ∀ x : ZMod 15,
      (L.countP fun y => x - y == δ) = (L.toFinset.filter fun y => x - y = δ).card := by
    intro x
    rw [List.countP_eq_length_filter]
    have hnd_f : (L.filter fun y => x - y == δ).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext y
    simp [Finset.mem_filter]
  have h2 : (L.map fun x => L.countP fun y => x - y == δ).sum =
      ∑ x ∈ L.toFinset, (L.toFinset.filter fun y => x - y = δ).card := by
    rw [List.sum_toFinset _ hnd]
    simp only [h1]
  rw [h2]
  have hfib : ((L.toFinset.product L.toFinset).filter fun p => p.1 - p.2 = δ).card =
      ∑ x ∈ L.toFinset,
        (((L.toFinset.product L.toFinset).filter fun p => p.1 - p.2 = δ).filter fun p => p.1 = x).card := by
    exact Finset.card_eq_sum_card_fiberwise fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product] at hy ⊢
    exact ⟨⟨⟨hx, hy.1⟩, hy.2⟩, trivial⟩
  · intro y₁ _ y₂ _ h; exact congrArg Prod.snd h
  · intro p hp
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩, Prod.ext hp.2.symm rfl⟩

private lemma four_ones (a b c d : ℕ) (h1 : a + b + c + d = 4)
    (h2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4) : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have ha : a ≤ 2 := by nlinarith
  have hb : b ≤ 2 := by nlinarith
  have hc : c ≤ 2 := by nlinarith
  have hd : d ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

/-- Every `(15, 7, 3)` difference set in `ZMod 15` is a translate of `D_0 = {0,1,2,4,5,8,10}` or `-D_0`. -/
private lemma diff15_classify
    (D : Finset (ZMod 15)) (hcard : D.card = 7)
    (hdiff : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3) :
    ∃ s : ZMod 15,
      (∀ x : ZMod 15, x ∈ D.image (· - s) ↔ x ∈ mkCand true true true true) ∨
      (∀ x : ZMod 15, x ∈ D.image (· - s) ↔ x ∈ mkCand false false false false) := by
  have hsum3 : cntMod D 3 0 + cntMod D 3 1 + cntMod D 3 2 = 7 := by
    rw [mod3_sum, hcard]
  have hsq3 : cntMod D 3 0 ^ 2 + cntMod D 3 1 ^ 2 + cntMod D 3 2 ^ 2 = 19 := by
    rw [← mod3_pairs_eq_sum_sq, sum_diff_eq_pairs]
    have hs : ∑ δ ∈ ({0, 3, 6, 9, 12} : Finset (ZMod 15)), setDifferenceCount D δ =
        setDifferenceCount D 0 + setDifferenceCount D 3 + setDifferenceCount D 6 +
        setDifferenceCount D 9 + setDifferenceCount D 12 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hs, setDiff_zero, hcard,
        hdiff 3 (by decide), hdiff 6 (by decide), hdiff 9 (by decide), hdiff 12 (by decide)]
  have hsum5 : cntMod D 5 0 + cntMod D 5 1 + cntMod D 5 2 + cntMod D 5 3 + cntMod D 5 4 = 7 := by
    rw [mod5_sum, hcard]
  have hsq5 : cntMod D 5 0 ^ 2 + cntMod D 5 1 ^ 2 + cntMod D 5 2 ^ 2 +
      cntMod D 5 3 ^ 2 + cntMod D 5 4 ^ 2 = 13 := by
    rw [← mod5_pairs_eq_sum_sq, sum_diff_eq_pairs]
    have hs : ∑ δ ∈ ({0, 5, 10} : Finset (ZMod 15)), setDifferenceCount D δ =
        setDifferenceCount D 0 + setDifferenceCount D 5 + setDifferenceCount D 10 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hs, setDiff_zero, hcard, hdiff 5 (by decide), hdiff 10 (by decide)]
  have hsh5 : cntMod D 5 1 * cntMod D 5 0 + cntMod D 5 2 * cntMod D 5 1 +
      cntMod D 5 3 * cntMod D 5 2 + cntMod D 5 4 * cntMod D 5 3 +
      cntMod D 5 0 * cntMod D 5 4 = 9 := by
    rw [← mod5_shift1_eq, sum_diff_eq_pairs]
    have hs : ∑ δ ∈ ({1, 6, 11} : Finset (ZMod 15)), setDifferenceCount D δ =
        setDifferenceCount D 1 + setDifferenceCount D 6 + setDifferenceCount D 11 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hs, hdiff 1 (by decide), hdiff 6 (by decide), hdiff 11 (by decide)]
  have hr : ∃ r0 : Fin 5, r0.val < 3 ∧ cntMod D 3 r0.val = 1 := by
    have h0 := mod3_exists_one
      ⟨cntMod D 3 0, by omega⟩ ⟨cntMod D 3 1, by omega⟩ ⟨cntMod D 3 2, by omega⟩ hsum3 hsq3
    rcases h0 with h | h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  have hj : ∃ j0 : Fin 5, cntMod D 5 j0.val = 3 := by
    have h0 := mod5_class
      ⟨cntMod D 5 0, Nat.lt_succ_of_le (mod5_le_three D 0 (by omega))⟩
      ⟨cntMod D 5 1, Nat.lt_succ_of_le (mod5_le_three D 1 (by omega))⟩
      ⟨cntMod D 5 2, Nat.lt_succ_of_le (mod5_le_three D 2 (by omega))⟩
      ⟨cntMod D 5 3, Nat.lt_succ_of_le (mod5_le_three D 3 (by omega))⟩
      ⟨cntMod D 5 4, Nat.lt_succ_of_le (mod5_le_three D 4 (by omega))⟩
      hsum5 hsq5 hsh5
    rcases h0 with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  rcases hr with ⟨r0, hr0_lt, hr0_eq⟩
  rcases hj with ⟨j0, hj0_eq⟩
  rcases crt_shift_exists r0 j0 hr0_lt with ⟨s, hs3, hs5⟩
  refine ⟨s, ?_⟩
  set D' := D.image (· - s)
  have hcard' : D'.card = 7 := by rw [shift_card, hcard]
  have hdiff' : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D' δ = 3 := by
    intro δ hδ; rw [shift_diff]; exact hdiff δ hδ
  have hm3_0 : cntMod D' 3 0 = 1 := by
    rw [cntMod_shift D s 3 (Or.inl rfl), hs3]; exact hr0_eq
  have hm5_0 : cntMod D' 5 0 = 3 := by
    rw [cntMod_shift D s 5 (Or.inr rfl), hs5]; exact hj0_eq
  have hsub0 : (D'.filter fun x => x.val % 5 = 0) = ({0, 5, 10} : Finset (ZMod 15)) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      have : ∀ z : ZMod 15, z.val % 5 = 0 → z ∈ ({0, 5, 10} : Finset (ZMod 15)) := by decide
      exact this x hm
    · change 3 ≤ cntMod D' 5 0
      omega
  have h0_mem : (0 : ZMod 15) ∈ D' :=
    (Finset.mem_filter.mp (hsub0.symm ▸ (by decide : (0 : ZMod 15) ∈ ({0, 5, 10} : Finset (ZMod 15))))).1
  have h5_mem : (5 : ZMod 15) ∈ D' :=
    (Finset.mem_filter.mp (hsub0.symm ▸ (by decide : (5 : ZMod 15) ∈ ({0, 5, 10} : Finset (ZMod 15))))).1
  have h10_mem : (10 : ZMod 15) ∈ D' :=
    (Finset.mem_filter.mp (hsub0.symm ▸ (by decide : (10 : ZMod 15) ∈ ({0, 5, 10} : Finset (ZMod 15))))).1
  have hmult3_eq : (D'.filter fun x => x.val % 3 = 0) = ({0} : Finset (ZMod 15)) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      subst hx0
      exact Finset.mem_filter.mpr ⟨h0_mem, by decide⟩
    · change cntMod D' 3 0 ≤ 1
      omega
  have hnot_mult3 : ∀ x : ZMod 15, x.val % 3 = 0 → x ≠ 0 → x ∉ D' := by
    intro x hx3 hx0 hmem
    have : x ∈ ({0} : Finset (ZMod 15)) := hmult3_eq ▸ Finset.mem_filter.mpr ⟨hmem, hx3⟩
    exact hx0 (Finset.mem_singleton.mp this)
  have h3_not : (3 : ZMod 15) ∉ D' := hnot_mult3 3 (by decide) (by decide)
  have h6_not : (6 : ZMod 15) ∉ D' := hnot_mult3 6 (by decide) (by decide)
  have h9_not : (9 : ZMod 15) ∉ D' := hnot_mult3 9 (by decide) (by decide)
  have h12_not : (12 : ZMod 15) ∉ D' := hnot_mult3 12 (by decide) (by decide)
  -- Determine b'_j = 1 for j = 1, 2, 3, 4
  have hsum5' : cntMod D' 5 1 + cntMod D' 5 2 + cntMod D' 5 3 + cntMod D' 5 4 = 4 := by
    have := mod5_sum D'; omega
  have hsq5' : cntMod D' 5 1 ^ 2 + cntMod D' 5 2 ^ 2 + cntMod D' 5 3 ^ 2 + cntMod D' 5 4 ^ 2 = 4 := by
    have hs : ∑ δ ∈ ({0, 5, 10} : Finset (ZMod 15)), setDifferenceCount D' δ =
        setDifferenceCount D' 0 + setDifferenceCount D' 5 + setDifferenceCount D' 10 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have hsq := mod5_pairs_eq_sum_sq D'
    rw [sum_diff_eq_pairs, hs, setDiff_zero, hcard', hdiff' 5 (by decide), hdiff' 10 (by decide), hm5_0] at hsq
    omega
  have hall1 : cntMod D' 5 1 = 1 ∧ cntMod D' 5 2 = 1 ∧ cntMod D' 5 3 = 1 ∧ cntMod D' 5 4 = 1 :=
    four_ones (cntMod D' 5 1) (cntMod D' 5 2) (cntMod D' 5 3) (cntMod D' 5 4) hsum5' hsq5'
  -- Helper: from cntMod D' 5 j = 1 and one of the 3 elements excluded, exactly one of the other two is in D'
  have hpair_mem : ∀ (j : ℕ) (a b c : ZMod 15),
      a.val % 5 = j → b.val % 5 = j → c ∉ D' → a ≠ b →
      (∀ z : ZMod 15, z.val % 5 = j → z = a ∨ z = b ∨ z = c) →
      cntMod D' 5 j = 1 →
      (a ∈ D' ∧ b ∉ D') ∨ (a ∉ D' ∧ b ∈ D') := by
    intro j a b c haj hbj hc hab hall hcnt
    have hne : (D'.filter fun x => x.val % 5 = j).Nonempty := by
      apply Finset.card_pos.mp; change 0 < cntMod D' 5 j; omega
    rcases hne with ⟨x, hx⟩
    simp only [Finset.mem_filter] at hx
    rcases hall x hx.2 with rfl | rfl | rfl
    · left
      refine ⟨hx.1, fun hb => ?_⟩
      have hsub : ({x, b} : Finset (ZMod 15)) ⊆ D'.filter fun z => z.val % 5 = j := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx.1, haj⟩
        · exact Finset.mem_filter.mpr ⟨hb, hbj⟩
      have hc2 : 2 ≤ cntMod D' 5 j := (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      omega
    · right
      refine ⟨fun ha => ?_, hx.1⟩
      have hsub : ({a, x} : Finset (ZMod 15)) ⊆ D'.filter fun z => z.val % 5 = j := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha, haj⟩
        · exact Finset.mem_filter.mpr ⟨hx.1, hbj⟩
      have hc2 : 2 ≤ cntMod D' 5 j := (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      omega
    · exact absurd hx.1 hc
  have hp1 := hpair_mem 1 1 11 6 (by decide) (by decide) h6_not (by decide) (by decide) hall1.1
  have hp2 := hpair_mem 2 2 7 12 (by decide) (by decide) h12_not (by decide) (by decide) hall1.2.1
  have hp3 := hpair_mem 3 8 13 3 (by decide) (by decide) h3_not (by decide) (by decide) hall1.2.2.1
  have hp4 := hpair_mem 4 4 14 9 (by decide) (by decide) h9_not (by decide) (by decide) hall1.2.2.2
  have hx15 : ∀ x : ZMod 15,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
      x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by decide
  have hmk : ∃ c1 c2 c3 c4 : Bool, ∀ x : ZMod 15, x ∈ D' ↔ x ∈ mkCand c1 c2 c3 c4 := by
    rcases hp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases hp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
    rcases hp3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;>
    rcases hp4 with ⟨h4a, h4b⟩ | ⟨h4a, h4b⟩
    · refine ⟨true, true, true, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, true, true, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, true, false, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, true, false, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, false, true, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, false, true, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, false, false, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨true, false, false, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, true, true, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, true, true, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, true, false, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, true, false, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, false, true, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, false, true, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, false, false, true, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
    · refine ⟨false, false, false, false, fun x => ?_⟩; rcases hx15 x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h0_mem, h5_mem, h10_mem, h3_not, h6_not, h9_not, h12_not, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, mkCand] <;> decide
  rcases hmk with ⟨c1, c2, c3, c4, hmem_eq⟩
  have hfinset_eq : (mkCand c1 c2 c3 c4).toFinset = D' := by
    ext x; rw [List.mem_toFinset, hmem_eq]
  have hok : candDiffOk c1 c2 c3 c4 = true := by
    unfold candDiffOk
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
    intro δ
    by_cases hδ : δ.val = 0
    · left; exact hδ
    · right
      rw [list_sum_countP_eq_setDiff _ (cand_nodup c1 c2 c3 c4), hfinset_eq]
      exact hdiff' (δ.val : ZMod 15) (by
        intro hz
        have : (δ.val : ZMod 15).val = 0 := by rw [hz]; rfl
        rw [ZMod.val_natCast_of_lt δ.isLt] at this
        exact hδ this)
  rcases cand_unique c1 c2 c3 c4 hok with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left; exact hmem_eq
  · right; exact hmem_eq

/-- The canonical `(15, 7, 3)` Singer difference set `D_0 = {0, 1, 2, 4, 5, 8, 10}`. -/
private def d0Vec : Fin 7 → ZMod 15
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | 5 => 8
  | 6 => 10

private lemma mem_d0_iff (x : ZMod 15) :
    x ∈ mkCand true true true true ↔ ∃ i : Fin 7, d0Vec i = x := by
  decide +revert

private lemma neg_mem_d0_iff (x : ZMod 15) :
    x ∈ mkCand false false false false ↔ ∃ i : Fin 7, d0Vec i = -x := by
  decide +revert

/-- Undirected difference between `d0Vec a` and `d0Vec b` in `{0, 1, ..., 7}`. -/
private def udiff (a b : Fin 7) : ℕ :=
  let d := (d0Vec a - d0Vec b).val
  if d ≤ 7 then d else 15 - d

private lemma udiff_symm (a b : Fin 7) : udiff a b = udiff b a := by
  decide +revert

private def allDistinct7 (d1 d2 d3 d4 d5 d6 d7 : ℕ) : Bool :=
  d1 != d2 && d1 != d3 && d1 != d4 && d1 != d5 && d1 != d6 && d1 != d7 &&
  d2 != d3 && d2 != d4 && d2 != d5 && d2 != d6 && d2 != d7 &&
  d3 != d4 && d3 != d5 && d3 != d6 && d3 != d7 &&
  d4 != d5 && d4 != d6 && d4 != d7 &&
  d5 != d6 && d5 != d7 &&
  d6 != d7

private def validTriCycle (i0 i1 i2 j0 j1 j2 j3 : Fin 7) : Bool :=
  allDistinct7
    (udiff i0 i1) (udiff i1 i2) (udiff i2 i0)
    (udiff j0 j1) (udiff j1 j2) (udiff j2 j3) (udiff j3 j0)

private lemma allDistinct7_iff_nodup (d1 d2 d3 d4 d5 d6 d7 : ℕ) :
    allDistinct7 d1 d2 d3 d4 d5 d6 d7 = true ↔ [d1, d2, d3, d4, d5, d6, d7].Nodup := by
  simp [allDistinct7, List.nodup_cons, Bool.and_eq_true, bne_iff_ne, and_assoc, not_or]

private lemma validTriCycle_iff_nodup (i0 i1 i2 j0 j1 j2 j3 : Fin 7) :
    validTriCycle i0 i1 i2 j0 j1 j2 j3 = true ↔
      [udiff i0 i1, udiff i1 i2, udiff i2 i0,
       udiff j0 j1, udiff j1 j2, udiff j2 j3, udiff j3 j0].Nodup :=
  allDistinct7_iff_nodup ..

private def checkRest (i0 i1 i2 : Fin 7) : Bool :=
  let rem := (List.finRange 7).filter fun x => x != i0 && x != i1 && x != i2
  match rem with
  | [a, b, c, d] =>
    !(validTriCycle i0 i1 i2 a b c d) &&
    !(validTriCycle i0 i1 i2 a b d c) &&
    !(validTriCycle i0 i1 i2 a c b d)
  | _ => false

private lemma checkAll_kernel :
    (List.finRange 7).all (fun i0 =>
      (List.finRange 7).all (fun i1 =>
        (List.finRange 7).all (fun i2 =>
          !(i0 < i1 && i1 < i2) || checkRest i0 i1 i2))) = true := by
  decide

private lemma no_graceful_C3C4_d0_kernel :
    ∀ i0 i1 i2 j0 j1 j2 j3 : Fin 7,
      i0 < i1 → i1 < i2 →
      j0 ≠ i0 → j0 ≠ i1 → j0 ≠ i2 →
      j1 ≠ i0 → j1 ≠ i1 → j1 ≠ i2 →
      j2 ≠ i0 → j2 ≠ i1 → j2 ≠ i2 →
      j3 ≠ i0 → j3 ≠ i1 → j3 ≠ i2 →
      j0 < j1 → j0 < j2 → j1 < j3 →
      j1 ≠ j2 → j2 ≠ j3 →
      validTriCycle i0 i1 i2 j0 j1 j2 j3 = false := by
  intro i0 i1 i2 j0 j1 j2 j3 hi01 hi12
    hj00 hj01' hj02' hj10 hj11 hj12' hj20 hj21 hj22 hj30 hj31 hj32
    hj01 hj02 hj13 hj12 hj23
  have hchk := checkAll_kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  have hrest : checkRest i0 i1 i2 = true := by
    rcases hchk i0 i1 i2 with (h | h) | h
    · exact absurd hi01 h
    · exact absurd hi12 h
    · exact h
  have hrem_mem : ∀ x : Fin 7,
      x ∈ ((List.finRange 7).filter fun y => y != i0 && y != i1 && y != i2) ↔
      (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2) := by
    intro x
    simp [List.mem_filter, List.mem_finRange, Bool.and_eq_true, bne_iff_ne, and_assoc]
  have hrem_sorted :
      ((List.finRange 7).filter fun y => y != i0 && y != i1 && y != i2).Pairwise (· < ·) := by
    exact (List.pairwise_lt_finRange 7).filter _
  have hrem_len :
      ((List.finRange 7).filter fun y => y != i0 && y != i1 && y != i2).length = 4 := by
    have hnd : ((List.finRange 7).filter fun y => y != i0 && y != i1 && y != i2).Nodup :=
      (List.nodup_finRange 7).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.finRange 7).filter fun y => y != i0 && y != i1 && y != i2).toFinset =
        Finset.univ \ {i0, i1, i2} := by
      ext x; simp [and_assoc]
    rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : ({i0, i1, i2} : Finset (Fin 7)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ne_of_lt hi12]
      · simp [ne_of_lt hi01, ne_of_lt (lt_trans hi01 hi12)]
    omega
  set rem := (List.finRange 7).filter fun y => y != i0 && y != i1 && y != i2
  obtain ⟨a, b, c, d, hrem⟩ : ∃ a b c d : Fin 7, rem = [a, b, c, d] := by
    match rem, hrem_len with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have hrem_sorted' : List.Pairwise (· < ·) [a, b, c, d] := hrem ▸ hrem_sorted
  have hrem_mem' : ∀ x : Fin 7, x ∈ [a, b, c, d] ↔ x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 := fun x =>
    (hrem ▸ hrem_mem x)
  have hrest' : checkRest i0 i1 i2 =
      (!(validTriCycle i0 i1 i2 a b c d) &&
       !(validTriCycle i0 i1 i2 a b d c) &&
       !(validTriCycle i0 i1 i2 a c b d)) := by
    unfold checkRest
    change (match rem with
      | [a, b, c, d] => !(validTriCycle i0 i1 i2 a b c d) &&
          !(validTriCycle i0 i1 i2 a b d c) && !(validTriCycle i0 i1 i2 a c b d)
      | _ => false) = _
    rw [hrem]
  rw [hrest'] at hrest
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
  have hab : a < b := by simpa using (List.pairwise_cons.mp hrem_sorted').1 b (by simp)
  have hac : a < c := by simpa using (List.pairwise_cons.mp hrem_sorted').1 c (by simp)
  have had : a < d := by simpa using (List.pairwise_cons.mp hrem_sorted').1 d (by simp)
  have hbc : b < c := by simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_sorted').2).1 c (by simp)
  have hbd : b < d := by simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_sorted').2).1 d (by simp)
  have hcd : c < d := by
    simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_sorted').2).2).1 d (by simp)
  have hj0_in : j0 = a ∨ j0 = b ∨ j0 = c ∨ j0 = d := by
    simpa using (hrem_mem' j0).mpr ⟨hj00, hj01', hj02'⟩
  have hj1_in : j1 = a ∨ j1 = b ∨ j1 = c ∨ j1 = d := by
    simpa using (hrem_mem' j1).mpr ⟨hj10, hj11, hj12'⟩
  have hj2_in : j2 = a ∨ j2 = b ∨ j2 = c ∨ j2 = d := by
    simpa using (hrem_mem' j2).mpr ⟨hj20, hj21, hj22⟩
  have hj3_in : j3 = a ∨ j3 = b ∨ j3 = c ∨ j3 = d := by
    simpa using (hrem_mem' j3).mpr ⟨hj30, hj31, hj32⟩
  have hj0_eq : j0 = a := by
    rcases hj0_in with rfl | rfl | rfl | rfl
    · rfl
    · rcases hj1_in with rfl | rfl | rfl | rfl <;> omega
    · rcases hj1_in with rfl | rfl | rfl | rfl <;> omega
    · rcases hj1_in with rfl | rfl | rfl | rfl <;> omega
  subst hj0_eq
  rcases hj1_in with rfl | rfl | rfl | rfl
  · omega
  · rcases hj2_in with rfl | rfl | rfl | rfl
    · omega
    · omega
    · rcases hj3_in with rfl | rfl | rfl | rfl <;> first | exact hrest.1.1 | omega
    · rcases hj3_in with rfl | rfl | rfl | rfl <;> first | exact hrest.1.2 | omega
  · rcases hj2_in with rfl | rfl | rfl | rfl
    · omega
    · rcases hj3_in with rfl | rfl | rfl | rfl <;> first | exact hrest.2 | omega
    · omega
    · rcases hj3_in with rfl | rfl | rfl | rfl <;> omega
  · rcases hj3_in with rfl | rfl | rfl | rfl <;> omega

private lemma no_graceful_C3C4_d0_idx (p : Fin 7 → Fin 7) (hinj : Function.Injective p)
    (hvalid : validTriCycle (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) = true) : False := by
  have htri_swap : ∀ a b c j0 j1 j2 j3 : Fin 7,
      validTriCycle a b c j0 j1 j2 j3 = validTriCycle b a c j0 j1 j2 j3 := by
    intro a b c j0 j1 j2 j3
    apply Bool.eq_iff_iff.mpr
    simp only [validTriCycle_iff_nodup, udiff_symm b a, udiff_symm a c, udiff_symm c b]
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).nodup_iff
  have htri_rot : ∀ a b c j0 j1 j2 j3 : Fin 7,
      validTriCycle a b c j0 j1 j2 j3 = validTriCycle b c a j0 j1 j2 j3 := by
    intro a b c j0 j1 j2 j3
    apply Bool.eq_iff_iff.mpr
    simp only [validTriCycle_iff_nodup]
    exact ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).nodup_iff
  have hcyc_rot : ∀ a b c j0 j1 j2 j3 : Fin 7,
      validTriCycle a b c j0 j1 j2 j3 = validTriCycle a b c j1 j2 j3 j0 := by
    intro a b c j0 j1 j2 j3
    apply Bool.eq_iff_iff.mpr
    simp only [validTriCycle_iff_nodup]
    refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))).nodup_iff
    exact (List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
        (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))
  have hrev4 : ∀ x1 x2 x3 x4 : ℕ, List.Perm [x1, x2, x3, x4] [x4, x3, x2, x1] := by
    intro x1 x2 x3 x4
    exact ((List.Perm.swap x2 x1 [x3, x4]).trans
      ((List.Perm.cons x2 (List.Perm.swap x3 x1 [x4])).trans
        (List.Perm.cons x2 (List.Perm.cons x3 (List.Perm.swap x4 x1 []))))).trans
      ((List.Perm.swap x3 x2 [x4, x1]).trans
        ((List.Perm.cons x3 (List.Perm.swap x4 x2 [x1])).trans
          (List.Perm.swap x4 x3 [x2, x1])))
  have hcyc_rev : ∀ a b c j0 j1 j2 j3 : Fin 7,
      validTriCycle a b c j0 j1 j2 j3 = validTriCycle a b c j0 j3 j2 j1 := by
    intro a b c j0 j1 j2 j3
    apply Bool.eq_iff_iff.mpr
    simp only [validTriCycle_iff_nodup, udiff_symm j0 j3, udiff_symm j3 j2, udiff_symm j2 j1, udiff_symm j1 j0]
    exact (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (hrev4 _ _ _ _)))).nodup_iff
  -- Directly obtain sorted (i0, i1, i2) and canonical (j0, j1, j2, j3)
  have hne : ∀ u w : Fin 7, u ≠ w → p u ≠ p w := fun u w h => hinj.ne h
  -- First, canonicalize triangle
  have hsort3 : ∀ a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
      ∃ i0 i1 i2 : Fin 7, i0 < i1 ∧ i1 < i2 ∧
        (∀ x : Fin 7, (x = i0 ∨ x = i1 ∨ x = i2) ↔ (x = a ∨ x = b ∨ x = c)) ∧
        (∀ j0 j1 j2 j3 : Fin 7,
          validTriCycle a b c j0 j1 j2 j3 = validTriCycle i0 i1 i2 j0 j1 j2 j3) := by
    intro a b c hab hbc hac
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · exact ⟨a, b, c, h1, h2, fun _ => Iff.rfl, fun _ _ _ _ => rfl⟩
      · have hcb : c < b := lt_of_le_of_ne (not_lt.mp h2) hbc.symm
        by_cases h3 : a < c
        · exact ⟨a, c, b, h3, hcb, fun x => by simp only [or_comm, or_left_comm], fun j0 j1 j2 j3 => by
            rw [htri_rot, htri_swap, htri_rot, htri_rot]⟩
        · have hca : c < a := lt_of_le_of_ne (not_lt.mp h3) hac.symm
          exact ⟨c, a, b, hca, h1, fun x => by simp only [or_comm, or_left_comm], fun j0 j1 j2 j3 => by
            rw [htri_rot, htri_rot]⟩
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
      by_cases h2 : a < c
      · exact ⟨b, a, c, hba, h2, fun x => by simp only [or_comm, or_left_comm], fun j0 j1 j2 j3 => htri_swap a b c j0 j1 j2 j3⟩
      · have hca : c < a := lt_of_le_of_ne (not_lt.mp h2) hac.symm
        by_cases h3 : b < c
        · exact ⟨b, c, a, h3, hca, fun x => by simp only [or_comm, or_left_comm], fun j0 j1 j2 j3 => htri_rot a b c j0 j1 j2 j3⟩
        · have hcb : c < b := lt_of_le_of_ne (not_lt.mp h3) hbc.symm
          exact ⟨c, b, a, hcb, hba, fun x => by simp only [or_comm, or_left_comm], fun j0 j1 j2 j3 => by
            rw [htri_swap, htri_rot, htri_rot]⟩
  -- Next, canonicalize 4-cycle so j0 is minimum and j1 < j3
  have hcanon4 : ∀ i0 i1 i2 a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ j0 j1 j2 j3 : Fin 7,
        j0 < j1 ∧ j0 < j2 ∧ j1 < j3 ∧ j1 ≠ j2 ∧ j2 ≠ j3 ∧
        (∀ x : Fin 7, (x = j0 ∨ x = j1 ∨ x = j2 ∨ x = j3) ↔ (x = a ∨ x = b ∨ x = c ∨ x = d)) ∧
        validTriCycle i0 i1 i2 a b c d = validTriCycle i0 i1 i2 j0 j1 j2 j3 := by
    intro i0 i1 i2 a b c d hab hac had hbc hbd hcd
    have hrot_min : ∃ x0 x1 x2 x3 : Fin 7,
        x0 < x1 ∧ x0 < x2 ∧ x0 < x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
        (∀ x : Fin 7, (x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3) ↔ (x = a ∨ x = b ∨ x = c ∨ x = d)) ∧
        validTriCycle i0 i1 i2 a b c d = validTriCycle i0 i1 i2 x0 x1 x2 x3 := by
      by_cases hab' : a < b <;> by_cases hac' : a < c <;> by_cases had' : a < d
      · exact ⟨a, b, c, d, hab', hac', had', hbc, hbd, hcd, fun _ => Iff.rfl, rfl⟩
      · have hda : d < a := lt_of_le_of_ne (not_lt.mp had') had.symm
        exact ⟨d, a, b, c, hda, lt_trans hda hab', lt_trans hda hac', hab, hac, hbc,
          fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
      · have hca : c < a := lt_of_le_of_ne (not_lt.mp hac') hac.symm
        by_cases hcd' : c < d
        · exact ⟨c, d, a, b, hcd', hca, lt_trans hca hab', had.symm, hbd.symm, hab,
            fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
        · have hdc : d < c := lt_of_le_of_ne (not_lt.mp hcd') hcd.symm
          exact ⟨d, a, b, c, lt_trans hdc hca, lt_trans hdc (lt_trans hca hab'), hdc,
            hab, hac, hbc, fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
      · have hca : c < a := lt_of_le_of_ne (not_lt.mp hac') hac.symm
        have hda : d < a := lt_of_le_of_ne (not_lt.mp had') had.symm
        by_cases hcd' : c < d
        · exact ⟨c, d, a, b, hcd', hca, lt_trans hca hab', had.symm, hbd.symm, hab,
            fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
        · have hdc : d < c := lt_of_le_of_ne (not_lt.mp hcd') hcd.symm
          exact ⟨d, a, b, c, hda, lt_trans hda hab', hdc, hab, hac, hbc,
            fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab') hab.symm
        by_cases hbd' : b < d
        · by_cases hbc' : b < c
          · exact ⟨b, c, d, a, hbc', hbd', hba, hcd, hac.symm, had.symm,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot]⟩
          · have hcb : c < b := lt_of_le_of_ne (not_lt.mp hbc') hbc.symm
            exact ⟨c, d, a, b, lt_trans hcb hbd', lt_trans hcb hba, hcb,
              had.symm, hbd.symm, hab, fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
        · have hdb : d < b := lt_of_le_of_ne (not_lt.mp hbd') hbd.symm
          by_cases hdc' : d < c
          · exact ⟨d, a, b, c, lt_trans hdb hba, hdb, hdc', hab, hac, hbc,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
          · have hcd' : c < d := lt_of_le_of_ne (not_lt.mp hdc') hcd
            exact ⟨c, d, a, b, hcd', lt_trans hcd' (lt_trans hdb hba), lt_trans hcd' hdb,
              had.symm, hbd.symm, hab, fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab') hab.symm
        have hda : d < a := lt_of_le_of_ne (not_lt.mp had') had.symm
        by_cases hbc' : b < c
        · by_cases hbd' : b < d
          · exact ⟨b, c, d, a, hbc', hbd', hba, hcd, hac.symm, had.symm,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot]⟩
          · have hdb : d < b := lt_of_le_of_ne (not_lt.mp hbd') hbd.symm
            exact ⟨d, a, b, c, hda, hdb, lt_trans hdb hbc', hab, hac, hbc,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
        · have hcb : c < b := lt_of_le_of_ne (not_lt.mp hbc') hbc.symm
          by_cases hcd' : c < d
          · exact ⟨c, d, a, b, hcd', lt_trans hcb hba, hcb, had.symm, hbd.symm, hab,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
          · have hdc : d < c := lt_of_le_of_ne (not_lt.mp hcd') hcd.symm
            exact ⟨d, a, b, c, hda, lt_trans hdc hcb, hdc, hab, hac, hbc,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab') hab.symm
        have hca : c < a := lt_of_le_of_ne (not_lt.mp hac') hac.symm
        by_cases hbc' : b < c
        · exact ⟨b, c, d, a, hbc', lt_trans hba had', hba, hcd, hac.symm, had.symm,
            fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot]⟩
        · have hcb : c < b := lt_of_le_of_ne (not_lt.mp hbc') hbc.symm
          exact ⟨c, d, a, b, lt_trans hca had', hca, hcb, had.symm, hbd.symm, hab,
            fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab') hab.symm
        have hca : c < a := lt_of_le_of_ne (not_lt.mp hac') hac.symm
        have hda : d < a := lt_of_le_of_ne (not_lt.mp had') had.symm
        by_cases hbc' : b < c
        · by_cases hbd' : b < d
          · exact ⟨b, c, d, a, hbc', hbd', hba, hcd, hac.symm, had.symm,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot]⟩
          · have hdb : d < b := lt_of_le_of_ne (not_lt.mp hbd') hbd.symm
            exact ⟨d, a, b, c, hda, hdb, lt_trans hdb hbc', hab, hac, hbc,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
        · have hcb : c < b := lt_of_le_of_ne (not_lt.mp hbc') hbc.symm
          by_cases hcd' : c < d
          · exact ⟨c, d, a, b, hcd', hca, hcb, had.symm, hbd.symm, hab,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot]⟩
          · have hdc : d < c := lt_of_le_of_ne (not_lt.mp hcd') hcd.symm
            exact ⟨d, a, b, c, hda, lt_trans hdc hcb, hdc, hab, hac, hbc,
              fun x => by simp only [or_comm, or_left_comm], by rw [hcyc_rot, hcyc_rot, hcyc_rot]⟩
    rcases hrot_min with ⟨x0, x1, x2, x3, hx01, hx02, hx03, hx12, hx13, hx23, hmemx, heqx⟩
    by_cases h13 : x1 < x3
    · exact ⟨x0, x1, x2, x3, hx01, hx02, h13, hx12, hx23, hmemx, heqx⟩
    · have h31 : x3 < x1 := lt_of_le_of_ne (not_lt.mp h13) hx13.symm
      exact ⟨x0, x3, x2, x1, hx03, hx02, h31, hx23.symm, hx12.symm,
        fun x => by rw [← hmemx]; simp only [or_comm, or_left_comm], heqx.trans (hcyc_rev i0 i1 i2 x0 x1 x2 x3)⟩
  rcases hsort3 (p 0) (p 1) (p 2)
    (hne 0 1 (by decide)) (hne 1 2 (by decide)) (hne 0 2 (by decide)) with
    ⟨i0, i1, i2, hi01, hi12, hmem_i, heq_i⟩
  rcases hcanon4 i0 i1 i2 (p 3) (p 4) (p 5) (p 6)
    (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 3 6 (by decide))
    (hne 4 5 (by decide)) (hne 4 6 (by decide)) (hne 5 6 (by decide)) with
    ⟨j0, j1, j2, j3, hj01, hj02, hj13, hj12, hj23, hmem_j, heq_j⟩
  have hnot_i : ∀ x : Fin 7, (x = p 3 ∨ x = p 4 ∨ x = p 5 ∨ x = p 6) →
      x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 := by
    intro x hx
    have hnotp : ¬(x = p 0 ∨ x = p 1 ∨ x = p 2) := by
      rcases hx with rfl | rfl | rfl | rfl <;>
      rintro (h | h | h) <;>
      exact absurd (hinj h) (by decide)
    have hnoti : ¬(x = i0 ∨ x = i1 ∨ x = i2) := mt (hmem_i x).mp hnotp
    exact ⟨fun h => hnoti (Or.inl h), fun h => hnoti (Or.inr (Or.inl h)), fun h => hnoti (Or.inr (Or.inr h))⟩
  have hj0_ni := hnot_i j0 ((hmem_j j0).mp (Or.inl rfl))
  have hj1_ni := hnot_i j1 ((hmem_j j1).mp (Or.inr (Or.inl rfl)))
  have hj2_ni := hnot_i j2 ((hmem_j j2).mp (Or.inr (Or.inr (Or.inl rfl))))
  have hj3_ni := hnot_i j3 ((hmem_j j3).mp (Or.inr (Or.inr (Or.inr rfl))))
  have hfalse := no_graceful_C3C4_d0_kernel i0 i1 i2 j0 j1 j2 j3 hi01 hi12
    hj0_ni.1 hj0_ni.2.1 hj0_ni.2.2
    hj1_ni.1 hj1_ni.2.1 hj1_ni.2.2
    hj2_ni.1 hj2_ni.2.1 hj2_ni.2.2
    hj3_ni.1 hj3_ni.2.1 hj3_ni.2.2
    hj01 hj02 hj13 hj12 hj23
  rw [heq_i, heq_j] at hvalid
  exact absurd (hvalid.symm.trans hfalse) (by decide)

private lemma no_graceful_C3C4_d0 (h : Fin 7 → ZMod 15) (hinj : Function.Injective h)
    (hmem : ∀ u, h u ∈ mkCand true true true true)
    (hgrace : ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount adjC3C4 h δ = 1) : False := by
  have hex : ∀ u : Fin 7, ∃ i : Fin 7, d0Vec i = h u := fun u => (mem_d0_iff (h u)).mp (hmem u)
  choose p hp using hex
  have hpinj : Function.Injective p := by
    intro u w heq
    apply hinj
    rw [← hp u, ← hp w, heq]
  -- Show all 7 undirected edge differences are pairwise distinct
  have hdist : ∀ u1 w1 u2 w2 : Fin 7,
      adjC3C4 u1 w1 = true → adjC3C4 u2 w2 = true →
      ¬((u1 = u2 ∧ w1 = w2) ∨ (u1 = w2 ∧ w1 = u2)) →
      udiff (p u1) (p w1) ≠ udiff (p u2) (p w2) := by
    intro u1 w1 u2 w2 ha1 ha2 hneq heq_u
    have hsame : ∀ a b c d : Fin 7,
        udiff a b = udiff c d →
        d0Vec a - d0Vec b = d0Vec c - d0Vec d ∨ d0Vec a - d0Vec b = d0Vec d - d0Vec c := by
      decide
    have hne1 : u1 ≠ w1 := by
      intro heq; subst heq
      have hirr : ∀ x : Fin 7, adjC3C4 x x = false := by decide
      rw [hirr] at ha1; cases ha1
    have hδ : h u1 - h w1 ≠ 0 := by
      intro hz; exact hne1 (hinj (sub_eq_zero.mp hz))
    have h1 := hgrace (h u1 - h w1) hδ
    have hp1_mem : (u1, w1) ∈ ((Finset.univ.product Finset.univ).filter
        fun q : Fin 7 × Fin 7 => adjC3C4 q.1 q.2 = true ∧ h q.1 - h q.2 = h u1 - h w1) := by
      simp [ha1]
    rcases hsame (p u1) (p w1) (p u2) (p w2) heq_u with hdiff_eq | hdiff_eq
    · have hp2_mem : (u2, w2) ∈ ((Finset.univ.product Finset.univ).filter
          fun q : Fin 7 × Fin 7 => adjC3C4 q.1 q.2 = true ∧ h q.1 - h q.2 = h u1 - h w1) := by
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ha2]
        rw [← hp u1, ← hp w1, ← hp u2, ← hp w2]; exact hdiff_eq.symm
      have hpair_ne : (u1, w1) ≠ (u2, w2) := by
        intro heq; exact hneq (Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
      have hc2 : 2 ≤ edgeDifferenceCount adjC3C4 h (h u1 - h w1) :=
        (Finset.card_pair hpair_ne).symm.trans_le
          (Finset.card_le_card (Finset.insert_subset hp1_mem (Finset.singleton_subset_iff.mpr hp2_mem)))
      omega
    · have ha2' : adjC3C4 w2 u2 = true := by
        have : ∀ x y : Fin 7, adjC3C4 x y = adjC3C4 y x := by decide
        rw [this]; exact ha2
      have hp2_mem : (w2, u2) ∈ ((Finset.univ.product Finset.univ).filter
          fun q : Fin 7 × Fin 7 => adjC3C4 q.1 q.2 = true ∧ h q.1 - h q.2 = h u1 - h w1) := by
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ha2']
        rw [← hp u1, ← hp w1, ← hp u2, ← hp w2]; exact hdiff_eq.symm
      have hpair_ne : (u1, w1) ≠ (w2, u2) := by
        intro heq; exact hneq (Or.inr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
      have hc2 : 2 ≤ edgeDifferenceCount adjC3C4 h (h u1 - h w1) :=
        (Finset.card_pair hpair_ne).symm.trans_le
          (Finset.card_le_card (Finset.insert_subset hp1_mem (Finset.singleton_subset_iff.mpr hp2_mem)))
      omega
  have hvalid : validTriCycle (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) = true := by
    simp only [validTriCycle, allDistinct7, Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hdist 0 1 1 2 (by decide) (by decide) (by decide),
      hdist 0 1 2 0 (by decide) (by decide) (by decide)⟩,
      hdist 0 1 3 4 (by decide) (by decide) (by decide)⟩,
      hdist 0 1 4 5 (by decide) (by decide) (by decide)⟩,
      hdist 0 1 5 6 (by decide) (by decide) (by decide)⟩,
      hdist 0 1 6 3 (by decide) (by decide) (by decide)⟩,
      hdist 1 2 2 0 (by decide) (by decide) (by decide)⟩,
      hdist 1 2 3 4 (by decide) (by decide) (by decide)⟩,
      hdist 1 2 4 5 (by decide) (by decide) (by decide)⟩,
      hdist 1 2 5 6 (by decide) (by decide) (by decide)⟩,
      hdist 1 2 6 3 (by decide) (by decide) (by decide)⟩,
      hdist 2 0 3 4 (by decide) (by decide) (by decide)⟩,
      hdist 2 0 4 5 (by decide) (by decide) (by decide)⟩,
      hdist 2 0 5 6 (by decide) (by decide) (by decide)⟩,
      hdist 2 0 6 3 (by decide) (by decide) (by decide)⟩,
      hdist 3 4 4 5 (by decide) (by decide) (by decide)⟩,
      hdist 3 4 5 6 (by decide) (by decide) (by decide)⟩,
      hdist 3 4 6 3 (by decide) (by decide) (by decide)⟩,
      hdist 4 5 5 6 (by decide) (by decide) (by decide)⟩,
      hdist 4 5 6 3 (by decide) (by decide) (by decide)⟩,
      hdist 5 6 6 3 (by decide) (by decide) (by decide)⟩
  exact no_graceful_C3C4_d0_idx p hpinj hvalid

private lemma edgeDiff_shift (adj : Fin 7 → Fin 7 → Bool) (f : Fin 7 → ZMod 15) (s δ : ZMod 15) :
    edgeDifferenceCount adj (fun u => f u - s) δ = edgeDifferenceCount adj f δ := by
  unfold edgeDifferenceCount
  congr 1; ext p
  simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  have : f p.1 - s - (f p.2 - s) = f p.1 - f p.2 := by ring
  rw [this]

private lemma edgeDiff_neg (adj : Fin 7 → Fin 7 → Bool) (f : Fin 7 → ZMod 15) (δ : ZMod 15) :
    edgeDifferenceCount adj (fun u => -f u) δ = edgeDifferenceCount adj f (-δ) := by
  unfold edgeDifferenceCount
  congr 1; ext p
  simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    have : f p.1 - f p.2 = -(-f p.1 - -f p.2) := by ring
    rw [this, h]
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    have : -f p.1 - -f p.2 = -(f p.1 - f p.2) := by ring
    rw [this, h, neg_neg]

end Arxiv190703194C2Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_03194_c2.main) := by
  intro hmain
  have h := hmain (ZMod 2) 2 4 2 (ZMod.card 2) (by decide) (by decide)
    Arxiv190703194C2Proof.adjComp
    Arxiv190703194C2Proof.adjComp_irrefl
    Arxiv190703194C2Proof.adjComp_symm
    Arxiv190703194C2Proof.adjComp_connected
    Arxiv190703194C2Proof.adjComp_deg
  rcases h with ⟨D0, f0, hSinger, hinj, hmem, hgrace⟩
  let D : Finset (ZMod 15) := D0
  let f : Fin 7 → ZMod 15 := f0
  have hcard : D.card = 7 := hSinger.1
  have hdiff : ∀ δ : ZMod 15, δ ≠ 0 → OMA.S_arxiv_1907_03194_c2.setDifferenceCount D δ = 3 :=
    hSinger.2.1
  have hc3c4 := Arxiv190703194C2Proof.edgeDiff_C3C4_eq_one D hcard hdiff f hinj hmem hgrace
  rcases Arxiv190703194C2Proof.diff15_classify D hcard hdiff with ⟨s, hs_pos | hs_neg⟩
  · let g : Fin 7 → ZMod 15 := fun u => f u - s
    have hginj : Function.Injective g := fun a b hab => hinj (sub_left_inj.mp hab)
    have hgmem : ∀ u, g u ∈ Arxiv190703194C2Proof.mkCand true true true true := by
      intro u
      exact (hs_pos (g u)).mp (Finset.mem_image_of_mem (· - s) (hmem u))
    have hggrace : ∀ δ : ZMod 15, δ ≠ 0 →
        OMA.S_arxiv_1907_03194_c2.edgeDifferenceCount Arxiv190703194C2Proof.adjC3C4 g δ = 1 := by
      intro δ hδ
      rw [Arxiv190703194C2Proof.edgeDiff_shift]
      exact hc3c4 δ hδ
    exact Arxiv190703194C2Proof.no_graceful_C3C4_d0 g hginj hgmem hggrace
  · let g : Fin 7 → ZMod 15 := fun u => -(f u - s)
    have hginj : Function.Injective g := fun a b hab => hinj (sub_left_inj.mp (neg_injective hab))
    have hgmem : ∀ u, g u ∈ Arxiv190703194C2Proof.mkCand true true true true := by
      intro u
      have h1 : f u - s ∈ Arxiv190703194C2Proof.mkCand false false false false :=
        (hs_neg (f u - s)).mp (Finset.mem_image_of_mem (· - s) (hmem u))
      rcases (Arxiv190703194C2Proof.neg_mem_d0_iff (f u - s)).mp h1 with ⟨i, hi⟩
      exact (Arxiv190703194C2Proof.mem_d0_iff (g u)).mpr ⟨i, hi⟩
    have hggrace : ∀ δ : ZMod 15, δ ≠ 0 →
        OMA.S_arxiv_1907_03194_c2.edgeDifferenceCount Arxiv190703194C2Proof.adjC3C4 g δ = 1 := by
      intro δ hδ
      rw [Arxiv190703194C2Proof.edgeDiff_neg, Arxiv190703194C2Proof.edgeDiff_shift]
      exact hc3c4 (-δ) (neg_ne_zero.mpr hδ)
    exact Arxiv190703194C2Proof.no_graceful_C3C4_d0 g hginj hgmem hggrace
