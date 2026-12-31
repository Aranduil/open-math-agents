import OMAReductions.R_e_pseudosegment_cutting_R1
import Mathlib

open OMA.S_e_pseudosegment_cutting

namespace OMA.P_e_pseudosegment_cutting_R1_H2

lemma angle_eq_or_wrap (C : OMA.S_e_pseudosegment_cutting.Circle)
    (hr : C.radius ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2 * Real.pi) (he : C.point x = C.point y) :
    x = y ∨ (x = 0 ∧ y = 2 * Real.pi) := by
  unfold OMA.S_e_pseudosegment_cutting.Circle.point at he
  have hc : Real.cos x = Real.cos y :=
    mul_left_cancel₀ hr (add_left_cancel (congrArg Prod.fst he))
  have hs : Real.sin x = Real.sin y :=
    mul_left_cancel₀ hr (add_left_cancel (congrArg Prod.snd he))
  have hcos : Real.cos (y - x) = 1 := by
    rw [Real.cos_sub, hc, hs]
    nlinarith [Real.sin_sq_add_cos_sq y]
  rcases hxy.eq_or_lt with h | h
  · exact Or.inl h
  by_cases hw : y - x = 2 * Real.pi
  · exact Or.inr ⟨by linarith, by linarith⟩
  have hlt : y - x < 2 * Real.pi := lt_of_le_of_ne (by linarith) hw
  have hp : 0 < Real.sin ((y - x) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith only [hlt])
  have hd := Real.cos_two_mul ((y - x) / 2)
  rw [show 2 * ((y - x) / 2) = y - x by ring, hcos] at hd
  exfalso
  nlinarith [Real.sin_sq_add_cos_sq ((y - x) / 2), sq_pos_of_pos hp]

lemma ordered_arcs (C : OMA.S_e_pseudosegment_cutting.Circle)
    {a b c d : ℝ} (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 2 * Real.pi)
    (hab : b - a ≤ 2 * Real.pi / 3) (hcd : d - c ≤ 2 * Real.pi / 3) :
    (C.arc a b ∩ C.arc c d).Subsingleton := by
  by_cases hr : C.radius = 0
  · rintro p ⟨⟨x, _, _, px⟩, _⟩ q ⟨⟨y, _, _, qy⟩, _⟩
    rw [px, qy]
    simp [OMA.S_e_pseudosegment_cutting.Circle.point, hr]
  have classify (p : ℝ × ℝ) (hp : p ∈ C.arc a b ∩ C.arc c d) :
      (b = c ∧ p = C.point b) ∨
      (a = 0 ∧ d = 2 * Real.pi ∧ p = C.point 0) := by
    obtain ⟨⟨x, ax, xb, px⟩, ⟨y, cy, yd, py⟩⟩ := hp
    rcases angle_eq_or_wrap C hr (ha.trans ax) (xb.trans (hbc.trans cy))
        (yd.trans hd) (px.symm.trans py) with h | ⟨h, h'⟩
    · exact Or.inl ⟨by linarith, px.trans (congrArg C.point (by linarith : x = b))⟩
    · exact Or.inr ⟨by linarith, by linarith, px.trans (congrArg C.point h)⟩
  intro p hp q hq
  rcases classify p hp with ⟨h, hp'⟩ | ⟨h, h', hp'⟩ <;>
    rcases classify q hq with ⟨g, hq'⟩ | ⟨g, g', hq'⟩
  · exact hp'.trans hq'.symm
  · exfalso; linarith [Real.pi_pos]
  · exfalso; linarith [Real.pi_pos]
  · exact hp'.trans hq'.symm

lemma short_gap {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2 * Real.pi)
    (h₁ : ¬ (a < 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < b))
    (h₂ : ¬ (a < 4 * Real.pi / 3 ∧ 4 * Real.pi / 3 < b)) :
    b - a ≤ 2 * Real.pi / 3 := by
  by_cases h : a < 2 * Real.pi / 3
  · have := le_of_not_gt (fun g => h₁ ⟨h, g⟩)
    linarith
  by_cases g : a < 4 * Real.pi / 3
  · have := le_of_not_gt (fun k => h₂ ⟨g, k⟩)
    linarith
  linarith

end OMA.P_e_pseudosegment_cutting_R1_H2

open OMA.P_e_pseudosegment_cutting_R1_H2 in
theorem OMA.solution : OMA.R_e_pseudosegment_cutting_R1.H2 := by
  unfold OMA.R_e_pseudosegment_cutting_R1.H2
  intro C M hM
  let G : Finset ℝ := {0, 2 * Real.pi / 3, 4 * Real.pi / 3}
  let S := M ∪ G
  have h₁ : (0 : ℝ) < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have h₂ : 2 * Real.pi / 3 < 4 * Real.pi / 3 := by linarith [Real.pi_pos]
  have h₃ : 4 * Real.pi / 3 < 2 * Real.pi := by linarith [Real.pi_pos]
  have gc : G.card = 3 := by
    simp [G, h₁.ne, h₂.ne, (h₁.trans h₂).ne]
  have low : 3 ≤ S.card := by
    rw [← gc]
    exact Finset.card_le_card (Finset.subset_union_right)
  have high : S.card ≤ M.card + 3 := by
    rw [← gc]
    exact Finset.card_union_le M G
  have bounds (t : ℝ) (ht : t ∈ S) : 0 ≤ t ∧ t < 2 * Real.pi := by
    rcases Finset.mem_union.mp ht with hm | hg
    · exact ⟨(hM t hm).1.le, (hM t hm).2⟩
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> constructor <;> linarith
  let D : CircleCut := {
    count := S.card
    three_le := low
    angle := S.orderEmbOfFin rfl
    angle_nonneg := fun i => (bounds _ (Finset.orderEmbOfFin_mem S rfl i)).1
    angle_lt_two_pi := fun i => (bounds _ (Finset.orderEmbOfFin_mem S rfl i)).2
    angle_strictMono := (S.orderEmbOfFin rfl).strictMono }
  have covers (t : ℝ) (ht : t ∈ S) : ∃ i : Fin D.count, D.angle i = t := by
    change t ∈ Set.range ⇑(S.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact ht
  have first : D.angle ⟨0, by have := D.three_le; omega⟩ = 0 := by
    obtain ⟨i, hi⟩ := covers 0 (by simp [S, G])
    apply le_antisymm _ (D.angle_nonneg _)
    rw [← hi]
    exact D.angle_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  let B (i : Fin D.count) : ℝ :=
    if h : i.val + 1 < D.count then D.angle ⟨i.val + 1, h⟩ else 2 * Real.pi
  have piece (i : Fin D.count) : D.piece C i = C.arc (D.angle i) (B i) := by
    unfold CircleCut.piece B
    simp only [first, zero_add]
  have increasing (i : Fin D.count) : D.angle i < B i := by
    unfold B
    split
    · exact D.angle_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    · exact D.angle_lt_two_pi i
  have upper (i : Fin D.count) : B i ≤ 2 * Real.pi := by
    unfold B
    split
    · exact (D.angle_lt_two_pi _).le
    · exact le_rfl
  have ordered (i k : Fin D.count) (hik : i < k) : B i ≤ D.angle k := by
    have hv : i.val + 1 ≤ k.val := hik
    have hl : i.val + 1 < D.count := lt_of_le_of_lt hv k.isLt
    unfold B
    rw [dif_pos hl]
    exact D.angle_strictMono.monotone (Fin.mk_le_mk.mpr hv)
  have clear (i : Fin D.count) (t : ℝ) (ht : t ∈ S) :
      ¬ (D.angle i < t ∧ t < B i) := by
    obtain ⟨k, rfl⟩ := covers t ht
    rintro ⟨h, g⟩
    exact (not_lt_of_ge (ordered i k (D.angle_strictMono.lt_iff_lt.mp h))) g
  have width (i : Fin D.count) : B i - D.angle i ≤ 2 * Real.pi / 3 := by
    apply short_gap (D.angle_nonneg i) (upper i)
    · exact clear i _ (by simp [S, G])
    · exact clear i _ (by simp [S, G])
  refine ⟨D, high, ?_, ?_⟩
  · intro i
    refine ⟨D.angle i, B i, D.angle_nonneg i, increasing i, upper i, width i, piece i, ?_⟩
    rintro ⟨t, ht, h⟩
    exact clear i t (Finset.mem_union_left _ ht) h
  · intro i k hne
    rw [piece i, piece k]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ordered_arcs C (D.angle_nonneg i) (ordered i k h) (upper k) (width i) (width k)
    · rw [Set.inter_comm]
      exact ordered_arcs C (D.angle_nonneg k) (ordered k i h) (upper i) (width k) (width i)