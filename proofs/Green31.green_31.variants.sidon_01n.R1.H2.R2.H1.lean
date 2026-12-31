import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1_H2_R2
import Mathlib

/-!
Round one inclusion probability at a time. The expected number of selected
   vertices minus the expected number of complete edges is affine in each
   coordinate. Removing one vertex per remaining edge then suffices. -/

open Finset

namespace SidonSelection

variable {α : Type} [DecidableEq α]

private def score (S : Finset α) (E : Finset (Finset α)) (f : α → ℚ) : ℚ :=
  (∑ x ∈ S, f x) - ∑ e ∈ E, ∏ x ∈ e, f x

private theorem improve (S : Finset α) (E : Finset (Finset α)) (f : α → ℚ)
    (x : α) (hx : 0 ≤ f x ∧ f x ≤ 1) :
    ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
      score S E f ≤ score S E (fun y => if y = x then t else f y) := by
  let g := fun (t : ℚ) (y : α) => if y = x then t else f y
  have hv (y : α) : f y = (1 - f x) * g 0 y + f x * g 1 y := by
    by_cases h : y = x <;> simp [g, h]
    ring
  have hp (e : Finset α) : (∏ y ∈ e, f y) =
      (1 - f x) * (∏ y ∈ e, g 0 y) + f x * (∏ y ∈ e, g 1 y) := by
    have same (A : Finset α) (ha : x ∉ A) (t : ℚ) :
        (∏ y ∈ A, g t y) = ∏ y ∈ A, f y := by
      apply prod_congr rfl
      intro y hy
      exact if_neg (show y ≠ x by rintro rfl; contradiction)
    by_cases h : x ∈ e
    · rw [← mul_prod_erase e f h, ← mul_prod_erase e (g 0) h,
        ← mul_prod_erase e (g 1) h, same _ (notMem_erase _ _) 0,
        same _ (notMem_erase _ _) 1]
      simp [g]
    · rw [same e h 0, same e h 1]
      ring
  have heq : score S E f = (1 - f x) * score S E (g 0) + f x * score S E (g 1) := by
    unfold score
    rw [sum_congr (s₂ := S) rfl (fun y _ => hv y),
        sum_congr (s₂ := E) rfl (fun e _ => hp e)]
    simp only [sum_add_distrib, ← mul_sum]
    ring
  rcases le_total (score S E (g 0)) (score S E (g 1)) with h | h
  · refine ⟨1, Or.inr rfl, ?_⟩
    rw [heq]
    exact (show _ ≤ score S E (g 1) by nlinarith [hx.2])
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [heq]
    exact (show _ ≤ score S E (g 0) by nlinarith [hx.1])

private theorem roundAll (S : Finset α) (E : Finset (Finset α)) (R : Finset α)
    (f : α → ℚ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∃ g : α → ℚ, score S E f ≤ score S E g ∧ (∀ y ∈ R, g y = 0 ∨ g y = 1) ∧
      ∀ y ∉ R, g y = f y := by
  induction R using Finset.induction_on generalizing f with
  | empty => exact ⟨f, le_rfl, by simp, by simp⟩
  | @insert x R hx ih =>
    obtain ⟨t, ht, hi⟩ := improve S E f x (hf x)
    let u : α → ℚ := fun y => if y = x then t else f y
    have hu (y : α) : 0 ≤ u y ∧ u y ≤ 1 := by
      unfold u
      split
      · rcases ht with h | h <;> simp [h]
      · exact hf y
    obtain ⟨g, hg, hr, ha⟩ := ih u hu
    refine ⟨g, hi.trans hg, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · simpa [ha _ hx, u] using ht
      · exact hr y h
    · intro y hy
      simp only [mem_insert, not_or] at hy
      rw [ha y hy.2]
      exact if_neg hy.1

private theorem removeEdges (U : Finset α) (E : Finset (Finset α))
    (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ T ⊆ U, (∀ e ∈ E, ¬ e ⊆ T) ∧
      U.card ≤ T.card + ∑ e ∈ E, if e ⊆ U then 1 else 0 := by
  induction E using Finset.induction_on with
  | empty => exact ⟨U, Subset.rfl, by simp, by simp⟩
  | @insert e E he ih =>
    obtain ⟨T, hT, hfree, hsize⟩ := ih (fun d hd => hne d (mem_insert_of_mem hd))
    rw [sum_insert he]
    by_cases h : e ⊆ T
    · obtain ⟨x, hx⟩ := hne e (mem_insert_self _ _)
      refine ⟨T.erase x, (erase_subset _ _).trans hT, ?_, ?_⟩
      · intro d hd hdT
        rcases mem_insert.mp hd with rfl | hd
        · exact notMem_erase _ _ (hdT hx)
        · exact hfree d hd (hdT.trans (erase_subset _ _))
      · rw [if_pos (h.trans hT), card_erase_of_mem (h hx)]
        have := card_pos.mpr (show T.Nonempty from ⟨x, h hx⟩)
        omega
    · refine ⟨T, hT, ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact h
        · exact hfree d hd
      · exact hsize.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)

private theorem binaryScore (S : Finset α) (E : Finset (Finset α))
    (hedges : ∀ e ∈ E, e ⊆ S ∧ e.card = 4)
    (g : α → ℚ) (hg : ∀ x ∈ S, g x = 0 ∨ g x = 1) :
    ∃ T ⊆ S, (∀ e ∈ E, ¬ e ⊆ T) ∧ score S E g ≤ T.card := by
  let U := S.filter fun x => g x = 1
  have hu : U ⊆ S := filter_subset _ _
  have hv : (∑ x ∈ S, g x) = (U.card : ℚ) := by
    calc
      _ = ∑ x ∈ S, if g x = 1 then (1:ℚ) else 0 := by
        apply sum_congr rfl
        intro x hx
        rcases hg x hx with h | h <;> simp [h]
      _ = (U.card : ℚ) := sum_boole _ _
  have hprod (e : Finset α) (he : e ∈ E) :
      (∏ x ∈ e, g x) = if e ⊆ U then (1:ℚ) else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun x hx => (mem_filter.mp (h hx)).2
    · rename_i h
      by_contra hne
      apply h
      intro x hx
      have hxs := (hedges e he).1 hx
      exact mem_filter.mpr ⟨hxs, (hg x hxs).resolve_left fun hz => hne (prod_eq_zero hx hz)⟩
  obtain ⟨T, ht, hfree, hsize⟩ := removeEdges U E fun e he =>
    card_pos.mp (by rw [(hedges e he).2]; decide)
  refine ⟨T, ht.trans hu, hfree, ?_⟩
  unfold score
  rw [hv, sum_congr rfl hprod, sub_le_iff_le_add]
  exact_mod_cast hsize

end SidonSelection

open SidonSelection

theorem OMA.solution : OMA.R_Green31_green_31_variants_sidon_01n_R1_H2_R2.H1 := by
  intro α inst S E p q hp hpq hedges
  have hq : (0:ℚ) < q := by exact_mod_cast (hp.trans_le hpq)
  let r : ℚ := p / (q:ℚ)
  have hr : 0 ≤ r ∧ r ≤ 1 := by
    unfold r
    exact ⟨by positivity, (div_le_one hq).mpr (by exact_mod_cast hpq)⟩
  obtain ⟨g, himp, hg, _⟩ := roundAll S E S (fun _ => r) (fun _ => hr)
  obtain ⟨T, hT, hfree, ht⟩ := binaryScore S E hedges g hg
  refine ⟨T, hT, hfree, ?_⟩
  have hs := himp.trans ht
  have hprod : (∑ e ∈ E, ∏ _ ∈ e, r) = (E.card : ℚ) * r ^ 4 := by
    calc
      _ = ∑ _ ∈ E, r ^ 4 := by
        apply sum_congr rfl
        intro e he
        rw [prod_const, (hedges e he).2]
      _ = _ := by simp
  unfold score at hs
  rw [hprod, sum_const, nsmul_eq_mul] at hs
  unfold r at hs
  have h : (p:ℚ) * q ^ 3 * S.card ≤ (p:ℚ) ^ 4 * E.card + (q:ℚ) ^ 4 * T.card := by
    field_simp at hs
    linarith only [hs]
  exact_mod_cast h
