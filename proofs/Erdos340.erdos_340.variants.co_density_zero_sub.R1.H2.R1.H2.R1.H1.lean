import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1_H2_R1.H1 := by
  intro A sid h
  let B := (A ×ˢ range h).image (fun p => p.1 + p.2)
  let F := fun x => (range h).filter (fun i => ∃ a ∈ A, a + i = x)
  let hit := fun p : ℕ × ℕ => ∃ a ∈ A, ∃ b ∈ A, a + p.1 = b + p.2
  let D := (range h).offDiag
  have uniq {i j x y : ℕ} (ne : i ≠ j)
      (hx : (i, j) ∈ (F x).offDiag) (hy : (i, j) ∈ (F y).offDiag) : x = y := by
    obtain ⟨ix, jx, _⟩ := mem_offDiag.mp hx
    obtain ⟨iy, jy, _⟩ := mem_offDiag.mp hy
    obtain ⟨a, ha, hax⟩ := (mem_filter.mp ix).2
    obtain ⟨b, hb, hbx⟩ := (mem_filter.mp jx).2
    obtain ⟨c, hc, hcy⟩ := (mem_filter.mp iy).2
    obtain ⟨d, hd, hdy⟩ := (mem_filter.mp jy).2
    dsimp only at hax hbx hcy hdy
    rcases sid a ha c hc d hd b hb (by omega) with e | e <;> omega
  have fiber (p : ℕ × ℕ) (hp : p ∈ D) :
      (B.filter (fun x => p ∈ (F x).offDiag)).card = if hit p then 1 else 0 := by
    rcases p with ⟨i, j⟩
    obtain ⟨hi, hj, ne⟩ := mem_offDiag.mp hp
    split
    next yes =>
      obtain ⟨a, ha, b, hb, eq⟩ := yes
      have witness : (i, j) ∈ (F (a + i)).offDiag := mem_offDiag.mpr
        ⟨mem_filter.mpr ⟨hi, a, ha, rfl⟩, mem_filter.mpr ⟨hj, b, hb, eq.symm⟩, ne⟩
      apply card_eq_one.mpr
      refine ⟨a + i, ?_⟩
      ext x
      rw [mem_filter, mem_singleton]
      exact ⟨fun t => uniq ne t.2 witness, fun he => he.symm ▸
        (show a + i ∈ B ∧ (i, j) ∈ (F (a + i)).offDiag from
          ⟨mem_image.mpr ⟨(a, i), mem_product.mpr ⟨ha, hi⟩, rfl⟩, witness⟩)⟩
    next no =>
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨u, v, _⟩ := mem_offDiag.mp (mem_filter.mp hx).2
      obtain ⟨a, ha, ua⟩ := (mem_filter.mp u).2
      obtain ⟨b, hb, vb⟩ := (mem_filter.mp v).2
      exact no ⟨a, ha, b, hb, ua.trans vb.symm⟩
  have count : (∑ x ∈ B, (F x).card * ((F x).card - 1)) = (D.filter hit).card := by
    calc
      _ = ∑ x ∈ B, (D.filter fun p => p ∈ (F x).offDiag).card := by
        apply sum_congr rfl
        intro x _
        have cut : (D.filter fun p => p ∈ (F x).offDiag) = (F x).offDiag := by
          ext p
          rw [mem_filter]
          refine and_iff_right_of_imp ?_
          intro hp
          obtain ⟨u, v, ne⟩ := mem_offDiag.mp hp
          exact mem_offDiag.mpr ⟨(mem_filter.mp u).1, (mem_filter.mp v).1, ne⟩
        rw [cut, offDiag_card, Nat.mul_sub_one]
      _ = ∑ p ∈ D, (B.filter fun x => p ∈ (F x).offDiag).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := B) (t := D) (fun x p => p ∈ (F x).offDiag)
      _ = ∑ p ∈ D, if hit p then 1 else 0 := sum_congr rfl fiber
      _ = _ := by rw [sum_boole, Nat.cast_id]
  have size : D.card = h * h - h := by simp [D, offDiag_card]
  have split := card_filter_add_card_filter_not (s := D) hit
  have hh : h ≤ h * h := by cases h <;> simp
  change h + (∑ x ∈ B, (F x).card * ((F x).card - 1)) +
    (D.filter (fun p => ¬ hit p)).card = h * h
  omega
