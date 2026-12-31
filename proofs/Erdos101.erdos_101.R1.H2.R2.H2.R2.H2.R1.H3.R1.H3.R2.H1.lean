import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R2
import Mathlib

/-!
For a fixed slope, two qualifying lines through a common point have the same direction, so they
coincide. Each qualifying line has four points of the set, so double counting gives the bound.
(Shorter proof; the earlier one followed Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R3.H1.)
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R2.H1 := by
  classical
  intro S A hA
  suffices key : ∀ m : ℝ, 4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card from ⟨key 2, key (-2)⟩
  intro m
  have nz (p q : ℝ²) (h : p ≠ q) (e : p 1 - m * p 0 = q 1 - m * q 0) : p 0 - q 0 ≠ 0 := fun h0 =>
    h (by
      rw [sub_eq_zero.1 h0] at e
      ext i
      fin_cases i <;> simp <;> linarith)
  have := card_mul_le_card_mul (fun (L : AffineSubspace ℝ ℝ²) (x : ℝ²) => x ∈ L)
    (s := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)) (t := S) (m := 4) (n := 1)
    (fun L hL => by
      rw [bipartiteAbove, ← (hA L (mem_filter.1 hL).1).2, ← Set.ncard_coe_finset]
      refine (congrArg _ ?_).le
      ext x
      simp [and_comm])
    (fun x _ => card_le_one.2 fun L1 h1 L2 h2 => by
      simp only [bipartiteBelow, mem_filter] at h1 h2
      obtain ⟨⟨h1, p, -, q, -, hp, hq, hpq, e⟩, hx⟩ := h1
      obtain ⟨⟨h2, p', -, q', -, hp', hq', hpq', e'⟩, hx'⟩ := h2
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L1 h1
      obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := hA L2 h2
      refine AffineSubspace.ext_of_direction_eq ?_ ⟨x, hx, hx'⟩
      have n' := nz p' q' hpq' e'
      rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq,
        ← affineSpan_pair_eq_of_mem_of_mem_of_ne hp' hq' hpq', direction_affineSpan,
        direction_affineSpan, vectorSpan_pair, vectorSpan_pair, vsub_eq_sub, vsub_eq_sub,
        show p - q = ((p 0 - q 0) / (p' 0 - q' 0)) • (p' - q') by
          ext i
          fin_cases i
          · simp
            field_simp
          · simp
            field_simp
            linear_combination (p' 0 - q' 0) * e - (p 0 - q 0) * e',
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (div_ne_zero (nz p q hpq e) n'))])
  omega
