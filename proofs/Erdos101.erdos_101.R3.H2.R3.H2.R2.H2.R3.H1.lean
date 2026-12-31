import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3
import Mathlib

/-! Double counting incidences and bounding the pencil of four-point lines through a point. -/

namespace E101W47485H2
open EuclideanGeometry Finset
open scoped Classical

lemma line_eq_of_mem_lwp4 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

end E101W47485H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3.H1 := by
  classical
  intro S A hA
  have h4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simpa [Set.inter_def, and_comm] using (hA L hL).2
  constructor
  · simp_rw [Finset.card_filter] at h4 ⊢
    rw [Finset.sum_comm, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    let Ap := A.filter (fun L => p ∈ L)
    let F := fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) =>
      (S.filter (fun q => q ∈ L)).erase p
    have hF : ∀ L ∈ Ap, (F L).card = 3 := by
      intro L hL
      obtain ⟨ha, hl⟩ := Finset.mem_filter.mp hL
      dsimp [F]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hl⟩), h4 L ha]
    have hbi : (Ap.biUnion F).card = 3 * Ap.card := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro L hL M hM hne
        refine Finset.disjoint_left.mpr fun q hq hr => ?_
        simp only [Ap, F, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hq hr hL hM
        apply hne
        exact (E101W47485H2.line_eq_of_mem_lwp4 (hA L hL.1) hL.2 hq.2.2 hq.1.symm).symm.trans
          (E101W47485H2.line_eq_of_mem_lwp4 (hA M hM.1) hM.2 hr.2.2 hr.1.symm)
    rw [← hbi, ← Finset.card_erase_of_mem hp]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun L _ =>
      Finset.erase_subset_erase p (Finset.filter_subset _ _))
