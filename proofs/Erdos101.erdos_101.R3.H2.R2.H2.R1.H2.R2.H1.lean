import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2
import Mathlib


-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2.H1 := by
  classical
  intro S A hA
  have := Finset.card_mul_le_card_mul (s := A) (t := S.offDiag)
    (fun L pq => pq.1 ∈ L ∧ pq.2 ∈ L) (m := 12) (n := 1) (fun L hL => ?_) (fun pq hpq => ?_)
  · rwa [mul_one, Finset.offDiag_card, mul_comm] at this
  · have h4 : (S.filter (· ∈ L)).card = 4 := by
      rw [← (hA L hL).2, ← Set.ncard_coe_finset]
      congr 1
      ext p
      simp [and_comm]
    rw [← show (S.filter (· ∈ L)).offDiag.card = 12 by rw [Finset.offDiag_card, h4]]
    exact Finset.card_le_card fun pq h => by
      simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.bipartiteAbove] at h ⊢
      exact ⟨⟨h.1.1, h.2.1.1, h.2.2⟩, h.1.2, h.2.1.2⟩
  · refine Finset.card_le_one.2 fun L1 h1 L2 h2 => ?_
    simp only [Finset.bipartiteBelow, Finset.mem_filter] at h1 h2
    have hne := (Finset.mem_offDiag.1 hpq).2.2
    obtain ⟨⟨a, -, b, -, -, rfl⟩, -⟩ := hA _ h1.1
    obtain ⟨⟨c, -, d, -, -, rfl⟩, -⟩ := hA _ h2.1
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne h1.2.1 h1.2.2 hne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne h2.2.1 h2.2.2 hne)
