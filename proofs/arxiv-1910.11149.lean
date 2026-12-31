import OMAStatements.S_arxiv_1910_11149
import Mathlib

open OMA.S_arxiv_1910_11149 Module

namespace OMA.P_arxiv_1910_11149

lemma firstLine_le_exchanged (m r : ℕ) : firstLine m ≤ exchangedFlag m r := by
  unfold firstLine exchangedFlag
  simp [Submodule.span_le]

lemma exchanged_le_lastHyperplane (m r : ℕ) : exchangedFlag m r ≤ lastHyperplane m :=
  Submodule.prod_mono le_rfl (Submodule.prod_mono le_top le_rfl)

lemma finrank_firstLine (m : ℕ) : finrank ℝ (firstLine m) = 1 :=
  finrank_span_singleton (by simp)

lemma key (m r : ℕ) (U : Submodule ℝ (Ambient m)) (hL : firstLine m ≤ U)
    (hH : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have heq : U ⊓ exchangedFlag m r = firstLine m ⊔ (U ⊓ oppositeFlag m r) := by
    refine le_antisymm (fun x hx => ?_)
      (sup_le (le_inf hL (firstLine_le_exchanged m r)) fun x hx => ?_)
    · obtain ⟨hxU, hxE⟩ := hx
      have h1 : ((x.1, 0, 0) : Ambient m) ∈ firstLine m :=
        Submodule.mem_span_singleton.2 ⟨x.1, by simp⟩
      refine Submodule.mem_sup.2 ⟨_, h1, x - (x.1, 0, 0),
        Submodule.mem_inf.2 ⟨U.sub_mem hxU (hL h1), ?_⟩, add_sub_cancel _ _⟩
      simp_all [oppositeFlag, exchangedFlag, Submodule.mem_prod]
    · obtain ⟨hxU, hxO⟩ := hx
      have := hH hxU
      refine ⟨hxU, ?_⟩
      simp_all [lastHyperplane, oppositeFlag, exchangedFlag, Submodule.mem_prod]
  have hdisj : firstLine m ⊓ (U ⊓ oppositeFlag m r) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxL, -, hxO⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxL
    simp_all [oppositeFlag, Submodule.mem_prod]
  have := Submodule.finrank_sup_add_finrank_inf_eq (firstLine m) (U ⊓ oppositeFlag m r)
  rw [hdisj, finrank_bot, finrank_firstLine, ← heq] at this
  omega

end OMA.P_arxiv_1910_11149

open OMA.P_arxiv_1910_11149 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hdim, hL, hH, hI⟩
    exact ⟨hdim, by rw [inf_eq_right.2 hL, finrank_firstLine], fun i => by
      have := hI i
      rw [key m _ U hL hH]
      omega⟩
  · rintro ⟨hdim, hL1, hI⟩
    have hL : firstLine m ≤ U := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right
      (by rw [finrank_firstLine]; exact hL1))
    have hH : U ≤ lastHyperplane m := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact (Submodule.eq_of_le_of_finrank_le hL (by rw [finrank_firstLine, hdim])).symm.le.trans
          ((firstLine_le_exchanged m 0).trans (exchanged_le_lastHyperplane m 0))
      · have h := hI ⟨t - 1, by omega⟩
        exact (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
          (by rw [hdim]; simp only at h; omega))).trans
          (exchanged_le_lastHyperplane m ((I ⟨t - 1, by omega⟩).val + 1))
    refine ⟨hdim, hL, hH, fun i => ?_⟩
    have := hI i
    rw [key m _ U hL hH] at this
    omega
