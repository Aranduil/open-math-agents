import OMAReductions.R_e_flip_3d_R1
import Mathlib

open OMA.S_e_flip_3d

theorem OMA.solution : OMA.R_e_flip_3d_R1.H1 := by
  unfold OMA.R_e_flip_3d_R1.H1
  intro P T U h
  unfold forwardFlip at h
  obtain ⟨a, b, c, d, e, hv, _, _, _, _, hold, hnew⟩ := h
  have hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
    simp only [Finset.card_insert_eq_ite, Finset.card_singleton, Finset.mem_insert, Finset.mem_singleton] at hv
    split_ifs at hv <;> norm_num at hv
    simp only [not_or] at *
    tauto
  obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ := hd
  have ho : (T \ U).card = 2 := by
    rw [hold, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]
    intro heq
    have hm := congrArg (fun s : Vertices => d ∈ s) heq
    simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, hde] at hm
  have hn : (U \ T).card = 3 := by
    rw [hnew, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro heq
      have hm := congrArg (fun s : Vertices => b ∈ s) heq
      simp [hbc, Ne.symm hab, hbd, hbe] at hm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (heq | heq)
      · have hm := congrArg (fun s : Vertices => a ∈ s) heq
        simp [hab, hac, had, hae] at hm
      · have hm := congrArg (fun s : Vertices => b ∈ s) heq
        simp [hbc, Ne.symm hab, hbd, hbe] at hm
  have ht := Finset.card_sdiff_add_card_inter T U
  have hu := Finset.card_sdiff_add_card_inter U T
  rw [Finset.inter_comm U T] at hu
  omega
