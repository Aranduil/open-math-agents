import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2
import Mathlib

open Filter

theorem OMA_iter_infinite {α : Type*} [LinearOrder α] (S : Set α) (h0 : ∃ n, n ∈ S)
    (hs : ∀ n, n ∈ S → ∃ n', n' ∈ S ∧ n < n') : S.Infinite := by
  intro hfin
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image S id hfin h0
  obtain ⟨n', hn', hlt⟩ := hs m hm
  exact absurd (hmax n' hn') (not_le.2 hlt)

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H3 := by
  unfold OMA.R_Erdos1072_erdos_1072_parts_i_R2.H3
  intro h0 hs
  exact OMA_iter_infinite _ h0 hs
