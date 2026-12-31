import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1

-- Credit: @s618392
theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1.H1 := by
  intro u hu h ε e
  obtain ⟨K, hK⟩ := h (ε / 3) (by positivity)
  have b : BddBelow (Set.range fun i => u (K + i)) := ⟨0, fun _ ⟨i, hi⟩ => hi ▸ hu _⟩
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (sInf (Set.range fun i => u (K + i))) (by positivity : 0 < ε / 3))
  refine ⟨K + N, fun k m hk hm => ?_⟩
  have := hK _ k (by omega) hk
  have := hK _ m (by omega) hm
  have := csInf_le b ⟨k - K, show u (K + (k - K)) = u k by congr 1; omega⟩
  have := csInf_le b ⟨m - K, show u (K + (m - K)) = u m by congr 1; omega⟩
  rw [abs_lt]
  constructor <;> linarith
