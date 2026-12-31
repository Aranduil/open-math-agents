import OMAReductions.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2_H1_R1
import Mathlib

-- Target step: wp-does-a-moore-graph-with-girth-5-and-degree-57-exist.R2.H1.R1.H2
theorem OMA.solution : OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2_H1_R1.H2 := by
  unfold OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2_H1_R1.H2
  intro d V _ _ hcard N hdeg hloop hsym hcov x y
  let f : V → ℕ := fun v => (N x ∩ N v).card + (if v ∈ N x then 1 else 0)
  let g : V → ℕ := fun v => if x = v then d else 1
  have h_le : ∀ v ∈ (Finset.univ : Finset V), g v ≤ f v := by
    intro v _
    dsimp only [f, g]
    by_cases hxv : x = v
    · subst hxv
      rw [if_pos rfl, Finset.inter_self, hdeg x, if_neg (hloop x)]
      omega
    · rw [if_neg hxv]
      rcases hcov x v hxv with hv | ⟨z, hzx, hzv⟩
      · rw [if_pos hv]
        omega
      · have hpos : 0 < (N x ∩ N v).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzx, hzv⟩⟩
        omega
  have h_sum_g : ∑ v : V, g v = d * d + d := by
    dsimp only [g]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl]
    have h1 : ∑ v ∈ Finset.univ.erase x, (if x = v then d else 1) =
        ∑ _v ∈ Finset.univ.erase x, 1 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [if_neg (Finset.ne_of_mem_erase hv).symm]
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, hcard]
    omega
  have h_ind : ∀ u : V, ∑ v : V, (if v ∈ N u then (1 : ℕ) else 0) = d := by
    intro u
    have hflt : (Finset.univ : Finset V).filter (fun v => v ∈ N u) = N u := by
      ext v; simp
    rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one, hdeg u]
  have h_inter : ∑ v : V, (N x ∩ N v).card = d * d := by
    have hcard_inter : ∀ v : V, (N x ∩ N v).card = ∑ z ∈ N x, (if z ∈ N v then (1 : ℕ) else 0) := by
      intro v
      have hflt : (N x).filter (fun z => z ∈ N v) = N x ∩ N v := by
        ext z; simp
      rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one]
    simp_rw [hcard_inter]
    rw [Finset.sum_comm]
    have hinner : ∀ z ∈ N x, ∑ v : V, (if z ∈ N v then (1 : ℕ) else 0) = d := by
      intro z _
      have hsym_iff : ∀ v : V, (z ∈ N v ↔ v ∈ N z) := fun v => ⟨hsym v z, hsym z v⟩
      simp_rw [hsym_iff]
      exact h_ind z
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hdeg x]
  have h_sum_f : ∑ v : V, f v = d * d + d := by
    dsimp only [f]
    rw [Finset.sum_add_distrib, h_inter, h_ind x]
  have h_eq : ∀ v ∈ (Finset.univ : Finset V), g v = f v :=
    (Finset.sum_eq_sum_iff_of_le h_le).mp (by rw [h_sum_g, h_sum_f])
  exact (h_eq y (Finset.mem_univ y)).symm
