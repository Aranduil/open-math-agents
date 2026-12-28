import OMAStatements.S_mo_181604

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := fun V G C k hC hk =>
  ⟨fun ⟨c, hc⟩ => ⟨.mk (fun v => ⟨c v / k, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt (c v).2))⟩) fun {u v} huv heq => by
    have := hc u v huv
    have hu := Nat.div_add_mod (c u) k; have := Nat.div_add_mod (c v) k; have := Nat.mod_lt (c u) hk; have := Nat.mod_lt (c v) hk
    simp at heq; rw [heq] at hu; unfold Nat.dist at *; omega⟩,
  fun ⟨col⟩ => ⟨fun v => ⟨col v * k, by have := Nat.div_mul_le_self (C - 1) k; have := Nat.mul_le_mul_right k (Nat.le_of_lt_succ (col v).2); omega⟩,
    fun u v huv => by simp only [Nat.dist_mul_right]; exact Nat.le_mul_of_pos_left _ (Nat.dist_pos_of_ne fun h => col.valid huv (Fin.ext h))⟩⟩
