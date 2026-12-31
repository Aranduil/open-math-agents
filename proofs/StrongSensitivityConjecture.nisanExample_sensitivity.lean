import FormalConjectures.Paper.StrongSensitivityConjecture

/-! For `n = 4 * m`, the sensitivity at `x` is an explicit function of the weight `w` of `x`:
`w` if `w = 2 * m` or `2 * m + 2`, `4 * m - w` if `w = 2 * m - 1` or `2 * m + 1`, and `0` otherwise.
Earlier proofs: @niclorusso (original), shortened by @science-prince. -/

open Finset StrongSensitivityConjecture

theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_sensitivity := by
  rintro _ ⟨m, rfl⟩ _
  have N x :
      nisanExample (4 * m) x = decide (#{j | x j} = 2 * m ∨ #{j | x j} = 2 * m + 1) := by
    simp [nisanExample]; ring_nf; norm_cast
  have h x : let w := #{j | x j}
      sensitivityAt (nisanExample (4 * m)) x =
        if w = 2 * m ∨ w = 2 * m + 2 then w else
        if w + 1 = 2 * m ∨ w = 2 * m + 1 then 4 * m - w else 0 := by
    intro w
    have k i : #{j | flip x {i} j} = if x i then w - 1 else w + 1 := by
      split <;> [rw [← card_erase_of_mem (by aesop)];
        rw [← card_insert_of_notMem (by aesop)]] <;>
        congr <;> grind [StrongSensitivityConjecture.flip]
    have c : #{j | ¬x j} = 4 * m - w := by
      grind [card_filter_add_card_filter_not, Fintype.card_fin]
    simp [sensitivityAt, N, k, ← c]
    split_ifs <;> (try simp) <;> congr <;> grind
  refine (Finset.sup_le fun x _ => ?_).antisymm
    (.trans ?_ (le_sup (mem_univ fun i => decide (i.1 < 2 * m + 2))))
  · grind
  · simp [h, Fin.card_filter_val_lt]
    grind
