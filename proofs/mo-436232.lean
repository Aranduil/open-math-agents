import OMAStatements.S_mo_436232

open OMA.S_mo_436232

private theorem search_correct {k : ℕ} (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ)
    (hpos : ∀ r ∈ rows, 0 < r.1) : search rows b v = true ↔ feasible rows b v := by
  induction rows generalizing b v with
  | nil => simp [search, feasible]
  | cons r rs ih =>
    obtain ⟨d, w⟩ := r
    have hd : 0 < d := hpos (d, w) (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
    simp only [search, feasible, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le hd, ih _ _ hrs]

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  refine ⟨fun _ => search_correct, ?_⟩
  have hpos : ∀ r ∈ seven, 0 < r.1 := by simp [seven]
  constructor
  · rw [← search_correct seven 15 0 hpos]
    decide
  · exact (search_correct seven 16 0 hpos).mp (by decide)
