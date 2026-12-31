import OMAStatements.S_oeis_a335297

open OMA.S_oeis_a335297 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335297.main := by
  intro n m _ hm hr
  have hne : a (n + 1) ≠ 0 := by omega
  have hrec : IsRecord (a (n + 1)) := by
    have hS : {k : ℕ | a n < k ∧ IsRecord k}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hne
      show sInf {k : ℕ | a n < k ∧ IsRecord k} = 0
      rw [h]; exact Nat.sInf_empty
    exact (Nat.sInf_mem hS).2
  have dnn : ∀ j, 0 ≤ d j := by
    intro j
    apply Real.sInf_nonneg
    rintro x ⟨pq, hpq, rfl⟩
    have : (pq.1 : ℝ) ≤ pq.2 := by exact_mod_cast hpq.2.2.2.2.1
    linarith
  have rnn : ∀ j, 0 ≤ r j := fun j => div_nonneg (dnn j) (Nat.cast_nonneg _)
  have h1 := hrec (a (n + 1) + 1) (by omega)
  have hpos : 0 < r m := by linarith [rnn (a (n + 1) + 1)]
  have hNe : (goldbachPairs m).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : d m = 0 := by
      unfold d; rw [h, Set.image_empty]; exact Real.sInf_empty
    unfold r at hpos; rw [this, zero_div] at hpos; exact lt_irrefl _ hpos
  have hfin : (goldbachPairs m).Finite := by
    apply (Set.finite_Iic ((2 * m, 2 * m) : ℕ × ℕ)).subset
    rintro pq ⟨_, _, _, _, _, h⟩
    exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
  exact (Set.ncard_pos hfin).mpr hNe
