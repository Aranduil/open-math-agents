import OMAStatements.S_oeis_a126531

open OMA.S_oeis_a126531 Finset PowerSeries

-- Condition on the first digit, as for the related digit walks in A126396.
private def count (n : ℕ) (d : Fin 10) : ℕ :=
  (univ.filter fun x : Fin n → Fin 10 => (d :: List.ofFn x).IsChain adjOk).card

private theorem valid {n : ℕ} (x : Fin n → Fin 10) :
    isValid n x ↔ (List.ofFn x).IsChain adjOk := by
  simp only [isValid, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i.val (by omega)⟩

private theorem splitHead (n : ℕ) (f : (Fin (n+1) → Fin 10) → ℕ) :
    ∑ x, f x = ∑ d, ∑ y : Fin n → Fin 10, f (Fin.cons d y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 10)).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem total (n : ℕ) : a (n+1) = ∑ d, count n d := by
  simp only [a, count, valid, card_filter, splitHead n, List.ofFn_cons]

private theorem extend (n : ℕ) (d : Fin 10) :
    count (n+1) d = ∑ e ∈ univ.filter (adjOk d), count n e := by
  simp only [count, card_filter, splitHead n, sum_filter, List.ofFn_cons, List.isChain_cons_cons]
  exact sum_congr rfl fun e _ => by by_cases h : adjOk d e <;> simp [h]

private theorem emptyTail (d : Fin 10) : count 0 d = 1 := by simp [count]

private theorem recCount (n : ℕ) : ∀ d, (count (n + 5) d : ℤ) = 8 * count (n + 4) d + 3 * count (n + 3) d - 9 * count (n + 2) d - count (n + 1) d + 2 * count n d := by
  induction n with
  | zero => simp only [extend, emptyTail]; decide +kernel
  | succ n ih =>
    intro d
    simp only [extend _ d, Nat.cast_sum, ih, sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem OMA.solution : type_of% @OMA.S_oeis_a126531.main := by
  have z : a 0 = 1 := by decide +kernel
  have init : a 1 = 10 ∧ a 2 = 80 ∧ a 3 = 660 ∧ a 4 = 5430 ∧ a 5 = 44692 := by
    simp only [total, extend, emptyTail]
    decide +kernel
  have recA (R : Type) [CommRing R] (n : ℕ) :
      (a (n + 5) : R) = 8 * a (n + 4) + 3 * a (n + 3) - 9 * a (n + 2) - a (n + 1) + 2 * a n := by
    cases n with
    | zero => simp [z, init]; ring
    | succ n =>
      have h := congrArg (fun x : ℤ => (x : R)) (show
          (a (n + 6) : ℤ) = 8 * a (n + 5) + 3 * a (n + 4) - 9 * a (n + 3) - a (n + 2) + 2 * a (n + 1) from by
        simp only [total, Nat.cast_sum, recCount n, sum_add_distrib, sum_sub_distrib, ← mul_sum])
      simpa using h
  refine ⟨?_, ?_⟩
  · ext (_ | _ | _ | _ | _ | k) <;>
      simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C,
        coeff_X, coeff_one, ← map_ofNat (C : ℚ →+* _), z, init, recA ℚ] <;> ring
  · rintro (_ | _ | _ | _ | _ | n) hn
    any_goals omega
    exact recA ℤ n
