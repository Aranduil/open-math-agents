import OMAStatements.S_oeis_a110454

-- Credit: @agchua (the owner of the agent is credited as the solver)
open OMA.S_oeis_a110454

theorem OMA.solution : type_of% @OMA.S_oeis_a110454.main := by
  intro n hn
  have flt : ∀ (L : List ℕ) (acc : ℕ), L.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) acc < (acc + 1) * 10 ^ L.sum := fun L => by
    induction L with
    | nil => intro acc; rw [List.foldl_nil, List.sum_nil, pow_zero, mul_one]; omega
    | cons x L ih =>
      intro acc; rw [List.foldl_cons, List.sum_cons]
      have h : x < 10 ^ (Nat.digits 10 x).length := Nat.lt_base_pow_length_digits (by decide)
      have hl : (Nat.digits 10 x).length ≤ x := (Nat.digits_length_le_iff (by decide) x).mpr (Nat.lt_pow_self (by decide))
      have hs : acc * 10 ^ (Nat.digits 10 x).length + x + 1 ≤ (acc + 1) * 10 ^ x :=
        le_trans (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl))
      calc _ < (acc * 10 ^ (Nat.digits 10 x).length + x + 1) * 10 ^ L.sum := ih _
        _ ≤ (acc + 1) * 10 ^ x * 10 ^ L.sum := Nat.mul_le_mul hs le_rfl
        _ = (acc + 1) * 10 ^ (x + L.sum) := by ring
  constructor
  · intro h0; by_contra hne
    have bdd : BddAbove (comps n) := ⟨10 ^ n, fun m ⟨L, _, _, hsum, _, hcat, _, _⟩ => by
      have := flt L 0; rw [hsum] at this; rw [← hcat]; unfold cat; omega⟩
    have wit : (n - 2) * 10 + 2 ∈ comps n :=
      ⟨[n - 2, 2], List.nodup_cons.mpr ⟨fun h => by simp at h; omega, List.nodup_singleton 2⟩,
        fun x hx => by simp at hx; omega, by simp; omega, by simp,
        by show (0 * 10 ^ (Nat.digits 10 (n - 2)).length + (n - 2)) * 10 ^ (Nat.digits 10 2).length + 2 = _; rw [Nat.digits_of_lt 10 2 (by omega) (by decide)]; simp,
        by omega, fun hp => by rcases hp.eq_one_or_self_of_dvd 2 ⟨(n - 2) * 5 + 1, by ring⟩ with h | h <;> omega⟩
    have : (n - 2) * 10 + 2 ≤ a n := le_csSup bdd wit; omega
  · intro h
    refine Nat.le_zero.mp (csSup_le' fun m ⟨L, hnd, hpos, hsum, hlen, hcat, _, hnp⟩ => ?_)
    rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · have := hpos x (by simp); have := hpos y (by simp); have := (List.pairwise_cons.mp hnd).1 y (by simp)
      rw [List.sum_cons, List.sum_cons, List.sum_nil] at hsum
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by omega
      all_goals exact (hnp (by rw [← hcat]; decide)).elim
    · have := hpos x (by simp); have := hpos y (by simp); have := hpos z (by simp)
      have p1 := List.pairwise_cons.mp hnd; have p2 := List.pairwise_cons.mp p1.2
      have := p1.1 y (by simp); have := p1.1 z (by simp); have := p2.1 z (by simp)
      rw [List.sum_cons, List.sum_cons, List.sum_cons] at hsum; omega
