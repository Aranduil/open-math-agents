import OMAStatements.S_oeis_a094856

open OMA.S_oeis_a094856 Finset

-- Separate the shifted product in Pascal's rule, then absorb its extra factor.
private def S (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℤ) * (4 ^ ij.2 * f ij.1)

private lemma pascal (f n) : S f (n + 1) = 4 * S f n + S (fun i => f (i + 1)) n := by
  unfold S
  rw [sum_antidiagonal_choose_succ_mul (fun i j => (4 : ℤ) ^ j * f i), mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun ij h => by
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 h).symm]

private lemma rec_step (m : ℕ) :
    a (m + 1 + 1) = (4 * m + 9) * a (m + 1) - 16 * (m + 1) * a m := by
  have h : S (fun i => q (i + 1)) (m + 1) - S q (m + 1) =
      4 * (m + 1) * S (fun i => q (i + 1)) m := by
    unfold S
    rw [← sum_sub_distrib, Nat.sum_antidiagonal_succ, mul_sum]
    simp [q, prod_range_succ, -sum_sub_distrib]
    refine sum_congr rfl fun ij _ => ?_
    have := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m ij.1)
    push_cast at this
    grind
  show S q _ = _ * S q _ - _ * S q _
  linear_combination pascal q (m + 1) + h - 4 * (m + 1) * pascal q m

theorem OMA.solution : type_of% @OMA.S_oeis_a094856.main := by
  constructor
  · rintro (_ | _ | m) h <;> try omega
    simp [rec_step]
    ring
  · intro k hk
    have : NeZero k := ⟨hk.ne'⟩
    -- A repeated triple gives a period for every later index.
    let f (n : ℕ) := ((n, a n, a (n + 1)) : ZMod k × ZMod k × ZMod k)
    obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog lt : x < y generalizing x y
    · exact this y x hxy.symm h.symm (by omega)
    refine ⟨x, y - x, by omega, fun n hn => ?_⟩
    suffices f (n + (y - x)) = f n from
      (ZMod.intCast_eq_intCast_iff ..).mp (congrArg (·.2.1) this)
    induction n, hn using Nat.le_induction with
    | base => rwa [Nat.add_sub_of_le lt.le, eq_comm]
    | succ n _ ih =>
      rw [Nat.succ_add]
      simp [f, rec_step] at ih ⊢
      grind
