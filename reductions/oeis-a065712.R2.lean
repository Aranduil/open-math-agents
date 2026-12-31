import OMAStatements.S_oeis_a065712

/-!
For exponents below 576 we verify the decimal digit counts, their
multiplicities and their last occurrences in the kernel. Thus all the
listed counts and indices follow from a single inequality on the tail.
-/

namespace OMA.R_oeis_a065712_R2

open OMA.S_oeis_a065712

/-- Each digit count of at least twelve eventually ceases to occur. -/
def H1 : Prop := ∀ x : ℕ, 12 ≤ x → ∃ B : ℕ, ∀ n ≥ B, a n ≠ x

/-- The twelve explicitly listed digit counts disappear after exponent 575. -/
def H2 : Prop := ∀ n : ℕ, 576 ≤ n → 12 ≤ a n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065712.main := by
  intro large tail
  let scan (fuel : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev z => if z = 0 then 0 else
        prev (z / 10) + if z % 10 == 1 then 1 else 0) fuel
  have scan_spec (f z : ℕ) (hz : z < 10^f) :
      scan f z = (Nat.digits 10 z).count 1 := by
    induction f generalizing z with
    | zero =>
      have h : z = 0 := by simpa using hz
      subst z
      rfl
    | succ f ih =>
      by_cases h : z = 0
      · subst z
        simp [scan]
      · have hq : z / 10 < 10^f := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2
          (by simpa [pow_succ] using hz)
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.count_cons]
        change (if z = 0 then 0 else scan f (z / 10) + _) = _
        rw [if_neg h, ih _ hq]

  let counts : Array ℕ := #[
      1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1, 1, 1, 0,
      2, 0, 1, 2, 0, 1, 2, 1, 0, 0, 3, 0, 1, 1, 0, 1, 3, 1, 3, 0, 3, 1, 1, 1,
      2, 2, 2, 2, 0, 1, 3, 1, 0, 4, 4, 0, 3, 1, 3, 0, 3, 3, 0, 2, 2, 3, 6, 3,
      1, 0, 2, 3, 3, 5, 1, 1, 5, 3, 1, 2, 5, 1, 4, 2, 2, 5, 2, 0, 5, 3, 1, 6,
      2, 2, 4, 5, 2, 2, 4, 6, 3, 1, 5, 5, 2, 6, 3, 5, 1, 3, 7, 2, 2, 6, 2, 4,
      2, 5, 9, 1, 4, 4, 3, 8, 3, 3, 3, 2, 6, 3, 6, 6, 4, 2, 3, 6, 3, 5, 3, 7,
      6, 5, 3, 6, 4, 5, 3, 6, 1, 8, 6, 7, 3, 2, 4, 8, 6, 3, 6, 5, 4, 4, 4, 3,
      13, 3, 4, 5, 2, 9, 6, 2, 9, 4, 3, 8, 7, 6, 4, 6, 3, 2, 6, 5, 6, 5, 7, 8,
      5, 5, 6, 11, 7, 4, 3, 11, 5, 4, 12, 5, 6, 7, 4, 10, 6, 6, 4, 11, 5, 4, 5, 6,
      10, 6, 11, 3, 6, 6, 4, 8, 8, 6, 4, 7, 9, 8, 4, 11, 5, 8, 8, 7, 5, 8, 8, 7,
      8, 7, 7, 9, 6, 4, 9, 6, 11, 7, 7, 10, 3, 9, 8, 5, 6, 12, 8, 7, 9, 6, 7, 13,
      13, 3, 12, 5, 7, 12, 10, 8, 5, 11, 12, 6, 11, 10, 6, 8, 9, 10, 3, 17, 8, 12, 8, 7,
      7, 9, 8, 9, 8, 13, 12, 5, 10, 12, 10, 11, 6, 8, 6, 9, 11, 9, 9, 10, 10, 10, 11, 7,
      5, 21, 9, 7, 9, 7, 9, 14, 8, 14, 9, 10, 10, 10, 7, 11, 9, 16, 11, 8, 6, 10, 14, 10,
      10, 9, 11, 10, 12, 10, 11, 10, 7, 15, 6, 13, 11, 9, 12, 14, 7, 9, 12, 9, 10, 13, 7, 16,
      5, 10, 12, 10, 16, 9, 10, 7, 11, 12, 16, 7, 17, 10, 9, 8, 15, 14, 10, 11, 8, 12, 11, 11,
      13, 9, 15, 15, 9, 11, 16, 11, 13, 7, 12, 14, 12, 10, 10, 15, 12, 13, 15, 9, 8, 13, 16, 15,
      14, 12, 18, 12, 3, 16, 14, 12, 12, 15, 15, 10, 15, 15, 7, 15, 12, 10, 13, 13, 8, 14, 16, 19,
      14, 14, 5, 12, 14, 17, 11, 11, 18, 10, 18, 14, 8, 14, 17, 11, 14, 16, 14, 16, 12, 15, 11, 13,
      13, 17, 14, 13, 13, 16, 14, 20, 10, 13, 12, 22, 14, 10, 15, 12, 11, 14, 15, 10, 18, 13, 9, 17,
      21, 17, 15, 10, 15, 24, 11, 15, 18, 14, 10, 19, 15, 19, 13, 16, 11, 18, 21, 8, 13, 17, 18, 14,
      20, 5, 11, 25, 16, 15, 16, 14, 10, 19, 14, 15, 15, 12, 19, 14, 11, 21, 20, 13, 21, 13, 15, 18,
      16, 10, 16, 16, 12, 14, 20, 15, 13, 21, 22, 11, 18, 23, 15, 12, 16, 23, 18, 15, 15, 20, 15, 21,
      15, 19, 12, 21, 15, 15, 22, 24, 13, 12, 13, 28, 11, 9, 25, 14, 14, 19, 15, 14, 16, 20, 17, 11]
  let value (n : ℕ) : ℕ := (counts[n]?).getD 0
  have checked : ∀ n : Fin 576, scan 174 (2^n.val) = value n.val := by
    dsimp only [scan, value, counts]
    decide +kernel
  have actual (n : ℕ) (hn : n < 576) : a n = value n := by
    have bound : 2^n < 10^174 := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 575 by omega)) (by decide +kernel)
    exact (scan_spec 174 (2^n) bound).symm.trans (checked ⟨n, hn⟩)

  let fibre (x : ℕ) := (Finset.range 576).filter fun n => value n = x
  have totals : ∀ x : Fin 11, (fibre x.val).card = N.getD x.val 0 := by
    dsimp only [fibre, value, counts]
    decide +kernel
  have last : ∀ x : Fin 12, I.getD x.val 0 < 576 ∧
      value (I.getD x.val 0) = x.val ∧
      ∀ n : Fin 576, value n.val = x.val → n.val ≤ I.getD x.val 0 := by
    dsimp only [value, counts]
    decide +kernel
  have cutoff {x n : ℕ} (hx : x < 12) (hn : a n = x) : n < 576 := by
    by_contra! h
    have := tail n h
    omega
  have eqset (x : ℕ) (hx : x < 12) : {n : ℕ | a n = x} = (fibre x : Set ℕ) := by
    ext n
    change a n = x ↔ n ∈ (Finset.range 576).filter _
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨cutoff hx h, (actual n (cutoff hx h)).symm.trans h⟩,
      fun ⟨hn, h⟩ => (actual n hn).trans h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : 12 ≤ x
    · obtain ⟨B, hb⟩ := large x hx
      exact (Set.finite_lt_nat B).subset fun n hn => lt_of_not_ge fun h => hb n h hn
    · rw [eqset x (by omega)]
      exact (fibre x).finite_toSet
  · intro x hx
    change x < 11 at hx
    rw [eqset x (by omega)]
    exact (Nat.card_eq_finsetCard (fibre x)).trans (totals ⟨x, hx⟩)
  · intro x hx
    change x < 12 at hx
    obtain ⟨hb, he, hm⟩ := last ⟨x, hx⟩
    refine ⟨(actual _ hb).trans he, fun n hn => ?_⟩
    have h := cutoff hx hn
    exact hm ⟨n, h⟩ ((actual n h).symm.trans hn)

end OMA.R_oeis_a065712_R2
