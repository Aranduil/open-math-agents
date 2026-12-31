import OMAReductions.R_oeis_a306471_R1_H2_R2

/-!
For each residue of z, combine four finite sets of summands by shifting a bitset.
It suffices to include w < 960, x < 469, y < 165 and z < 81. The coverage
calculation checks the intersection for all three residues in one equality.

The bitset method follows @perturbedmuffin's proof of oeis-a284641.R1.H2.
The binomial identities W, C, Q, F are from @retiredrats's parent reduction.
-/

namespace OMA.A306471Window
open OMA.S_oeis_a306471 OMA.R_oeis_a306471_R1_H2_R2

private def quad (w : ℕ) := w * (2 * w + 1)
private def cube (x : ℕ) := x * (x + 1) * (x + 2) / 6
private def quart (y : ℕ) := y * (y + 1) * (y + 2) * (y + 3) / 24
private def quint (z : ℕ) := z * (z + 1) * (z + 2) * (z + 3) * (z + 4) / 120

private def extend (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => extend s f k ||| (s <<< f k)

private def pairs := extend (extend (2 ^ 0) quad 960) cube 469
private def triples := extend pairs quart 165
private def row (r : ℕ) := extend triples (fun j => quint (3 * j + r)) 27
private def window : ℕ := ((1 <<< 33551481) - 1) <<< 2951

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem coverage : (row 0 &&& row 1 &&& row 2) &&& window = window := by
  decide +kernel

/-- Recover the newly chosen index and the old sum from a bit of the extended set. -/
private theorem recover (s : ℕ) (f : ℕ → ℕ) (k n : ℕ)
    (h : (extend s f k).testBit n = true) :
    ∃ i < k, ∃ m, s.testBit m = true ∧ m + f i = n := by
  induction k with
  | zero => simp [extend] at h
  | succ k ih =>
    rw [extend, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_iff] at h
    rcases h with h | ⟨hle, hb⟩
    · obtain ⟨i, hi, hrest⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hrest⟩
    · exact ⟨k, Nat.lt_succ_self k, n - f k, hb, Nat.sub_add_cancel hle⟩

private theorem mem_interval (a l n : ℕ) (hl : l ≤ n) (hu : n < l + a) :
    (((1 <<< a) - 1 : ℕ) <<< l).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  omega

private theorem mem_row (n r : ℕ) (hr : r < 3) (hw : window.testBit n = true) :
    (row r).testBit n = true := by
  have h : ((row 0 &&& row 1 &&& row 2) &&& window).testBit n = true :=
    (congrArg (fun t : ℕ => t.testBit n) coverage).trans hw
  rw [Nat.testBit_land, Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at h
  interval_cases r
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2

private theorem of_bit (n r : ℕ) (hr : r < 3) (hb : (row r).testBit n = true) :
    ∃ w x y z : ℕ, z % 3 = r ∧ P n w x y z := by
  obtain ⟨j, _, a, ha, ea⟩ := recover triples (fun j => quint (3 * j + r)) 27 n hb
  obtain ⟨y, _, b, hb', eb⟩ := recover pairs quart 165 a ha
  obtain ⟨x, _, d, hd, ed⟩ := recover (extend (2 ^ 0) quad 960) cube 469 b hb'
  obtain ⟨w, _, o, ho, eo⟩ := recover (2 ^ 0) quad 960 d hd
  rw [Nat.testBit_two_pow, decide_eq_true_iff] at ho
  have cx : (x + 2).choose 3 = cube x := by
    unfold cube
    rw [← C, Nat.mul_div_cancel_left _ (by decide)]
  have qy : (y + 3).choose 4 = quart y := by
    unfold quart
    rw [← Q, Nat.mul_div_cancel_left _ (by decide)]
  have fz (z : ℕ) : (z + 4).choose 5 = quint z := by
    unfold quint
    rw [← F, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨w, x, y, 3 * j + r, by omega, ?_⟩
  unfold P
  rw [W, cx, qy, fz, ← ea, ← eb, ← ed, ← eo, show o = 0 by omega, zero_add]
  rfl

theorem result : H1 := by
  intro n hl hu r hr
  exact of_bit n r hr (mem_row n r hr (mem_interval 33551481 2951 n hl (by omega)))

end OMA.A306471Window

theorem OMA.solution : OMA.R_oeis_a306471_R1_H2_R2.H1 := OMA.A306471Window.result
