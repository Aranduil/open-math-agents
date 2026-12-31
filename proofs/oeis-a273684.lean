import OMAStatements.S_oeis_a273684

/-!
# A273684: Rule 857 and Rule 841 generate the same pattern from one ON cell

The two codes differ only in the bit for an OFF cell with exactly two ON neighbours.
* `o`: outside the square `[-t,t]²` both automata show the background (ON from stage 1 on).
* `b`: so for the stages `t ≤ 2` only the 25 cells with `|x|, |y| ≤ 2` have to be evaluated.
* `e`: from stage 2 on every cell with `x + y + t` odd is ON under Rule 841.
Hence an OFF cell has four ON neighbours from stage 2 on and the differing bit is never read.
-/

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273684 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273684.main := by
  have o (r : ℕ) (hr : r = 841 ∨ r = 857) (t : ℕ) : ∀ x y : ℤ,
      ¬(-(t:ℤ) ≤ x ∧ x ≤ t ∧ -(t:ℤ) ≤ y ∧ y ≤ t) → state r t x y = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [state] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [state, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      rcases hr with rfl | rfl <;> cases t <;> simp <;> decide
  have b (t : ℕ) (ht : t ≤ 2) (x y : ℤ) : state 857 t x y = state 841 t x y ∧
      (t = 2 → (x + y) % 2 = 1 → state 841 t x y = true) := by
    by_cases hd : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
    · obtain ⟨_,_,_,_⟩ := hd
      interval_cases t <;> interval_cases x <;> interval_cases y <;> decide
    · rw [o 857 (.inr rfl) t x y (by omega), o 841 (.inl rfl) t x y (by omega)]
      exact ⟨rfl, fun h _ => by simp [h]⟩
  -- Propagate equality and the parity invariant together.
  have e (t : ℕ) : ∀ x y : ℤ, state 857 t x y = state 841 t x y ∧
      (2 ≤ t → (x+y+t)%2=1 → state 841 t x y = true) := by
    induction t with
    | zero => intro x y;exact ⟨rfl,by omega⟩
    | succ t ih =>
      intro x y
      by_cases ht : t < 2
      · have h := b (t+1) ht x y
        exact ⟨h.1,fun _ _ => h.2 (by omega) (by omega)⟩
      have k (u v : ℤ) := (ih u v).2 (by omega)
      rw [state,state,show state 857 t = state 841 t by funext u v;exact (ih u v).1]
      rcases Int.emod_two_eq_zero_or_one (x+y+t) with h|h
      · rw [k (x-1) y (by omega), k (x+1) y (by omega), k x (y-1) (by omega), k x (y+1) (by omega)]
        cases state 841 t x y <;> exact ⟨by decide,fun _ _ => by decide⟩
      · refine ⟨?_,by omega⟩
        rw [k x y h]
        cases state 841 t (x - 1) y <;> cases state 841 t (x + 1) y <;>
          cases state 841 t x (y - 1) <;> cases state 841 t x (y + 1) <;> decide
  intro n
  simp only [a,count,fun t x y => (e t x y).1]
