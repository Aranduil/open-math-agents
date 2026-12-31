import OMAStatements.S_bb25_cell_155
import Mathlib

-- Reduction bb25-cell-155.R1
-- Credit: @Pampasgras
-- Credit: @survexman (note of 24 Dec 2026: the machine can only halt at the right frontier)
-- When the head comes back to a cell, every cell on its right is 1, 2 or 4 and the last cell is 4. B on that last
-- cell turns it into 4 2 1 4, so the last cell is 4 again. It can stop being 4 only after B runs onto a final pair
-- 4 4, coming from a cell 1 (H1) or from a cell 2 (H2). Without these two events state B never reads a 3.
-- Tested by computation, not proved: neither event occurs in the first 6 * 10^9 steps, nor until the right end
-- reaches cell 80 in an exact faster model. Some random tapes do reach each of them, so neither is a local fact
-- about the last few cells; they become rarer the further the right end has moved.
namespace OMA.R_bb25_cell_155_R1
open OMA.S_bb25_cell_155
open State Symbol

/-- State B never reads a 1 with exactly 4 4 left on its right. -/
def H1 : Prop :=
  ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨B, l, s1, [s4, s4]⟩

/-- State B never reads a 2 with exactly 4 4 left on its right. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨B, l, s2, [s4, s4]⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb25_cell_155.main := by
  intro one two
  -- the head is left of the last cell, which is 4
  let normal := fun c : Cfg =>
    s0 ∉ c.l ∧ (c.h = s0 → c.l = []) ∧ s0 ∉ c.r ∧ s3 ∉ c.r ∧ (∃ t, c.r = t ++ [s4]) ∧
    3 ≤ c.l.length + c.r.length ∧ (c.q = B → c.h ≠ s0 ∧ c.h ≠ s3) ∧
    (c.q = A → c.h = s3 → c.r ≠ [s4]) ∧ (c.q = B → c.h = s4 → c.r ≠ [s4])
  -- the twelve steps in which B on the last cell 4 turns it into 4 2 1 4
  let growing := fun c : Cfg => ∃ l : List Symbol, s0 ∉ l ∧
    (c = ⟨B, l, s4, []⟩ ∨ c = ⟨A, l, s0, []⟩ ∨ c = ⟨B, s1 :: l, s0, []⟩ ∨ c = ⟨B, l, s1, [s2]⟩ ∨
     c = ⟨B, s3 :: l, s2, []⟩ ∨ c = ⟨B, s4 :: s3 :: l, s0, []⟩ ∨ c = ⟨B, s3 :: l, s4, [s2]⟩ ∨
     c = ⟨A, s2 :: s3 :: l, s2, []⟩ ∨ c = ⟨A, s3 :: l, s2, [s4]⟩ ∨ c = ⟨A, l, s3, [s4, s4]⟩ ∨
     c = ⟨A, s1 :: l, s4, [s4]⟩ ∨ c = ⟨A, l, s1, [s1, s4]⟩)
  -- A moves left: the last cell is not touched
  have left (l t : List Symbol) (y : Symbol) (l0 : s0 ∉ l) (t0 : s0 ∉ t) (t3 : s3 ∉ t) (y0 : y ≠ s0)
      (y3 : y ≠ s3) (len : 1 ≤ l.length - 1 + t.length) :
      normal ⟨A, l.tail, l.headD s0, y :: (t ++ [s4])⟩ := by
    refine ⟨fun h => l0 (List.mem_of_mem_tail h), ?_, by simp [t0, y0.symm], by simp [t3, y3.symm],
      ⟨y :: t, rfl⟩, ?_, by simp, by simp, by simp⟩
    · cases l with
      | nil => simp
      | cons x xs =>
        intro h
        simp only [List.headD_cons] at h
        subst h
        simp at l0
    · cases l <;> simp at len ⊢ <;> omega
  -- the head moves right and does not reach the last cell
  have right (q : State) (l t : List Symbol) (y x : Symbol) (l0 : s0 ∉ l) (t0 : s0 ∉ t) (t3 : s3 ∉ t)
      (y0 : y ≠ s0) (x0 : x ≠ s0) (x3 : x ≠ s3) (len : 1 ≤ l.length + t.length)
      (hx : q = B → x = s4 → t ≠ []) : normal ⟨q, y :: l, x, t ++ [s4]⟩ := by
    refine ⟨by simp [l0, y0.symm], fun h => absurd h x0, by simp [t0], by simp [t3], ⟨t, rfl⟩, ?_,
      fun _ => ⟨x0, x3⟩, fun _ h => absurd h x3, ?_⟩
    · simp; omega
    · intro hq h e
      exact hx hq h (by simpa using e)
  have live (n : ℕ) : ∃ c, run n = some c ∧ (normal c ∨ growing c) := by
    induction n with
    | zero => exact ⟨⟨A, [], s0, []⟩, rfl, .inr ⟨[], by simp, by simp⟩⟩
    | succ n ih =>
      obtain ⟨c, hc, hn | hg⟩ := ih
      · obtain ⟨q, l, h, r⟩ := c
        have no1 : q = B → h = s1 → r ≠ [s4, s4] := by
          rintro rfl rfl rfl; exact one n l hc
        have no2 : q = B → h = s2 → r ≠ [s4, s4] := by
          rintro rfl rfl rfl; exact two n l hc
        obtain ⟨l0, hl, r0, r3, ⟨t, ht⟩, len, hB, hA3, hB4⟩ := hn
        dsimp only at l0 hl r0 r3 ht len hB hA3 hB4
        rw [run, hc]
        rcases t with _ | ⟨x, t⟩
        · -- only the last cell is right of the head
          simp only [List.nil_append] at ht
          subst ht
          cases q <;> cases h
          · simp [hl rfl] at len
          · exact ⟨_, rfl, .inl (left l [] s2 l0 (by simp) (by simp) (by simp) (by simp) (by simp at len ⊢; omega))⟩
          · exact ⟨_, rfl, .inl (left l [] s4 l0 (by simp) (by simp) (by simp) (by simp) (by simp at len ⊢; omega))⟩
          · exact absurd rfl (hA3 rfl rfl)
          · exact ⟨_, rfl, .inl (left l [] s1 l0 (by simp) (by simp) (by simp) (by simp) (by simp at len ⊢; omega))⟩
          · exact absurd rfl (hB rfl).1
          · exact ⟨_, rfl, .inr ⟨s3 :: l, by simp [l0], .inl rfl⟩⟩
          · exact ⟨_, rfl, .inr ⟨s4 :: l, by simp [l0], .inl rfl⟩⟩
          · exact absurd rfl (hB rfl).2
          · exact absurd rfl (hB4 rfl rfl)
        · simp only [List.cons_append] at ht
          subst ht
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at r0 r3
          obtain ⟨x0, t0, -⟩ := r0
          obtain ⟨x3, t3, -⟩ := r3
          simp only [List.length_cons, List.length_append, List.length_nil] at len
          have m0 : s0 ∉ x :: t := by simp [x0, t0]
          have m3 : s3 ∉ x :: t := by simp [x3, t3]
          have len2 : 1 ≤ l.length - 1 + (x :: t).length := by
            simp only [List.length_cons]
            omega
          cases q <;> cases h
          · obtain rfl := hl rfl
            exact ⟨_, rfl, .inl (right B [] t s1 x l0 t0 t3 (by simp) (Ne.symm x0) (Ne.symm x3)
              (by simp at len ⊢; omega) (by rintro - - rfl; simp at len))⟩
          · exact ⟨_, rfl, .inl (left l (x :: t) s2 l0 m0 m3 (by simp) (by simp) len2)⟩
          · exact ⟨_, rfl, .inl (left l (x :: t) s4 l0 m0 m3 (by simp) (by simp) len2)⟩
          · exact ⟨_, rfl, .inl (right A l t s1 x l0 t0 t3 (by simp) (Ne.symm x0) (Ne.symm x3)
              (by omega) (by simp))⟩
          · exact ⟨_, rfl, .inl (left l (x :: t) s1 l0 m0 m3 (by simp) (by simp) len2)⟩
          · exact absurd rfl (hB rfl).1
          · exact ⟨_, rfl, .inl (right B l t s3 x l0 t0 t3 (by simp) (Ne.symm x0) (Ne.symm x3)
              (by omega) (by rintro - rfl rfl; exact no1 rfl rfl rfl))⟩
          · exact ⟨_, rfl, .inl (right B l t s4 x l0 t0 t3 (by simp) (Ne.symm x0) (Ne.symm x3)
              (by omega) (by rintro - rfl rfl; exact no2 rfl rfl rfl))⟩
          · exact absurd rfl (hB rfl).2
          · exact ⟨_, rfl, .inl (right A l t s2 x l0 t0 t3 (by simp) (Ne.symm x0) (Ne.symm x3)
              (by omega) (by simp))⟩
      · obtain ⟨l, l0, hg⟩ := hg
        rw [run, hc]
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, rfl, .inr ⟨s2 :: l, by simp [l0], by simp⟩⟩
        iterate 10 exact ⟨_, rfl, .inr ⟨l, l0, by simp⟩⟩
        · exact ⟨_, rfl, .inl (left l [s1] s2 l0 (by simp) (by simp) (by simp) (by simp) (by simp))⟩
  intro n h
  obtain ⟨c, hc, _⟩ := live n
  rw [h] at hc
  contradiction

end OMA.R_bb25_cell_155_R1
