import OMAReductions.R_bb25_peculiar_pattern_R1_H2_R1

-- Step bb25-peculiar-pattern.R1.H2.R1.H1: hypothesis H1 of reduction bb25-peculiar-pattern.R1.H2.R1
-- Credit: @asher-lanzone
-- H1 := ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨B, l, s2, [s1, s1]⟩

section
open OMA.S_bb25_peculiar_pattern State Symbol

-- Class of the right tape: 0 blank, 1 = [1], 2 = [1,1], 3 = [0,1], 4 long, 5 impossible.
private def push : Symbol → ℕ → ℕ
  | s0, 0 => 0
  | s1, 0 => 1
  | s1, 1 => 2
  | s0, 1 => 3
  | s0, 2 | s1, 2 | s1, 3 | s2, 3 | _, 4 => 4
  | _, _ => 5

-- A run can enter a halting configuration, but cannot leave it.
-- Admitting B4 for class 1 therefore lets us share the class 2 test.
-- The allowed state, left neighbour and head symbol for each class.
private def Ok (q : State) (lh h : Symbol) : ℕ → Prop
  | 0 => (h = s0 ∨ h = s1) ∧ (q = A ∧ (lh = s0 ∨ lh = s2) ∨ q = B ∧ (lh = s1 ∨ lh = s3))
  | 1 | 2 => q = A ∧ (h = s0 ∨ h = s1) ∧ (lh = s2 ∨ lh = s3) ∨
      q = B ∧ h ≠ s2 ∧ (h = s0 → lh ≠ s2)
  | 3 => q = A ∨ h = s1 ∨ h = s2
  | 4 => True
  | _ => False

private lemma move_right {q q' : State} {lh h b : Symbol} (x : Symbol) (m : ℕ)
    (hm : Ok q lh h (push x m)) (ht : table q h = some (b, true, q')) :
    s0 ≠ b ∧ Ok q' b x m := by
  revert hm
  cases q <;> cases h <;> cases ht <;> cases x <;>
    rcases m with _ | _ | _ | _ | _ | m <;> simp [push, Ok]

private lemma move_left {q q' : State} {lh h b x : Symbol} {m : ℕ} (hm : Ok q lh h m)
    (ht : table q h = some (b, false, q')) (hx : lh = s0 → x = s0) :
    Ok q' x lh (push b m) := by
  revert hm
  cases q <;> cases h <;> cases ht <;> cases lh <;>
    rcases m with _ | _ | _ | _ | _ | m <;> simp [push, Ok, hx]

private lemma inv_run (n : ℕ) : ∀ c, run n = some c →
    s0 ∉ c.l ∧ Ok c.q (c.l.headD s0) c.h (c.r.foldr push 0) := by
  induction n with
  | zero => rintro _ ⟨⟩; simp [Ok]
  | succ n ih =>
    intro c hc
    obtain ⟨⟨q, l, h, r⟩, e, hs⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨hl, hok⟩ := ih _ e
    have he : r.foldr push 0 = push (r.headD s0) (r.tail.foldr push 0) := by cases r <;> rfl
    cases q <;> cases h <;> cases hs
    all_goals first
      | exact (move_right _ _ (he ▸ hok) rfl).imp_left (List.not_mem_cons_of_ne_of_not_mem · hl)
      | exact ⟨fun m => hl (List.mem_of_mem_tail m), move_left hok rfl fun _ => by cases l <;> simp_all⟩

theorem OMA.solution : OMA.R_bb25_peculiar_pattern_R1_H2_R1.H1 := by
  intro n _ h
  simpa [Ok, push] using (inv_run n _ h).2

end

