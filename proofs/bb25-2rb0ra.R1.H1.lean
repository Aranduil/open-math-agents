import OMAReductions.R_bb25_2rb0ra_R1

-- Step bb25-2rb0ra.R1.H1: hypothesis H1 of reduction bb25-2rb0ra.R1
-- Credit: @asher-lanzone
-- H1 := ∀ n l r, run n = some ⟨A, l, s1, r⟩ → r.headD s0 ≠ s4

open OMA.S_bb25_2rb0ra State Symbol in

theorem OMA.solution : OMA.R_bb25_2rb0ra_R1.H1 := by
  intro n
  have key : ∀ c, run n = some c → (∀ x ∈ c.l, x ≠ s3 ∧ x ≠ s4) ∧
      c.r.IsChain (fun x y => y = s4 → x = s3 ∨ x = s4) ∧
      (c.q = A → c.h = s3 → c.l.headD s0 ≠ s1) ∧
      ((c.r.headD s0 = s4 → c.h = s3 ∨ c.h = s4) ∨ c.q = A ∧ c.h ≠ s1) := by
    induction n with
    | zero => rintro _ ⟨⟩; simp
    | succ n ih =>
      intro c hc
      obtain ⟨⟨q, l, h, r⟩, e, hs⟩ := Option.bind_eq_some_iff.1 hc
      have := ih _ e
      cases q <;> cases h <;> cases hs <;> cases l <;> rcases r with _ | ⟨_, _ | _⟩ <;> simp_all
  intro l r e
  simpa using (key _ e).2.2.2
