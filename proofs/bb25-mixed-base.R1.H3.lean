import OMAReductions.R_bb25_mixed_base_R1

open OMA.S_bb25_mixed_base Symbol in
private theorem invH3_run : ∀ n {c}, run n = some c →
    s0 ∉ c.r.tail ∧ (s0 ∉ c.r ∨ c.q = .A ∧ c.h = s0) ∧ (c.q = .B → s4 = c.h → c.l.headD s0 = s0) ∧
    (c.q = .A → s0 = c.h → s4 ≠ c.r.headD s0) ∧ s4 ∉ c.l
  | 0, _, rfl => by simp
  | n + 1, _, hr => by
    obtain ⟨⟨q, l, h, r⟩, h0, hs⟩ := Option.bind_eq_some_iff.1 hr
    cases invH3_run n h0
    cases q <;> cases h <;> cases hs <;> cases l <;> obtain _|⟨_,_|_⟩ := r <;> simp_all

theorem OMA.solution : OMA.R_bb25_mixed_base_R1.H3 := by
  intro n q l h r hr
  cases invH3_run n hr
  simp_all
