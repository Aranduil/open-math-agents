import OMAStatements.S_mo_375541

open OMA.S_mo_375541

namespace OMA.P_mo_375541

theorem le_iff : ∀ n (g h : Game), sizeOf g + sizeOf h < n → (conwayLE g h ↔ value g ≤ value h)
  | 0, _, _, _ => by omega
  | n + 1, g, h, hs => by
    cases g <;> cases h <;> unfold conwayLE <;> simp at hs <;>
      simp (disch := simp; omega) [le_iff n, value] <;> omega

theorem iterL (k : ℕ) : value ((fun g => Game.left g)^[k] .zero) = k := by
  induction k <;> simp [Function.iterate_succ_apply', value, *]; omega

theorem iterR (k : ℕ) : value ((fun g => Game.right g)^[k] .zero) = -k := by
  induction k <;> simp [Function.iterate_succ_apply', value, *]; omega

theorem plays (a : Bool) : ∀ k n, (step a)^[k] n = 1 → PlaysToOne a n (build a k n)
  | 0, n, h => by obtain rfl : n = 1 := h; exact .stop
  | k + 1, n, h => by
    by_cases h1 : n = 1
    · subst h1; exact .stop
    have ih := plays a k _ h
    unfold build; simp only [h1, if_false]; split
    exacts [.even h1 ‹_› ih, .odd h1 ‹_› ih]

end OMA.P_mo_375541

open OMA.P_mo_375541 in
theorem OMA.solution : type_of% @OMA.S_mo_375541.main := by
  refine ⟨fun g h => le_iff _ g h (Nat.lt_succ_self _), ?_, plays⟩
  rintro ((_ | n) | n)
  · rfl
  · rw [canonical, iterL]; simp
  · rw [canonical, iterR]; simp [Int.negSucc_eq]
