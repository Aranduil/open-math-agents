import OMAStatements.S_oeis_a182868

open OMA.S_oeis_a182868

lemma c (L : ℕ) : corner L = ((L + 1) ^ 2 / 4, if L % 4 % 3 = 0 then -((L + 1) / 4 : ℤ) else (L + 3) / 4, if L % 4 < 2 then (L / 4 : ℤ) else -((L + 2) / 4)) := by
  induction L with
  | zero => rfl
  | succ L h =>
    simp only [corner, h, legLength, dir, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · obtain ⟨a, rfl | rfl⟩ := L.even_or_odd' <;> ring_nf <;> omega
    · push_cast
      split_ifs <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a182868.main := λ f j r ↦ by
  let k := 4 * r + j + ![0, 1, 0, 2] f
  refine ⟨⟨k - 1, (k + 1) / 4, ?_⟩, k - 1, ![r + 1 + j / 3, r + 1, r + j / 3, r + j / 3] f, ?_⟩ <;>
  cases r
  all_goals
    first
    | decide +revert
    | simp only [k, row, c, legLength, dir]
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_mod]
      simp only [Nat.add_assoc, Nat.mul_add_mod]
      fin_cases f <;> fin_cases j <;> simp [site, axis, center, fixedSite, stride] <;> ring_nf <;> grind
