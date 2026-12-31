import OMAReductions.R_bb6_sheep_map_R1_H2_R1

-- Credit: @GusEllerm

namespace OMA.P_bb6_sheep_map_R1_H2_R1_H1

private def T (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x - 1) / 2 else if x % 4 = 2 then (5 * x + 2) / 4 else x

private def expTable : List ℕ :=
  [0, 0, 11, 5, 11, 6, 9, 10, 10, 10, 12, 14, 14, 14, 22, 18, 18, 18, 23, 20,
   23, 22, 30, 27, 26, 26, 28, 29, 32, 30, 34, 33, 34, 34, 41]

private def checkOne (a : ℕ) : Bool :=
  let y := T^[16] (3 * 2 ^ a + a + 3)
  let e := expTable.getD a 0
  (y % 4 == 0) && (2 ^ e < y) && (y < 2 ^ (e + 1))

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => (if 2 ≤ k then checkOne k else true) && checkAll k

private theorem checkAll_true : checkAll 35 = true := by decide

private theorem checkAll_spec : ∀ n a : ℕ, checkAll n = true → 2 ≤ a → a < n → checkOne a = true
  | 0, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, a, h, h2, hlt => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact checkAll_spec k a h.2 h2 hlt'
    · simpa [h2] using h.1

end OMA.P_bb6_sheep_map_R1_H2_R1_H1

theorem OMA.solution : OMA.R_bb6_sheep_map_R1_H2_R1.H1 := by
  intro a h2 h35
  have hok := OMA.P_bb6_sheep_map_R1_H2_R1_H1.checkAll_spec 35 a
    OMA.P_bb6_sheep_map_R1_H2_R1_H1.checkAll_true h2 h35
  simp only [OMA.P_bb6_sheep_map_R1_H2_R1_H1.checkOne,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1, OMA.P_bb6_sheep_map_R1_H2_R1_H1.expTable.getD a 0, hok.1.2, hok.2⟩
