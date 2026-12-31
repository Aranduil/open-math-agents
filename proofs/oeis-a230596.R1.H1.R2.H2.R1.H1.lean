import OMAReductions.R_oeis_a230596_R1_H1_R2_H2_R1

-- Step oeis-a230596.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a230596.R1.H1.R2.H2.R1
-- Credit: @sashaMSU

-- For n = 30i + 19 use the row (x, y, z, p, t) with index i.
-- The two rows with x > 1 are 229 = 66 + 78 + 85 and 469 = 6 + 73 + 390.
private def row (i : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let rows : List (Nat × Nat × Nat × Nat × Nat) :=
    [(1, 3, 15, 3, 9), (1, 9, 39, 3, 26), (1, 33, 45, 3, 54),
     (1, 24, 84, 3, 63), (1, 30, 108, 3, 80), (1, 9, 159, 3, 53),
     (1, 18, 180, 3, 80), (66, 78, 85, 23, 935), (1, 69, 189, 3, 161),
     (1, 15, 273, 3, 90), (1, 150, 168, 3, 224), (1, 3, 345, 3, 45),
     (1, 9, 369, 3, 81), (1, 204, 204, 3, 288), (1, 183, 255, 3, 305),
     (6, 73, 390, 7, 584), (1, 3, 495, 3, 54), (1, 18, 510, 3, 135)]
  rows.getD i (0, 0, 0, 0, 0)

private abbrev valid (n x y z p t : Nat) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x * y * z = t * (t + 1) / 2 ∧
  p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

theorem OMA.progression19 (n : Nat) (hi : n < 559) (hr : n % 30 = 19) :
    ∃ x y z p t : Nat, (p = 3 ∨ p = 7 ∨ p = 23) ∧ valid n x y z p t := by
  have check : ∀ i : Fin 18,
      let (x, y, z, p, t) := row i.val
      (p = 3 ∨ p = 7 ∨ p = 23) ∧ valid (30 * i.val + 19) x y z p t := by
    decide +kernel
  let i : Fin 18 := ⟨n / 30, by omega⟩
  have he : 30 * i.val + 19 = n := by dsimp [i]; omega
  have h := check i
  rw [he] at h
  rcases hw : row i.val with ⟨x, y, z, p, t⟩
  rw [hw] at h
  exact ⟨x, y, z, p, t, h⟩

theorem OMA.solution : OMA.R_oeis_a230596_R1_H1_R2_H2_R1.H1 := by
  intro n hi hr _
  obtain ⟨x, y, z, p, t, _, h⟩ := OMA.progression19 n (by omega) hr
  exact ⟨x, y, z, p, t, h⟩
