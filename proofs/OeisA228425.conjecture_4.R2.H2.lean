import OMAReductions.R_OeisA228425_conjecture_4_R2

-- Credit: @qwe75983 with OpenAI Codex
-- Source: OeisA228425.conjecture_4.R2 by @TheBeems

-- For at least four sides, the polygonal number of index t lies between
-- t² and m t². This gives both estimates for every positive split of n.

private theorem polygonBounds {m t : ℕ} (hm : 4 ≤ m) (ht : 0 < t) :
    t ^ 2 ≤ Nat.polygonalNumber m t ∧ Nat.polygonalNumber m t ≤ m * t ^ 2 := by
  unfold Nat.polygonalNumber
  have e : t * (t - 1) + t = t ^ 2 := by
    calc
      _ = t * (t - 1 + 1) := by ring
      _ = t ^ 2 := by rw [show t - 1 + 1 = t by omega, pow_two]
  rw [mul_assoc]
  have lo := Nat.mul_le_mul_right (t * (t - 1)) (show 2 ≤ m - 2 by omega)
  have hi : (m - 2) * (t * (t - 1)) + 2 * (t * (t - 1)) + m * t = m * t ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel (by omega : 2 ≤ m), ← mul_add, e]
  have ht' : t ≤ m * t := Nat.le_mul_of_pos_left t (by omega)
  omega

theorem OMA.solution : OMA.R_OeisA228425_conjecture_4_R2.H2 := by
  intro m hm
  apply Filter.Eventually.of_forall
  intro n x y hx hy h
  obtain ⟨lx, ux⟩ := polygonBounds (m := 5) (by decide) hx
  obtain ⟨ly, uy⟩ := polygonBounds (m := m) (by omega) hy
  constructor
  · have hlt : n / 4 < x ∨ n / 4 < y := by omega
    rcases hlt with lt | lt
    · exact lt_of_lt_of_le (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0))
        (lx.trans (Nat.le_add_right _ _))
    · exact lt_of_lt_of_le (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0))
        (ly.trans (Nat.le_add_left _ _))
  · apply lt_of_le_of_lt _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((m + 5) * n ^ 2))
    rw [add_mul, add_comm (m * n ^ 2)]
    exact Nat.add_le_add
      (ux.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : x ≤ n) 2)))
      (uy.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : y ≤ n) 2)))
