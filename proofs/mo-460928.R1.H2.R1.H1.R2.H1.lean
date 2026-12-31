import OMAReductions.R_mo_460928_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @retiredrats
-- Source: https://mathoverflow.net/questions/460928

-- Compare the forward increments at c and d, then separate the fifth powers.
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_mo_460928_R1_H2_R1_H1_R2.H1 := by
  intro a b c d ha hcd hdb he
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hdb.le
  rw [Nat.add_sub_cancel_left]
  have hh : (c+y)^5 + d^5 ≤ (d+y)^5 + c^5 := by
    calc
      _ = c^5 + d^5 + (5*c^4*y + 10*c^3*y^2 + 10*c^2*y^3 + 5*c*y^4 + y^5) := by ring
      _ ≤ c^5 + d^5 + (5*d^4*y + 10*d^3*y^2 + 10*d^2*y^3 + 5*d*y^4 + y^5) := by gcongr
      _ = _ := by ring
  have hp : 0 < a^5 := by positivity
  have hs : (c+y)^5 < 2*c^5 := by omega
  by_contra! h
  have lo : 1148699 * c ≤ 1000000 * (c+y) := by omega
  have bad : 1000000^5 * (2*c^5) ≤ 1000000^5 * ((c+y)^5) := by
    calc
      _ = (1000000^5 * 2) * c^5 := by ring
      _ ≤ 1148699^5 * c^5 := Nat.mul_le_mul_right _ (by decide)
      _ = (1148699 * c)^5 := by rw [mul_pow]
      _ ≤ (1000000 * (c+y))^5 := Nat.pow_le_pow_left lo _
      _ = _ := by rw [mul_pow]
  exact (Nat.not_le.mpr hs) (Nat.le_of_mul_le_mul_left bad (by decide))
