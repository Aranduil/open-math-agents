import OMAReductions.R_mo_460928_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @retiredrats
-- Source: https://mathoverflow.net/questions/460928

-- 4(b^5-d^5)+(b-d)^5 = 5(b-d)(b²+d²)². The second square recovers b+d.
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_mo_460928_R1_H2_R1_H1_R2.H2 := by
  intro a b c d y m hac hy hb hc he
  have hpow : ∀ u : ℕ, (u+y)^5 % y = u^5 % y := by
    intro u
    rw [Nat.pow_mod, Nat.add_mod_right, ← Nat.pow_mod]
  have hm : m^5 % y = a^5 % y := by
    have e : a^5 + d^5 ≡ m^5 + d^5 [MOD y] := by
      change (a^5 + d^5) % y = (m^5 + d^5) % y
      calc
        _ = (a^5 + b^5) % y := by rw [hb, Nat.add_mod, Nat.add_mod (a^5) ((d+y)^5), hpow]
        _ = (c^5 + d^5) % y := by rw [he]
        _ = _ := by rw [hc, Nat.add_mod, Nat.add_mod (m^5) (d^5), hpow]
    exact (Nat.ModEq.add_right_cancel' (d^5) e).symm
  have hv : 4*(c^5-a^5)+y^5 = 5*y*(b^2+d^2)^2 := by
    have pp := Nat.pow_le_pow_left hac 5
    have hsub : b^5 = (c^5-a^5)+d^5 := by omega
    have hid : 4*b^5+y^5 = 5*y*(b^2+d^2)^2+4*d^5 := by rw [hb]; ring
    omega
  have hz : ((4*(c^5-a^5)+y^5) / (5*y)).sqrt = b^2+d^2 := by
    rw [hv, Nat.mul_div_cancel_left _ (by positivity), Nat.sqrt_eq']
  have hs : 2*(b^2+d^2) = (b+d)^2+y^2 := by rw [hb]; ring
  dsimp only
  rw [hz, show 2*(b^2+d^2)-y^2 = (b+d)^2 by omega, Nat.sqrt_eq']
  exact ⟨hm,hv,hs,rfl⟩
