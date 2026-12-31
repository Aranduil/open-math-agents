import OMAReductions.R_oeis_a228429_R1

-- Step oeis-a228429.R1.H1: hypothesis H1 of reduction oeis-a228429.R1
-- Credit: @s618392

-- 1 < v < 1301 ^ 2 with v coprime to (min (v - 1) 1300)! is prime. The kernel finds x < 100
-- for every n.
open OMA.S_oeis_a228429 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a228429_R1.H1 := by
  intro n a b
  have P : ∀ v, 1 < v → v < 1301 ^ 2 → v.Coprime (min (v - 1) 1300).factorial → v.Prime :=
    fun v u w h => by_contra fun g => by
      have := (Nat.coprime_factorial_iff (show v ≠ 1 by omega)).1 h
      have := (Nat.not_prime_iff_minFac_lt u).1 g
      have := Nat.minFac_sq_le_self (by omega) g
      have := Nat.pow_le_pow_left (show 1301 ≤ v.minFac by omega) 2
      omega
  have H : ∀ i : Fin 301, 1 < i.1 → ∃ x : Fin 100, 0 < x.1 ∧ x.1 < i.1 ∧
      (fun v => 1 < v ∧ v < 1301 ^ 2 ∧ v.Coprime (min (v - 1) 1300).factorial)
        (p 39 x.1 + p 40 (i.1 - x.1)) := by
    decide +kernel
  obtain ⟨x, c, d, e, f, g⟩ := H ⟨n, by omega⟩ a
  simp only at d e f g
  exact ⟨x, n - x, c, by omega, by omega, P _ e f g⟩
