import OMAReductions.R_oeis_a076980_R1_H3_R1_H2_R1

-- Step oeis-a076980.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a076980.R1.H3.R1.H2.R1
-- Credit: @SultanovIlnur

open OMA.S_oeis_a076980

private lemma leyland_mem {m : ℕ} (hm : IsLeyland m) (hlo : 301 ≤ m) (hhi : m ≤ 601) :
    m = 320 ∨ m = 368 ∨ m = 512 ∨ m = 593 := by
  rcases hm with rfl | ⟨x, y, hx, hy, rfl⟩
  · omega
  · have hxle : x ≤ 9 := by
      by_contra hgt
      have hx10 : 10 ≤ x := by omega
      have h1 : 2 ^ 10 ≤ y ^ x := by
        calc 2 ^ 10 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) hx10
          _ ≤ y ^ x := Nat.pow_le_pow_left (by omega) x
      omega
    have hyle : y ≤ 9 := by
      by_contra hgt
      have hy10 : 10 ≤ y := by omega
      have h1 : 2 ^ 10 ≤ x ^ y := by
        calc 2 ^ 10 ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hy10
          _ ≤ x ^ y := Nat.pow_le_pow_left (by omega) y
      omega
    have hcheck : ∀ a < 10, ∀ b < 10,
        (2 ≤ a ∧ 2 ≤ b ∧ 301 ≤ a ^ b + b ^ a ∧ a ^ b + b ^ a ≤ 601) →
        (a ^ b + b ^ a = 320 ∨ a ^ b + b ^ a = 368 ∨ a ^ b + b ^ a = 512 ∨ a ^ b + b ^ a = 593) := by
      decide +kernel
    exact hcheck x (by omega) y (by omega) ⟨hx, hy, hlo, hhi⟩

theorem OMA.solution : OMA.R_oeis_a076980_R1_H3_R1_H2_R1.H1 := by
  intro p q hlo hhi _ _ hpq hno u v hu hv hpu huv hvq
  exfalso
  have hqle : q ≤ 601 := by
    by_contra hgt
    exact hno 601 (by omega) (by omega) (by norm_num)
  have hum := leyland_mem hu (by omega) (by omega)
  have hvm := leyland_mem hv (by omega) (by omega)
  rcases hum with rfl | rfl | rfl | rfl <;> rcases hvm with rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | exact hno 331 (by omega) (by omega) (by norm_num)
    | exact hno 373 (by omega) (by omega) (by norm_num)
    | exact hno 521 (by omega) (by omega) (by norm_num)
