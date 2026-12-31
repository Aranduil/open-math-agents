import OMAStatements.S_oeis_a282412_c2
import Mathlib

/-!
Three invariants of the automaton: the state is symmetric in y, outside the diamond
|x| + |y| ≤ t it equals the parity of t (the background flips at every step), and for t ≥ 2
the axis cells with |x| ≤ t are all ON for even t and all OFF for odd t (by symmetry the two
vertical neighbours of an axis cell agree, which is all the rule needs). So a(n) is a repunit
for even n and 0 for odd n; the three clauses follow by arithmetic.
-/

open OMA.S_oeis_a282412_c2 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282412_c2.main := by
  have sym : ∀ t x y, state t x (-y) = state t x y := by
    intro t
    induction t with
    | zero =>
      intro x y
      show decide (x = 0 ∧ -y = 0) = decide (x = 0 ∧ y = 0)
      simp only [neg_eq_zero]
    | succ t ih =>
      intro x y
      show step (state t) x (-y) = step (state t) x y
      unfold step
      rw [ih x y, ih (x - 1) y, ih (x + 1) y, show -y - 1 = -(y + 1) by ring,
        show -y + 1 = -(y - 1) by ring, ih x (y + 1), ih x (y - 1)]
      congr 1
      ring
  have cone : ∀ t x y, t < x.natAbs + y.natAbs → state t x y = decide (t % 2 = 1) := by
    intro t
    induction t with
    | zero =>
      intro x y h
      have hne : ¬ (x = 0 ∧ y = 0) := by omega
      show decide (x = 0 ∧ y = 0) = decide (0 % 2 = 1)
      rw [decide_eq_false hne]
      rfl
    | succ t ih =>
      intro x y h
      show step (state t) x y = decide ((t + 1) % 2 = 1)
      unfold step
      rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
      · have h1 : (t + 1) % 2 = 1 := by omega
        rw [h0, h1]
        decide +kernel
      · have h1 : (t + 1) % 2 = 0 := by omega
        rw [h0, h1]
        decide +kernel
  have axis : ∀ t, 2 ≤ t → ∀ x : ℤ, x.natAbs ≤ t → state t x 0 = decide (t % 2 = 0) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro x hx
      have h1 : -2 ≤ x := by omega
      have h2 : x ≤ 2 := by omega
      interval_cases x <;> decide +kernel
    | succ t ht ih =>
      intro x hx
      show step (state t) x 0 = decide ((t + 1) % 2 = 0)
      unfold step
      have hud : state t x (0 - 1) = state t x (0 + 1) := by
        rw [show (0 : ℤ) - 1 = -(0 + 1) by ring]
        exact sym t x (0 + 1)
      rw [hud]
      by_cases hlt : x.natAbs < t
      · rw [ih x (by omega), ih (x - 1) (by omega), ih (x + 1) (by omega)]
        generalize state t x (0 + 1) = u
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
        · have h1 : (t + 1) % 2 = 1 := by omega
          rw [h0, h1]
          cases u <;> decide +kernel
        · have h1 : (t + 1) % 2 = 0 := by omega
          rw [h0, h1]
          cases u <;> decide +kernel
      · have hc : x = (t : ℤ) ∨ x = -(t : ℤ) ∨ x = (t : ℤ) + 1 ∨ x = -((t : ℤ) + 1) := by
          omega
        rcases hc with hc | hc | hc | hc
        · rw [ih x (by omega), ih (x - 1) (by omega), cone t (x + 1) 0 (by omega),
            cone t x (0 + 1) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
          · have h1 : (t + 1) % 2 = 1 := by omega
            rw [h0, h1]
            decide +kernel
          · have h1 : (t + 1) % 2 = 0 := by omega
            rw [h0, h1]
            decide +kernel
        · rw [ih x (by omega), cone t (x - 1) 0 (by omega), ih (x + 1) (by omega),
            cone t x (0 + 1) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
          · have h1 : (t + 1) % 2 = 1 := by omega
            rw [h0, h1]
            decide +kernel
          · have h1 : (t + 1) % 2 = 0 := by omega
            rw [h0, h1]
            decide +kernel
        · rw [cone t x 0 (by omega), ih (x - 1) (by omega), cone t (x + 1) 0 (by omega),
            cone t x (0 + 1) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
          · have h1 : (t + 1) % 2 = 1 := by omega
            rw [h0, h1]
            decide +kernel
          · have h1 : (t + 1) % 2 = 0 := by omega
            rw [h0, h1]
            decide +kernel
        · rw [cone t x 0 (by omega), cone t (x - 1) 0 (by omega), ih (x + 1) (by omega),
            cone t x (0 + 1) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
          · have h1 : (t + 1) % 2 = 1 := by omega
            rw [h0, h1]
            decide +kernel
          · have h1 : (t + 1) % 2 = 0 := by omega
            rw [h0, h1]
            decide +kernel
  have hev : ∀ n, 2 ≤ n → n % 2 = 0 →
      a n = ∑ i ∈ Finset.range (n + 1), (10 : ℕ) ^ (n - i) := by
    intro n hn h
    unfold a
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [axis n hn (i : ℤ) (by omega), h]
    simp
  have hodd : ∀ n, 2 ≤ n → n % 2 = 1 → a n = 0 := by
    intro n hn h
    unfold a
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [axis n hn (i : ℤ) (by omega), h]
    simp
  have G : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (10 : ℕ) ^ (n - i) =
      ∑ i ∈ Finset.range (n + 1), (10 : ℕ) ^ i :=
    fun n => Finset.sum_flip (fun k => (10 : ℕ) ^ k)
  have hT : ∀ n, 2 ≤ n → n % 2 = 0 → (a n : ℤ) * 9 = 10 ^ (n + 1) - 1 := by
    intro n hn h
    rw [hev n hn h, G n]
    push_cast
    linarith [geom_sum_mul (10 : ℤ) (n + 1)]
  have v0 : a 0 = 1 := by decide +kernel
  have v1 : a 1 = 10 := by decide +kernel
  have v2 : a 2 = 111 := by decide +kernel
  have v3 : a 3 = 0 := hodd 3 (by norm_num) (by norm_num)
  have v4 : a 4 = 11111 := by decide +kernel
  have v5 : a 5 = 0 := hodd 5 (by norm_num) (by norm_num)
  have p2 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have e1 := hT (m + 4) (by omega) (by omega)
      have e2 := hT (m + 2) (by omega) (by omega)
      have e3 := hT m (by omega) h
      have q1 : (10 : ℤ) ^ (m + 4 + 1) = 10000 * 10 ^ (m + 1) := by ring
      have q2 : (10 : ℤ) ^ (m + 2 + 1) = 100 * 10 ^ (m + 1) := by ring
      linarith
    · rw [hodd (m + 4) (by omega) (by omega), hodd (m + 2) (by omega) (by omega),
        hodd m (by omega) h]
      simp
  refine ⟨?_, p2, ?_⟩
  · intro n hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e : (1 + (-1 : ℤ) ^ n) * (10 ^ (1 + n) - 1) = 18 * (a n : ℤ) := by
        rw [(Nat.even_iff.mpr h).neg_one_pow, add_comm 1 n]
        linarith [hT n hn h]
      rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
    · rw [(Nat.odd_iff.mpr h).neg_one_pow, hodd n hn h]
      simp
  · have c101 : (C (101 : ℤ) : ℤ⟦X⟧) = 101 := map_ofNat C 101
    have c100 : (C (100 : ℤ) : ℤ⟦X⟧) = 100 := map_ofNat C 100
    have c10 : (C (10 : ℤ) : ℤ⟦X⟧) = 10 := map_ofNat C 10
    have c1010 : (C (1010 : ℤ) : ℤ⟦X⟧) = 1010 := map_ofNat C 1010
    have c1000 : (C (1000 : ℤ) : ℤ⟦X⟧) = 1000 := map_ofNat C 1000
    have key : ∀ F : ℤ⟦X⟧, F * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
        F - F * X ^ 2 * C (101 : ℤ) + F * X ^ 4 * C (100 : ℤ) := by
      intro F
      rw [c101, c100]
      ring
    have rhs : (1 + 10 * X + 10 * X ^ 2 - 1010 * X ^ 3 + 1000 * X ^ 5 : ℤ⟦X⟧) =
        1 + X ^ 1 * C (10 : ℤ) + X ^ 2 * C (10 : ℤ) - X ^ 3 * C (1010 : ℤ)
          + X ^ 5 * C (1000 : ℤ) := by
      rw [c10, c1010, c1000]
      ring
    rw [key, rhs]
    ext n
    simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_one,
      coeff_mk]
    by_cases h6 : 5 < n
    · have r := p2 n h6
      rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega),
        if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega),
        if_neg (show ¬ n = 5 by omega), r]
      ring
    · have h5 : n ≤ 5 := by omega
      interval_cases n
      · norm_num [v0]
      · norm_num [v1]
      · norm_num [v2, v0]
      · norm_num [v3, v1]
      · norm_num [v4, v2, v0]
      · norm_num [v5, v3, v1]
