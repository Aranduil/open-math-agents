import OMAStatements.S_oeis_a154290
import Mathlib

/-!
# Reduction oeis-a154290.R1 of Sun's conjecture for A154290

Split at `n = 200`. `H1` is the finite range `5 ≤ n ≤ 200`; it is proved below as `H1_holds`.
The set counted by `a n` is finite (all three coordinates are bounded by `n + 1`), and for each
`n` in range the kernel finds `s, t < 12` with `n - F_s - L_t` an odd prime (trial division by
`d < 15` decides primality below `225`). `H2` is the open tail `200 < n`.
-/

namespace OMA.R_oeis_a154290_R1

open OMA.S_oeis_a154290

/-- The finite range `5 ≤ n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 200 → 0 < a n

/-- The open tail `200 < n`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 0 < a n

theorem le_fib_add_one : ∀ s : ℕ, s ≤ Nat.fib s + 1
  | 0 => by simp
  | 1 => by simp
  | s + 2 => by
    have ih := le_fib_add_one (s + 1)
    have hpos : 0 < Nat.fib (s + 1) := Nat.fib_pos.mpr (by omega)
    rw [Nat.fib_add_two]
    rcases s with _ | s
    · simp
    · have h1 : 0 < Nat.fib (s + 1) := Nat.fib_pos.mpr (by omega)
      omega

theorem L_pos : ∀ t : ℕ, 0 < L t
  | 0 => by simp [L]
  | 1 => by simp [L]
  | t + 2 => by
    have := L_pos t
    simp only [L]
    omega

theorem le_L_add_one : ∀ t : ℕ, t ≤ L t + 1
  | 0 => by simp [L]
  | 1 => by simp [L]
  | t + 2 => by
    have ih := le_L_add_one (t + 1)
    have hpos := L_pos t
    simp only [L]
    omega

theorem finite_triples (n : ℕ) :
    {x : ℕ × ℕ × ℕ | x.1.Prime ∧ Odd x.1 ∧ 2 ≤ x.2.1 ∧
      x.1 + Nat.fib x.2.1 + L x.2.2 = n ∧ (Odd (Nat.fib x.2.1) ∨ Odd (L x.2.2))}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic (n + 1)).prod (Set.finite_Iic (n + 1)))).subset
  rintro ⟨p, s, t⟩ ⟨-, -, -, h, -⟩
  have hs := le_fib_add_one s
  have ht := le_L_add_one t
  simp only [Set.mem_prod, Set.mem_Iic]
  dsimp only at h ⊢
  omega

theorem prime_iff_trial {x : ℕ} (hx : x < 225) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 15, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd d hdvd with e | e
    · omega
    · subst e
      nlinarith
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
    have hlt : x.minFac < 15 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table : ∀ n < 201, n < 5 ∨ ∃ s < 12, ∃ t < 12, 2 ≤ s ∧ Nat.fib s + L t < n ∧
    (2 ≤ n - (Nat.fib s + L t) ∧ ∀ d < 15, d ≤ 1 ∨ n - (Nat.fib s + L t) < d * d ∨
      (n - (Nat.fib s + L t)) % d ≠ 0) ∧
    (n - (Nat.fib s + L t)) % 2 = 1 ∧ (Nat.fib s % 2 = 1 ∨ L t % 2 = 1) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n h5 h200
  rcases table n (by omega) with h | ⟨s, -, t, -, hs, hlt, hp, hodd, hfl⟩
  · omega
  · unfold a
    rw [Set.ncard_pos (finite_triples n)]
    refine ⟨(n - (Nat.fib s + L t), s, t), (prime_iff_trial (by omega)).mpr hp,
      Nat.odd_iff.mpr hodd, hs, by simp only; omega, ?_⟩
    rcases hfl with h | h
    · exact Or.inl (Nat.odd_iff.mpr h)
    · exact Or.inr (Nat.odd_iff.mpr h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154290.main := by
  intro h1 h2 n h5
  by_cases h : n ≤ 200
  · exact h1 n h5 h
  · exact h2 n (by omega)

end OMA.R_oeis_a154290_R1
