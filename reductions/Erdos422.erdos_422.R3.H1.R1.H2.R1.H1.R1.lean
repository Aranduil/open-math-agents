import OMAReductions.R_Erdos422_erdos_422_R3_H1_R1_H2_R1

-- Reduction Erdos422.erdos_422.R3.H1.R1.H2.R1.H1.R1
-- of step Erdos422.erdos_422.R3.H1.R1.H2.R1.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1.R1.H2.R1.H1 (dyadic lower anchor
`12 * 2^k ≤ 25 * f(2^k)`) via one-step recurrence expansion and the empirically
optimal `w = 1/3` affine decomposition (fully constructive: `[propext, Quot.sound]`).

For `n = 2^k` (`k ≥ 2`), let `a = n - f(n - 1)`, `b = n - f(n - 2)`, `S = a + b`,
`F = f a + f b = f n`.
- H1 (Argument-sum lower bound): `97 * 2^k ≤ 100 * S` (`S/n ≥ 0.97`; observed over
  all `k = 17..28` through `2^28 = 268,435,456`: `min S/n = 0.976311`).
- H2 (Affine residual lower bound): `100 * S + 47 * 2^k ≤ 300 * F` (`y - x/3 ≥ -0.01`;
  observed over `k = 17..28`: `min = -0.005960`).

Combining H1 and H2 yields `144 * 2^k ≤ 300 * F`, i.e., `12 * 2^k ≤ 25 * f(2^k)`.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1_H1_R1

/-- Eventual dyadic parent-argument lower bound `97 * 2^k ≤ 100 * (a + b)` at `n = 2^k`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      97 * 2 ^ k ≤ 100 * ((a : ℕ) + (b : ℕ))

/-- Eventual dyadic affine residual lower bound `100 * (a + b) + 47 * 2^k ≤ 300 * (f a + f b)`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      100 * ((a : ℕ) + (b : ℕ)) + 47 * 2 ^ k ≤ 300 * ((f a : ℕ) + (f b : ℕ))

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ f hf
  obtain ⟨A, hA⟩ := h₁ f hf
  obtain ⟨B, hB⟩ := h₂ f hf
  refine ⟨max 2 (max A B), ?_⟩
  intro k hk
  let n : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
  have hn : 2 < n := by
    change 2 < 2 ^ k
    exact lt_of_le_of_lt ((le_max_left 2 (max A B)).trans hk) Nat.lt_two_pow_self
  have h := (le_max_right 2 (max A B)).trans hk
  have hs := hA k ((le_max_left A B).trans h)
  have ht := hB k ((le_max_right A B).trans h)
  rw [(hf.2.2 n hn).2.2, PNat.add_coe]
  dsimp only [n] at hs ht ⊢
  omega

end OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1_H1_R1
