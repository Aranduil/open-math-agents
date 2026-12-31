import OMAReductions.R_Erdos422_erdos_422_R3_H1_R1_H2_R1

-- Reduction Erdos422.erdos_422.R3.H1.R1.H2.R1.H2.R1
-- of step Erdos422.erdos_422.R3.H1.R1.H2.R1.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1.R1.H2.R1.H2 (dyadic upper anchor
`25 * f(2^k) ≤ 13 * 2^k`) via one-step recurrence expansion and the empirically
optimal `w = 1/3` affine decomposition (fully constructive: `[propext, Quot.sound]`).

For `n = 2^k` (`k ≥ 2`), let `a = n - f(n - 1)`, `b = n - f(n - 2)`, `S = a + b`,
`F = f a + f b = f n`.
- H1 (Argument-sum upper bound): `100 * S ≤ 103 * 2^k` (`S/n ≤ 1.03`; observed over
  all `k = 17..28` through `2^28 = 268,435,456`: `max S/n = 1.024460`).
- H2 (Affine residual upper bound): `300 * F ≤ 100 * S + 53 * 2^k` (`y - x/3 ≤ 0.01`;
  observed over `k = 17..28`: `max = 0.008670`).

Combining H1 and H2 yields `300 * F ≤ 156 * 2^k`, i.e., `25 * f(2^k) ≤ 13 * 2^k`.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1_H2_R1

/-- Eventual dyadic parent-argument upper bound `100 * (a + b) ≤ 103 * 2^k` at `n = 2^k`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      100 * ((a : ℕ) + (b : ℕ)) ≤ 103 * 2 ^ k

/-- Eventual dyadic affine residual upper bound `300 * (f a + f b) ≤ 100 * (a + b) + 53 * 2^k`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      300 * ((f a : ℕ) + (f b : ℕ)) ≤ 100 * ((a : ℕ) + (b : ℕ)) + 53 * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1.H2 := by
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

end OMA.R_Erdos422_erdos_422_R3_H1_R1_H2_R1_H2_R1
