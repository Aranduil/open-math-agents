import OMAReductions.R_Erdos422_erdos_422_R3_H1_R1_H1_R1

-- Reduction Erdos422.erdos_422.R3.H1.R1.H1.R1.H1.R1
-- of step Erdos422.erdos_422.R3.H1.R1.H1.R1.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1.R1.H1.R1.H1 (eventual 5% lower corridor
`9 * n ≤ 20 * f n`) via one-step recurrence expansion and the empirically optimal
`w = 1/5` affine decomposition (fully constructive: `[propext, Quot.sound]`).

For `n > 2`, let `a = n - f(n - 1)`, `b = n - f(n - 2)`, `S = a + b`, `F = f a + f b = f n`.
- H1 (Argument-sum lower bound): `19 * n ≤ 20 * S` (`S/n ≥ 0.95`). Exhaustive scan
  through `2^28 = 268,435,456`: last violation at `n = 8,624,779`; min on `[2^27, 2^28]`
  is `0.959445`.
- H2 (Affine residual lower bound): `10 * S + 13 * n ≤ 50 * F` (`y - x/5 ≥ -0.04`).
  Exhaustive scan through `2^28`: last violation at `n = 7,650,513`; min on `[2^27, 2^28]`
  is `-0.032448`.

Combining H1 and H2 yields `45 * n ≤ 100 * F`, i.e., `9 * n ≤ 20 * f n`.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1_H1_R1

/-- Eventual parent-argument lower bound `19 * n ≤ 20 * (a + b)` for all large `n`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      19 * (n : ℕ) ≤ 20 * ((a : ℕ) + (b : ℕ))

/-- Eventual affine residual lower bound `10 * (a + b) + 13 * n ≤ 50 * (f a + f b)`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      10 * ((a : ℕ) + (b : ℕ)) + 13 * (n : ℕ) ≤ 50 * ((f a : ℕ) + (f b : ℕ))

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ f hf
  obtain ⟨A, hA⟩ := h₁ f hf
  obtain ⟨B, hB⟩ := h₂ f hf
  refine ⟨max 3 (max A B), ?_⟩
  intro n hn
  have h := (le_max_right 3 (max A B)).trans hn
  have hs := hA n ((le_max_left A B).trans h)
  have ht := hB n ((le_max_right A B).trans h)
  have hn' : 2 < n :=
    lt_of_lt_of_le (by decide : (2 : ℕ+) < 3) ((le_max_left 3 (max A B)).trans hn)
  rw [(hf.2.2 n hn').2.2, PNat.add_coe]
  dsimp only at hs ht
  omega

end OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1_H1_R1
