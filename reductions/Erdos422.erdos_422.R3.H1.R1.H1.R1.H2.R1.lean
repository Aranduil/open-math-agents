import OMAReductions.R_Erdos422_erdos_422_R3_H1_R1_H1_R1

-- Reduction Erdos422.erdos_422.R3.H1.R1.H1.R1.H2.R1
-- of step Erdos422.erdos_422.R3.H1.R1.H1.R1.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1.R1.H1.R1.H2 (eventual 5% upper corridor
`20 * f n ≤ 11 * n`) via one-step recurrence expansion and the empirically optimal
`w = 1/5` affine decomposition (fully constructive: `[propext, Quot.sound]`).

For `n > 2`, let `a = n - f(n - 1)`, `b = n - f(n - 2)`, `S = a + b`, `F = f a + f b = f n`.
- H1 (Argument-sum upper bound): `20 * S ≤ 21 * n` (`S/n ≤ 1.05`). Exhaustive scan
  through `2^28 = 268,435,456`: last violation at `n = 7,960,503`; max on `[2^27, 2^28]`
  is `1.040017`.
- H2 (Affine residual upper bound): `50 * F ≤ 10 * S + 17 * n` (`y - x/5 ≤ 0.04`).
  Exhaustive scan through `2^28`: last violation at `n = 30,610,621`; max on `[2^27, 2^28]`
  is `0.035393`.

Combining H1 and H2 yields `100 * F ≤ 55 * n`, i.e., `20 * f n ≤ 11 * n`.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1_H2_R1

/-- Eventual parent-argument upper bound `20 * (a + b) ≤ 21 * n` for all large `n`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      20 * ((a : ℕ) + (b : ℕ)) ≤ 21 * (n : ℕ)

/-- Eventual affine residual upper bound `50 * (f a + f b) ≤ 10 * (a + b) + 17 * n`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
      let a := n - f (n - 1)
      let b := n - f (n - 2)
      50 * ((f a : ℕ) + (f b : ℕ)) ≤ 10 * ((a : ℕ) + (b : ℕ)) + 17 * (n : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1.H2 := by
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

end OMA.R_Erdos422_erdos_422_R3_H1_R1_H1_R1_H2_R1
