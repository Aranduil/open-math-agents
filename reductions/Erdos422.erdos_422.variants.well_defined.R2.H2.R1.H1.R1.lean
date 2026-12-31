import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1

-- Reduction Erdos422.erdos_422.variants.well_defined.R2.H2.R1.H1.R1
-- of step Erdos422.erdos_422.variants.well_defined.R2.H2.R1.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.variants.well_defined.R2.H2.R1.H1
(pair-sum floor `4 * n ≤ 5 * (q (n - 1) + q (n - 2))` for `n > 1024`) via
one-step four-parent recurrence expansion and an affine lower bound
(fully constructive: axioms `[propext, Quot.sound]`).

Expanding the recurrence at `n - 1` and `n - 2` introduces the four parent indices
  `a = n - 1 - q (n - 2)`, `b = n - 1 - q (n - 3)`,
  `c = n - 2 - q (n - 3)`, `d = n - 2 - q (n - 4)`,
with sum `W = a + b + c + d` and outputs `Y = q a + q b + q c + q d = q (n - 1) + q (n - 2)`.

- H1 (Parent-index mass floor): `5 * n ≤ 3 * W` (`W / n ≥ 1.666667`; empirical min
  through `10^7` is `1.823643` at `n = 1548`).
- H2 (Affine four-parent output lower bound): `3 * W + 7 * n ≤ 15 * Y`
  (`(15 * Y - 3 * W) / n ≥ 7.000000`; empirical min through `10^7` is `7.542155`
  at `n = 6227`).

Adding H1 and H2 cancels `3 * W` directly to yield `12 * n ≤ 15 * Y`, i.e.,
`4 * n ≤ 5 * (q (n - 1) + q (n - 2))`.
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1_H1_R1

/-- Parent-index mass floor: for `n > 1024` preceded by strict legality on `[3, n)`,
the four recurrence parent indices of `q (n - 1)` and `q (n - 2)` sum to at least
`5 * n / 3`. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ i : ℕ, 2 < i → q i =
      if 0 < q (i - 1) ∧ q (i - 1) < i ∧ 0 < q (i - 2) ∧ q (i - 2) < i then
        q (i - q (i - 1)) + q (i - q (i - 2)) else 0) →
    ∀ n : ℕ, 1024 < n →
      (∀ j : ℕ, 3 ≤ j → j < n → 0 < q j ∧ q j < j) →
      let a := n - 1 - q (n - 2)
      let b := n - 1 - q (n - 3)
      let c := n - 2 - q (n - 3)
      let d := n - 2 - q (n - 4)
      5 * n ≤ 3 * (a + b + c + d)

/-- Affine four-parent output lower bound: `3 * (a + b + c + d) + 7 * n ≤ 15 * (q a + q b + q c + q d)`
for the four recurrence parent indices of `q (n - 1)` and `q (n - 2)` at `n > 1024`. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ i : ℕ, 2 < i → q i =
      if 0 < q (i - 1) ∧ q (i - 1) < i ∧ 0 < q (i - 2) ∧ q (i - 2) < i then
        q (i - q (i - 1)) + q (i - q (i - 2)) else 0) →
    ∀ n : ℕ, 1024 < n →
      (∀ j : ℕ, 3 ≤ j → j < n → 0 < q j ∧ q j < j) →
      let a := n - 1 - q (n - 2)
      let b := n - 1 - q (n - 3)
      let c := n - 2 - q (n - 3)
      let d := n - 2 - q (n - 4)
      3 * (a + b + c + d) + 7 * n ≤ 15 * (q a + q b + q c + q d)

theorem main :
    H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1.H1 := by
  intro h₁ h₂ q h1 h2 recq n hn ok
  have u := h₁ q h1 h2 recq n hn ok
  have v := h₂ q h1 h2 recq n hn ok
  dsimp only at u v
  have p := ok (n - 2) (by omega) (by omega)
  have r := ok (n - 3) (by omega) (by omega)
  have z := ok (n - 4) (by omega) (by omega)
  have e := recq (n - 1) (by omega)
  have g := recq (n - 2) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    if_pos ⟨by omega, by omega, by omega, by omega⟩] at e
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
    if_pos ⟨by omega, by omega, by omega, by omega⟩] at g
  omega

end OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1_H1_R1
