import OMAReductions.R_oeis_a266191_R3_H2_R1

/-!
# A266191. Collapsing 2-bit seam survival R3.H2.R1.H1 to decoupled 90% 1-bit collisions

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R3_H2_R1.H1` (merged PR #403428).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R3 (#400585).
License: Apache 2.0.

`R3.H2.R1.H1` requires 2-bit seam survival `(z u m / 2^n) % 4 ≠ 3` on a positive fraction
of shifts `n ∈ S`. Observing that `(x / 2^n) % 4 ≠ 3 ↔ x.testBit n = false ∨ x.testBit (n+1) = false`,
every shift with bit `n` equal to `0` already survives automatically (`S ⊆ M ∪ S1`), and
among shifts `S1` with bit `n` equal to `1`, every shift whose bit `n + 1` is `0` also
survives (`S1 ⊆ M ∪ B`).

Thus ANY strict `< 100%` upper bound (here `≤ 90%`, `10 * B.card ≤ 9 * S1.card + A`) on
adjacent `11`-collisions at seam bits `(n, n + 1)` eliminates the multiplicative constant `C`
and collapses `R3.H2.R1.H1` to two decoupled residue-class hypotheses (`u % 4 = 1` and
`u % 4 = 3`) matching the `k = 0` boundary of `R3.H2.R1.H2`. Pure `ℕ` arithmetic (zero `ℝ`,
zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R3_H2_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R3_H2_R1
open Classical

/-- In residue class `u % 4 = 1`, at most 90% of shifts with seam bit `n` equal to `1`
have a `11`-collision at bits `(n, n + 1)` (up to an additive constant `A`). -/
def H1 : Prop :=
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  ∀ u : ℕ, u % 4 = 1 → ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r → ∃ A : ℕ, ∀ N : ℕ,
    let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
      z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
    let S1 := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      (z u m).testBit n = true)
    let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      (z u m).testBit n = true ∧ (z u m).testBit (n + 1) = true)
    10 * B.card ≤ 9 * S1.card + A

/-- In residue class `u % 4 = 3`, at most 90% of shifts with seam bit `n` equal to `1`
have a `11`-collision at bits `(n, n + 1)` (up to an additive constant `A`). -/
def H2 : Prop :=
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  ∀ u : ℕ, u % 4 = 3 → ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r → ∃ A : ℕ, ∀ N : ℕ,
    let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
      z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
    let S1 := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      (z u m).testBit n = true)
    let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      (z u m).testBit n = true ∧ (z u m).testBit (n + 1) = true)
    10 * B.card ≤ 9 * S1.card + A

section Helpers

private lemma mod4_ne_three_of_bit0_false {x n : ℕ} (hb : x.testBit n = false) :
    (x / 2 ^ n) % 4 ≠ 3 := by
  have hbit : (x / 2 ^ n) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hb
    have hlt : (x / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show (x / 2 ^ n) % 2 = 0 ∨ (x / 2 ^ n) % 2 = 1 by omega) with h0 | h1
    · exact h0
    · simp [h1] at hb
  omega

private lemma mod4_ne_three_of_bit1_false {x n : ℕ} (hb : x.testBit (n + 1) = false) :
    (x / 2 ^ n) % 4 ≠ 3 := by
  have hdiv : x / 2 ^ (n + 1) = (x / 2 ^ n) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hbit : ((x / 2 ^ n) / 2) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hb
    have hlt : ((x / 2 ^ n) / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show ((x / 2 ^ n) / 2) % 2 = 0 ∨ ((x / 2 ^ n) / 2) % 2 = 1 by omega) with h0 | h1
    · exact h0
    · simp [h1] at hb
  omega

private lemma seam_from_collision {u r A N : ℕ}
    (hcoll :
      let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
      let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
        z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
      let S1 := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        (z u m).testBit n = true)
      let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        (z u m).testBit n = true ∧ (z u m).testBit (n + 1) = true)
      10 * B.card ≤ 9 * S1.card + A) :
    let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
    let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
      z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
    let S := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m)
    let M := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      (z u m / 2 ^ n) % 4 ≠ 3)
    S.card ≤ (11 + A) * (M.card + 1) := by
  dsimp only at hcoll ⊢
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
    z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
  let S := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m)
  let M := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    (z u m / 2 ^ n) % 4 ≠ 3)
  let S1 := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    (z u m).testBit n = true)
  let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    (z u m).testBit n = true ∧ (z u m).testBit (n + 1) = true)
  change 10 * B.card ≤ 9 * S1.card + A at hcoll
  change S.card ≤ (11 + A) * (M.card + 1)
  have hS_sub : S ⊆ M ∪ S1 := by
    intro n hn
    obtain ⟨hnR, hu_n, m, hmN, hhit⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_union]
    cases hb : (z u m).testBit n
    · exact Or.inl (Finset.mem_filter.mpr ⟨hnR, hu_n, m, hmN, hhit,
        mod4_ne_three_of_bit0_false hb⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnR, hu_n, m, hmN, hhit, hb⟩)
  have hS1_sub : S1 ⊆ M ∪ B := by
    intro n hn
    obtain ⟨hnR, hu_n, m, hmN, hhit, hb0⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_union]
    cases hb1 : (z u m).testBit (n + 1)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hnR, hu_n, m, hmN, hhit,
        mod4_ne_three_of_bit1_false hb1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnR, hu_n, m, hmN, hhit, hb0, hb1⟩)
  have hS_card : S.card ≤ M.card + S1.card :=
    (Finset.card_le_card hS_sub).trans (Finset.card_union_le M S1)
  have hS1_card : S1.card ≤ M.card + B.card :=
    (Finset.card_le_card hS1_sub).trans (Finset.card_union_le M B)
  have hS1_bound : S1.card ≤ 10 * M.card + A := by omega
  have hS_bound : S.card ≤ 11 * M.card + A := by omega
  calc S.card ≤ 11 * M.card + A := hS_bound
    _ ≤ (11 + A) * (M.card + 1) := by nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R3_H2_R1.H1 := by
  intro h₁ h₂ u hu
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  rcases hmod with h1 | h3
  · obtain ⟨R₀, hR₀⟩ := h₁ u h1
    refine ⟨R₀, fun r hr => ?_⟩
    obtain ⟨A, hA⟩ := hR₀ r hr
    exact ⟨11 + A, fun N => seam_from_collision (hA N)⟩
  · obtain ⟨R₀, hR₀⟩ := h₂ u h3
    refine ⟨R₀, fun r hr => ?_⟩
    obtain ⟨A, hA⟩ := hR₀ r hr
    exact ⟨11 + A, fun N => seam_from_collision (hA N)⟩

end OMA.R_oeis_a266191_R3_H2_R1_H1_R1
