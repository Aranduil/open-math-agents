import OMAReductions.R_oeis_a266191_R3_H2_R1

/-!
# A266191. Relaxing upper-carry zero-bias R3.H2.R1.H2 to per-bit 90% 11-collisions

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R3_H2_R1.H2` (merged PR #403428).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R3 (#400585).
License: Apache 2.0.

`R3.H2.R1.H2` asks, for every odd `u` and `R`, for `r ≥ R` and a single uniform multiplicative
constant `C` across all `1 ≤ k < r + 3` such that `T.card ≤ C * (Z.card + 1)`.

We weaken and decouple `R3.H2.R1.H2` in three orthogonal ways:
1. Replace the uniform multiplicative constant `C` outside `∀ k` with an individual per-bit
   additive error `∃ A` INSIDE `∀ k < r + 3` (taking `Amax = (Finset.range (r + 3)).sup A_fn`
   recovers a uniform constant `C = 10 + Amax`).
2. Replace `T.card ≤ C * (Z.card + 1)` with the `≤ 90%` forbidden-`11` collision bound
   `10 * B.card ≤ 9 * T.card + A`, where `T ⊆ Z ∪ B` holds even under existential `∃ m < N`.
3. Decouple into residue classes `u % 4 = 1` (`H1`) and `u % 4 = 3` (`H2`).

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R3_H2_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R3_H2_R1
open Classical

/-- In residue class `u % 4 = 1`, for every `R` some `r ≥ R` admits a per-bit `≤ 90%`
`11`-collision bound across `1 ≤ k < r + 3`. -/
def H1 : Prop :=
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  ∀ u : ℕ, u % 4 = 1 → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ ∀ k : ℕ, 1 ≤ k → k < r + 3 →
    ∃ A : ℕ, ∀ N : ℕ,
      let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
        z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
      let T := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true)
      let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true ∧
        (z u m / 2 ^ n).testBit (k + 1) = true)
      10 * B.card ≤ 9 * T.card + A

/-- In residue class `u % 4 = 3`, for every `R` some `r ≥ R` admits a per-bit `≤ 90%`
`11`-collision bound across `1 ≤ k < r + 3`. -/
def H2 : Prop :=
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  ∀ u : ℕ, u % 4 = 3 → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ ∀ k : ℕ, 1 ≤ k → k < r + 3 →
    ∃ A : ℕ, ∀ N : ℕ,
      let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
        z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
      let T := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true)
      let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true ∧
        (z u m / 2 ^ n).testBit (k + 1) = true)
      10 * B.card ≤ 9 * T.card + A

section Helpers

private lemma zero_bias_of_per_bit {u R : ℕ}
    (hper :
      let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
      ∃ r : ℕ, R ≤ r ∧ ∀ k : ℕ, 1 ≤ k → k < r + 3 →
        ∃ A : ℕ, ∀ N : ℕ,
          let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
            z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
          let T := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
            IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true)
          let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
            IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true ∧
            (z u m / 2 ^ n).testBit (k + 1) = true)
          10 * B.card ≤ 9 * T.card + A) :
    let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
    ∃ r C : ℕ, R ≤ r ∧ ∀ k : ℕ, 1 ≤ k → k < r + 3 → ∀ N : ℕ,
      let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
        z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
      let T := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true)
      let Z := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
        IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true ∧
        (z u m / 2 ^ n).testBit (k + 1) = false)
      T.card ≤ C * (Z.card + 1) := by
  dsimp only at hper ⊢
  obtain ⟨r, hrR, hk_all⟩ := hper
  let A_fn : ℕ → ℕ := fun k =>
    if h : 1 ≤ k ∧ k < r + 3 then Classical.choose (hk_all k h.1 h.2) else 0
  let Amax := (Finset.range (r + 3)).sup A_fn
  refine ⟨r, 10 + Amax, hrR, fun k hk1 hkr N => ?_⟩
  have hA_spec := Classical.choose_spec (hk_all k hk1 hkr) N
  have hA_le : Classical.choose (hk_all k hk1 hkr) ≤ Amax := by
    have hmem : k ∈ Finset.range (r + 3) := Finset.mem_range.mpr hkr
    have hle : A_fn k ≤ Amax := Finset.le_sup (f := A_fn) hmem
    dsimp only [A_fn] at hle
    rwa [dif_pos ⟨hk1, hkr⟩] at hle
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
    z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
  let T := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true)
  let Z := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true ∧
    (z u m / 2 ^ n).testBit (k + 1) = false)
  let B := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    IsFibbinary ((z u m / 2 ^ n) % 2 ^ (k + 1)) ∧ (z u m / 2 ^ n).testBit k = true ∧
    (z u m / 2 ^ n).testBit (k + 1) = true)
  change 10 * B.card ≤ 9 * T.card + Classical.choose (hk_all k hk1 hkr) at hA_spec
  change T.card ≤ (10 + Amax) * (Z.card + 1)
  have hT_sub : T ⊆ Z ∪ B := by
    intro n hn
    obtain ⟨hnR, hu_n, m, hmN, hhit, hfib, hbk⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_union]
    cases hb1 : (z u m / 2 ^ n).testBit (k + 1)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hnR, hu_n, m, hmN, hhit, hfib, hbk, hb1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnR, hu_n, m, hmN, hhit, hfib, hbk, hb1⟩)
  have hT_card : T.card ≤ Z.card + B.card :=
    (Finset.card_le_card hT_sub).trans (Finset.card_union_le Z B)
  have hT_bound : T.card ≤ 10 * Z.card + Amax := by omega
  calc T.card ≤ 10 * Z.card + Amax := hT_bound
    _ ≤ (10 + Amax) * (Z.card + 1) := by nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R3_H2_R1.H2 := by
  intro h₁ h₂ u hu R
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  rcases hmod with h1 | h3
  · exact zero_bias_of_per_bit (h₁ u h1 R)
  · exact zero_bias_of_per_bit (h₂ u h3 R)

end OMA.R_oeis_a266191_R3_H2_R1_H2_R1
