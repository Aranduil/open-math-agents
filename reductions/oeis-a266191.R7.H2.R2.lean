import OMAReductions.R_oeis_a266191_R7

/-!
# A266191. Factoring R7.H2's joint 2-bit `11`-collision bound into two strictly 1-bit bounds (`5/11 × 11/20`)

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R7.H2` (merged PR #404027).
License: Apache 2.0.

`OMA.R_oeis_a266191_R7.H2` bounds the joint 2-bit forbidden-`11` collision event
`testBit (r - 1) = true ∧ testBit r = true` (`≤ 2/5` at `r = 3`, `≤ 1/4` for `r ≥ 4`).

This two-hypothesis reduction eliminates the joint 2-bit event completely, factoring `R7.H2`
into two strictly single-bit hypotheses using `(8/11) * (11/20) = 2/5` at `r = 3` and
`(5/11) * (11/20) = 1/4` for `r ≥ 4`:
- `H1`: single-bit `testBit (r - 1) = true` frequency among `r`-bit fibbinary survivors
  (`≤ 8/11 ≈ 72.7%` at `r = 3`, `≤ 5/11 ≈ 45.5%` for `r ≥ 4`, strictly above uniform
  `50%` and `38.2%..40.0%`).
- `H2`: single-bit conditional `testBit r = true` frequency given `testBit (r - 1) = true`
  (`≤ 11/20 = 55%`, five full percentage points above uniform `50%`).

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R7_H2_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R7
open Classical

/-- Single-bit `testBit (r - 1) = true` upper bound among `r`-bit fibbinary survivors:
at most `8/11` at `r = 3` and at most `5/11` for `r ≥ 4`, up to `C * 9^(d - (r - 2) / 8)`. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let T1 := T.filter (fun i => (u * P i).testBit (r - 1) = true)
    if r = 3 then 11 * T1.card ≤ 8 * T.card + C * 9 ^ d
    else 11 * T1.card ≤ 5 * T.card + C * 9 ^ (d - (r - 2) / 8)

/-- Single-bit conditional `testBit r = true` upper bound (`≤ 11/20 = 55%`) given
`IsFibbinary (u * P i % 2 ^ r)` and `testBit (r - 1) = true`. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
    let T1 := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)
    let B := T1.filter (fun i => (u * P i).testBit r = true)
    20 * B.card ≤ 11 * T1.card + C * 9 ^ (d - (r - 2) / 8)

/-- `H1` and `H2` directly imply `OMA.R_oeis_a266191_R7.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R7.H2 := by
  intro h₁ h₂
  dsimp only [OMA.R_oeis_a266191_R7.H2]
  intro u hu
  obtain ⟨C₁, hC₁⟩ := h₁ u hu
  obtain ⟨C₂, hC₂⟩ := h₂ u hu
  refine ⟨C₁ + C₂, fun d r hrlo hrhi => ?_⟩
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
  let T1 := T.filter (fun i => (u * P i).testBit (r - 1) = true)
  let T1' := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)
  have hT1_eq : T1 = T1' := by
    ext i; simp only [T1, T1', T, Finset.mem_filter, and_assoc]
  have hB_eq :
      T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true) =
      T1'.filter (fun i => (u * P i).testBit r = true) := by
    ext i; simp only [T1', T, Finset.mem_filter, and_assoc]
  have h1 := hC₁ d r hrlo hrhi
  have h2 := hC₂ d r hrlo hrhi
  change (if r = 3 then 11 * T1.card ≤ 8 * T.card + C₁ * 9 ^ d
    else 11 * T1.card ≤ 5 * T.card + C₁ * 9 ^ (d - (r - 2) / 8)) at h1
  change 20 * (T1'.filter (fun i => (u * P i).testBit r = true)).card ≤
    11 * T1'.card + C₂ * 9 ^ (d - (r - 2) / 8) at h2
  rw [hT1_eq] at h1
  change if r = 3 then
      5 * (T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card ≤
        2 * T.card + (C₁ + C₂) * 9 ^ d
    else
      4 * (T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card ≤
        T.card + (C₁ + C₂) * 9 ^ (d - (r - 2) / 8)
  rw [hB_eq]
  by_cases hr3 : r = 3
  · rw [if_pos hr3] at h1 ⊢
    have hdiv0 : (r - 2) / 8 = 0 := by omega
    rw [hdiv0, Nat.sub_zero] at h2
    have hCeq : (C₁ + C₂) * 9 ^ d = C₁ * 9 ^ d + C₂ * 9 ^ d := Nat.add_mul C₁ C₂ (9 ^ d)
    omega
  · rw [if_neg hr3] at h1 ⊢
    have hCeq : (C₁ + C₂) * 9 ^ (d - (r - 2) / 8) =
        C₁ * 9 ^ (d - (r - 2) / 8) + C₂ * 9 ^ (d - (r - 2) / 8) :=
      Nat.add_mul C₁ C₂ (9 ^ (d - (r - 2) / 8))
    omega

end OMA.R_oeis_a266191_R7_H2_R2
