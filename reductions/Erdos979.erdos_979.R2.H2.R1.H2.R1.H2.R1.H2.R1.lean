import OMAReductions.R_Erdos979_erdos_979_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos979.erdos_979.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos979.erdos_979.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos979_erdos_979_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical
open OMA.R_Erdos979_erdos_979_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k M : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 302 < k → 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let q := k * (2 ^ (M+1) * X) ^ k + 1
    let P (i : Fin M) (j : Fin k) :=
      let d := if j.val = 0 then i.val else M
      (Ioc (2 ^ d * X) (2 ^ (d+1) * X)).filter Nat.Prime
    let major := univ.filter fun r : ZMod q =>
      ∃ b ∈ Icc 1 X, (r * b).val ≤ X ∨ (-(r * b)).val ≤ X
    let W (i : Fin M) (n r : ZMod q) := ZMod.stdAddChar (r * (-n)) *
      ∏ j, ∑ p ∈ P i j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))
    let A (i : Fin M) (n : ZMod q) := ∑ r ∈ major, W i n r
    let B (i : Fin M) (n : ZMod q) := ∑ r ∈ univ \ major, W i n r
    let s := (q : ℝ) ^ M * (X : ℝ) ^ k / (Real.log X) ^ (k*M)
    ∀ I : Finset (Fin M), I ≠ ∅ →
      -(ε * s) ≤ (∑ n, (∏ i ∈ I, B i n) * ∏ i ∈ univ \ I, A i n).re

/-- Second half. -/
def H2 : Prop :=
  ∀ (k M : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 302 < k → 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let q := k * (2 ^ (M+1) * X) ^ k + 1
    let P (i : Fin M) (j : Fin k) :=
      let d := if j.val = 0 then i.val else M
      (Ioc (2 ^ d * X) (2 ^ (d+1) * X)).filter Nat.Prime
    let major := univ.filter fun r : ZMod q =>
      ∃ b ∈ Icc 1 X, (r * b).val ≤ X ∨ (-(r * b)).val ≤ X
    let W (i : Fin M) (n r : ZMod q) := ZMod.stdAddChar (r * (-n)) *
      ∏ j, ∑ p ∈ P i j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))
    let A (i : Fin M) (n : ZMod q) := ∑ r ∈ major, W i n r
    let B (i : Fin M) (n : ZMod q) := ∑ r ∈ univ \ major, W i n r
    let s := (q : ℝ) ^ M * (X : ℝ) ^ k / (Real.log X) ^ (k*M)
    ∀ I : Finset (Fin M), I ≠ ∅ →
      -(ε * s) ≤ (∑ n, (∏ i ∈ I, B i n) * ∏ i ∈ univ \ I, A i n).re

theorem main : H1 → H2 →
    OMA.R_Erdos979_erdos_979_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k M
  by_cases hc : k % 2 = 0
  · exact @h1 k M hc
  · exact @h2 k M hc

end OMA.R_Erdos979_erdos_979_R2_H2_R1_H2_R1_H2_R1_H2_R1
