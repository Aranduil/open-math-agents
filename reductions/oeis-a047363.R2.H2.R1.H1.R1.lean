import OMAReductions.R_oeis_a047363_R2_H2_R1

/-!
Refine H1 at c = 10.
-/

namespace OMA.R_oeis_a047363_R2_H2_R1_H1_R1

open Finset Filter Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 10 → ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∀ᶠ Y : ℕ in atTop,
    let D := (Finset.Ioc w Y).filter Nat.Prime
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let N := Y + 1
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    (G - 1/3) * J.card ≤ ∑ r ∈ J, pair (B r) (C r)

def H2 : Prop :=
  ∀ c : ℕ, 10 < c → ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∀ᶠ Y : ℕ in atTop,
    let D := (Finset.Ioc w Y).filter Nat.Prime
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let N := Y + 1
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    (G - 1/3) * J.card ≤ ∑ r ∈ J, pair (B r) (C r)

theorem main : H1 → H2 → OMA.R_oeis_a047363_R2_H2_R1.H1 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 10
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047363_R2_H2_R1_H1_R1
