import OMAReductions.R_oeis_a047363_R2_H2_R1

/-!
Refine H2 at c = 10.
-/

namespace OMA.R_oeis_a047363_R2_H2_R1_H2_R1

open Finset Filter Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 10 → (∀ t : ℕ, t^3 ≠ c) →
    ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∀ᶠ k : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
    let N := Q (c+W) X + 1
    let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q r i : ZMod N))
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    (5/3 : ℝ) * J.card ≤ ∑ r ∈ J, (pair (A r) (B r) + pair (A r) (C r))

def H2 : Prop :=
  ∀ c : ℕ, 10 < c → (∀ t : ℕ, t^3 ≠ c) →
    ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∀ᶠ k : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
    let N := Q (c+W) X + 1
    let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q r i : ZMod N))
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    (5/3 : ℝ) * J.card ≤ ∑ r ∈ J, (pair (A r) (B r) + pair (A r) (C r))

theorem main : H1 → H2 → OMA.R_oeis_a047363_R2_H2_R1.H2 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 10
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047363_R2_H2_R1_H2_R1
