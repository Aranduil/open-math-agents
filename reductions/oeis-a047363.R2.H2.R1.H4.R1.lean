import OMAReductions.R_oeis_a047363_R2_H2_R1

/-!
Refine H4 at c = 10.
-/

namespace OMA.R_oeis_a047363_R2_H2_R1_H4_R1

open Finset Filter Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 10 → (∀ t : ℕ, t^3 ≠ c) →
    ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ r ∈ J,
    let ℓ := Nat.log 2 (r+W*X)
    ∀ j : ℕ, 2*j ≤ ℓ →
    let N := X * (3*(c+W)^2 + W*X*(3*(c+W) + W*X)) + 1
    let P := (Finset.Ioc 0 X).filter (fun i => Nat.Prime (r + W*i))
    let B := Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let D := ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      2^j*d ≤ e ∧ e < 2^(j+1)*d ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)
    ℓ * N^2 * D.card ≤ K * (P.card * B.card * C.card)

def H2 : Prop :=
  ∀ c : ℕ, 10 < c → (∀ t : ℕ, t^3 ≠ c) →
    ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ r ∈ J,
    let ℓ := Nat.log 2 (r+W*X)
    ∀ j : ℕ, 2*j ≤ ℓ →
    let N := X * (3*(c+W)^2 + W*X*(3*(c+W) + W*X)) + 1
    let P := (Finset.Ioc 0 X).filter (fun i => Nat.Prime (r + W*i))
    let B := Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let D := ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      2^j*d ≤ e ∧ e < 2^(j+1)*d ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)
    ℓ * N^2 * D.card ≤ K * (P.card * B.card * C.card)

theorem main : H1 → H2 → OMA.R_oeis_a047363_R2_H2_R1.H4 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 10
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047363_R2_H2_R1_H4_R1
