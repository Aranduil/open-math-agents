import OMAReductions.R_oeis_a047363_R2_H2_R1

/-!
Refine H3 at c = 10.
-/

namespace OMA.R_oeis_a047363_R2_H2_R1_H3_R1

open Finset Filter Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 10 → (∀ t : ℕ, t^3 ≠ c) →
    ∃ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∃ᶠ k : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
    let D := (Finset.Ioc w X).filter Nat.Prime
    let M := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let S := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q))).card / V^2
    let U := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^2
    let T := (M : ℝ)^2 * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q) ∧
      (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^3
    let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
    let N := Q (c+W) X + 1
    let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q r i : ZMod N))
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let bias := fun A B C : Finset (ZMod N) =>
      let f := fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0
      let g := fun x : ZMod N => if x ∈ B then (1 : ℂ) else 0
      let h := fun x : ZMod N => if x ∈ C then (1 : ℂ) else 0
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0).re /
        ((A.card : ℝ) * B.card * C.card)
    (T - S - U - G + 2 - 1/3 + 1/Real.sqrt w) * J.card ≤ ∑ r ∈ J, bias (A r) (B r) (C r)

def H2 : Prop :=
  ∀ c : ℕ, 10 < c → (∀ t : ℕ, t^3 ≠ c) →
    ∃ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∃ᶠ k : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
    let D := (Finset.Ioc w X).filter Nat.Prime
    let M := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let S := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q))).card / V^2
    let U := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^2
    let T := (M : ℝ)^2 * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q) ∧
      (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^3
    let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
    let N := Q (c+W) X + 1
    let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q r i : ZMod N))
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let bias := fun A B C : Finset (ZMod N) =>
      let f := fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0
      let g := fun x : ZMod N => if x ∈ B then (1 : ℂ) else 0
      let h := fun x : ZMod N => if x ∈ C then (1 : ℂ) else 0
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0).re /
        ((A.card : ℝ) * B.card * C.card)
    (T - S - U - G + 2 - 1/3 + 1/Real.sqrt w) * J.card ≤ ∑ r ∈ J, bias (A r) (B r) (C r)

theorem main : H1 → H2 → OMA.R_oeis_a047363_R2_H2_R1.H3 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 10
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047363_R2_H2_R1_H3_R1
