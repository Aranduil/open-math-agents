import OMAReductions.R_oeis_a282570_R1_H2_R1

/-!
Refine H1 at n = 2000000.
-/

namespace OMA.R_oeis_a282570_R1_H2_R1_H1_R1

open OMA.S_oeis_a282570
open Finset

def H1 : Prop :=
  ∀ n t z : ℕ, 1000000 < n → n ≤ 2000000 → t^168 ≤ n → n < (t+1)^168 → z^3 ≤ n → n < (z+1)^3 →
    let I := range (n+1)
    let L := (I ×ˢ I ×ˢ I ×ˢ I).filter fun l =>
      let a := l.1
      let b := l.2.1
      let u := l.2.2.1
      let v := l.2.2.2
      a.Prime ∧ b.Prime ∧ a < b ∧ ¬a ∣ n ∧ ¬b ∣ n ∧ b^4 < n ∧
      b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n
    let N := fun l : (ℕ × ℕ × ℕ × ℕ) => (l.2.2.2-l.2.1-1)/(2*l.1)+1
    let A := fun (l : (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) =>
      ((range q).filter fun i => q ∣ l.2.2.1+2*l.2.1*i) ∪
      ((range q).filter fun i => l.2.2.2 ≡ 2*l.1*i [MOD q])
    let P := fun r : ℕ => (Icc 3 r).filter Nat.Prime
    let S := fun r l => (range (N l)).filter fun i => ∀ q ∈ P r, i%q ∉ A l q
    let D := fun r => ∑ l ∈ L, (N l:ℝ) * ∏ q ∈ P r, (1-((A l q).card:ℝ)/q)
    let R := fun r => (∑ l ∈ L, ((S r l).card:ℝ)) / D r
    (∑ r ∈ Ico t z, max (R r - R (r+1)) 0) ≤ 1/8

def H2 : Prop :=
  ∀ n t z : ℕ, 2000000 < n → t^168 ≤ n → n < (t+1)^168 → z^3 ≤ n → n < (z+1)^3 →
    let I := range (n+1)
    let L := (I ×ˢ I ×ˢ I ×ˢ I).filter fun l =>
      let a := l.1
      let b := l.2.1
      let u := l.2.2.1
      let v := l.2.2.2
      a.Prime ∧ b.Prime ∧ a < b ∧ ¬a ∣ n ∧ ¬b ∣ n ∧ b^4 < n ∧
      b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n
    let N := fun l : (ℕ × ℕ × ℕ × ℕ) => (l.2.2.2-l.2.1-1)/(2*l.1)+1
    let A := fun (l : (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) =>
      ((range q).filter fun i => q ∣ l.2.2.1+2*l.2.1*i) ∪
      ((range q).filter fun i => l.2.2.2 ≡ 2*l.1*i [MOD q])
    let P := fun r : ℕ => (Icc 3 r).filter Nat.Prime
    let S := fun r l => (range (N l)).filter fun i => ∀ q ∈ P r, i%q ∉ A l q
    let D := fun r => ∑ l ∈ L, (N l:ℝ) * ∏ q ∈ P r, (1-((A l q).card:ℝ)/q)
    let R := fun r => (∑ l ∈ L, ((S r l).card:ℝ)) / D r
    (∑ r ∈ Ico t z, max (R r - R (r+1)) 0) ≤ 1/8

theorem main : H1 → H2 → OMA.R_oeis_a282570_R1_H2_R1.H1 := by
  intro h1 h2 n t z hlo
  by_cases h : n ≤ 2000000
  · exact h1 n t z hlo h
  · exact h2 n t z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a282570_R1_H2_R1_H1_R1
