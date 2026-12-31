import OMAReductions.R_oeis_a282570_R1_H2_R1

/-!
Refine H2 at n = 2000000.
-/

namespace OMA.R_oeis_a282570_R1_H2_R1_H2_R1

open OMA.S_oeis_a282570
open Finset

def H1 : Prop :=
  ∀ n z : ℕ, 1000000 < n → n ≤ 2000000 → z^3 ≤ n → n < (z+1)^3 →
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
    let X := fun (s : Bool) (l : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) =>
      if s then l.2.2.1+2*l.2.1*i else l.2.2.2-2*l.1*i
    ∀ s : Bool, (∑ l ∈ L, ∑ p ∈ (Ioc z n.sqrt).filter Nat.Prime,
      (((S z l).filter fun i => p^2 ≤ X s l i ∧ p ∣ X s l i).card:ℝ)) ≤ 17/40 * D z



/- Bonferroni weights on one square-root interval. The nonnegative error
polynomial controls the entire first omitted layer pointwise. Its expected
value is small compared to the upper weight. Both have bounded cost
when each additional divisibility condition incurs a factor of two. -/
set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ n z : ℕ, 2000000 < n → z^3 ≤ n → n < (z+1)^3 →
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
    let X := fun (s : Bool) (l : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) =>
      if s then l.2.2.1+2*l.2.1*i else l.2.2.2-2*l.1*i
    ∀ s : Bool, (∑ l ∈ L, ∑ p ∈ (Ioc z n.sqrt).filter Nat.Prime,
      (((S z l).filter fun i => p^2 ≤ X s l i ∧ p ∣ X s l i).card:ℝ)) ≤ 17/40 * D z



/- Bonferroni weights on one square-root interval. The nonnegative error
polynomial controls the entire first omitted layer pointwise. Its expected
value is small compared to the upper weight. Both have bounded cost
when each additional divisibility condition incurs a factor of two. -/
set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_oeis_a282570_R1_H2_R1.H2 := by
  intro h1 h2 n z hlo
  by_cases h : n ≤ 2000000
  · exact h1 n z hlo h
  · exact h2 n z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a282570_R1_H2_R1_H2_R1
