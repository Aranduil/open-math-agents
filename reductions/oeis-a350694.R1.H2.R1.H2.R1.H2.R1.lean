import OMAReductions.R_oeis_a350694_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 20600.
-/

namespace OMA.R_oeis_a350694_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, 10300 < n → n ≤ 20600 → Even n → p.Prime → ¬p ∣ n → 3 ≤ p →
    (∀ d : ℕ, d.Prime → d < p → d ∣ n) → p^2 < n → Nat.Coprime (p-1) (n+1) →
    let z := Nat.nthRoot 11 (n^5)
    let I := Finset.Icc (z+1) ((n-z-1)/p)
    let good := fun d q : ℕ => d.Prime →
      (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
    let a := fun d : ℕ => if d.Prime then
      (((Finset.range d).filter (good d)).card : ℚ) / d else 1
    let D := fun t : ℕ => ∏ d ∈ Finset.range t, a d
    let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
    let hit := fun d q : ℕ =>
      let r := n-p*q
      (d^2 ≤ q ∧ d ∣ q) ∨ (d^2 ≤ r ∧ d ∣ r) ∨ (d^2 ≤ r+p+q ∧ d ∣ r+p+q)
    2 * (↑(∑ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
      ((S (z+1)).filter (hit d)).card) : ℚ) ≤ (I.card : ℚ) * D (z+1)

def H2 : Prop :=
  ∀ n p : ℕ, 20600 < n → Even n → p.Prime → ¬p ∣ n → 3 ≤ p →
    (∀ d : ℕ, d.Prime → d < p → d ∣ n) → p^2 < n → Nat.Coprime (p-1) (n+1) →
    let z := Nat.nthRoot 11 (n^5)
    let I := Finset.Icc (z+1) ((n-z-1)/p)
    let good := fun d q : ℕ => d.Prime →
      (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
    let a := fun d : ℕ => if d.Prime then
      (((Finset.range d).filter (good d)).card : ℚ) / d else 1
    let D := fun t : ℕ => ∏ d ∈ Finset.range t, a d
    let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
    let hit := fun d q : ℕ =>
      let r := n-p*q
      (d^2 ≤ q ∧ d ∣ q) ∨ (d^2 ≤ r ∧ d ∣ r) ∨ (d^2 ≤ r+p+q ∧ d ∣ r+p+q)
    2 * (↑(∑ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
      ((S (z+1)).filter (hit d)).card) : ℚ) ≤ (I.card : ℚ) * D (z+1)

theorem main : H1 → H2 → OMA.R_oeis_a350694_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 20600
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350694_R1_H2_R1_H2_R1_H2_R1
