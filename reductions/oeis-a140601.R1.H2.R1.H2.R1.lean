import OMAReductions.R_oeis_a140601_R1_H2_R1

/-!
Split H2 at K = 300.
-/

namespace OMA.R_oeis_a140601_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ a b y : ℕ, K < a ∧ a < b ∧ b < 4 * a ∧ 2 * b < y ∧
    (b.choose (b - a) + y.choose (b - a)) /
      Nat.gcd (b.choose (b - a) + y.choose (b - a)) (b.choose (b - a)) ∣
      (Finset.Icc 1 (b - a)).lcm id *
        (Finset.range b).lcm (fun i => b.choose (b - a) + i.choose (b - a)) ∧
    ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) /
      Nat.gcd ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) (b.choose (b - a)) ∣
      (Finset.range b).lcm (fun i =>
        Nat.gcd ((y - i) / Nat.gcd (y - i) (b * (b - 1).choose i))
          (((Finset.Icc 1 (b - a)).lcm id * (a + b).choose a) *
            (b.choose (b - a) + i.choose (b - a))))

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ a b y : ℕ, K < a ∧ a < b ∧ b < 4 * a ∧ 2 * b < y ∧
    (b.choose (b - a) + y.choose (b - a)) /
      Nat.gcd (b.choose (b - a) + y.choose (b - a)) (b.choose (b - a)) ∣
      (Finset.Icc 1 (b - a)).lcm id *
        (Finset.range b).lcm (fun i => b.choose (b - a) + i.choose (b - a)) ∧
    ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) /
      Nat.gcd ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) (b.choose (b - a)) ∣
      (Finset.range b).lcm (fun i =>
        Nat.gcd ((y - i) / Nat.gcd (y - i) (b * (b - 1).choose i))
          (((Finset.Icc 1 (b - a)).lcm id * (a + b).choose a) *
            (b.choose (b - a) + i.choose (b - a))))

theorem main : H1 → H2 → OMA.R_oeis_a140601_R1_H2_R1.H2 := by
  intro h1 h2 K
  by_cases h : K ≤ 300
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a140601_R1_H2_R1_H2_R1
