import OMAReductions.R_oeis_a308617_R1_H1_R2_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a308617_R1_H1_R2_H2_R1_H1_R1

open Nat Finset OMA.S_oeis_a308617

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ y ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ z ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    x ≠ y → x ≠ z → y ≠ z → ¬ (max x (max y z) < 2 * min x (min y z))

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ y ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ z ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    x ≠ y → x ≠ z → y ≠ z → ¬ (max x (max y z) < 2 * min x (min y z))

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a308617_R1_H1_R2_H2_R1_H1_R1
