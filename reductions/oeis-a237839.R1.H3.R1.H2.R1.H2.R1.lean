import OMAReductions.R_oeis_a237839_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1616.
-/

namespace OMA.R_oeis_a237839_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a237839

def H1 : Prop :=
  ∀ n : ℕ, 808 < n → n ≤ 1616 → ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card ≤
      (4 * n) * ((Finset.Icc n (n ^ 2)).filter
        (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card

def H2 : Prop :=
  ∀ n : ℕ, 1616 < n → ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card ≤
      (4 * n) * ((Finset.Icc n (n ^ 2)).filter
        (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card

theorem main : H1 → H2 → OMA.R_oeis_a237839_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1616
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237839_R1_H3_R1_H2_R1_H2_R1
