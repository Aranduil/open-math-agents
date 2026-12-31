import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! gcd(k, product) divides the product of the gcds. A common divisor of m + 1 + i and 2 (m + j) + 1
divides the distance between 2 (m + 1 + i) and 2 (m + j) + 1, which is |2 (i + 1) - (2 j + 1)|. -/

theorem gcd_prod_dvd_aux {ι : Type} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    Nat.gcd k (∏ i ∈ s, f i) ∣ ∏ i ∈ s, Nat.gcd k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (mul_dvd_mul (dvd_refl _) ih)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro m L _ _ _
  refine dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (mul_dvd_mul (Nat.gcd_dvd_right _ _) ?_)
  refine dvd_trans (gcd_prod_dvd_aux _ _ _) (Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => ?_))
  have h1 : Nat.gcd (2 * (m + j) + 1) ((m + L).descFactorial L) ∣
      ∏ i ∈ Finset.range L, Nat.dist (2 * (i + 1)) (2 * j + 1) := by
    rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range]
    refine dvd_trans (gcd_prod_dvd_aux _ _ _) (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_))
    have h1 := Nat.gcd_dvd_left (2 * (m + j) + 1) (m + 1 + i)
    have h2 := (Nat.gcd_dvd_right (2 * (m + j) + 1) (m + 1 + i)).mul_left 2
    rw [show Nat.dist (2 * (i + 1)) (2 * j + 1) = 2 * (m + 1 + i) - (2 * (m + j) + 1) +
      (2 * (m + j) + 1 - 2 * (m + 1 + i)) by unfold Nat.dist; omega]
    exact dvd_add (Nat.dvd_sub h2 h1) (Nat.dvd_sub h1 h2)
  rw [Nat.gcd_comm, sq, sq]
  exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (mul_dvd_mul h1 h1)
