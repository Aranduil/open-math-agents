import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H1_R1_H2_R1

-- Step OeisA135508.conjecture.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA135508.conjecture.R1.H2.R2.H1.R1.H2.R1
-- Credit: @huurou

open OeisA135508 (x)
open OMA.R_OeisA135508_conjecture_R1 (prime_mod_three_two x_dvd_succ)
open OMA.R_OeisA135508_conjecture_R1_H2_R2 (dvd_x_of_value)

private theorem persists {d m n : ℕ} (hm : 1 ≤ m) (later : m ≤ n) (hd : d ∣ x m) :
    d ∣ x n := by
  induction n, later using Nat.le_induction with
  | base => exact hd
  | succ n _ ih => exact ih.trans (x_dvd_succ n (by omega))

private theorem prime_witness {r q : ℕ} (hr : r.Prime) (hr5 : 5 < r)
    (residue : r % 3 = 2) (factor : q ∣ r + 2) : q ∣ x r := by
  have three : OMA.R_OeisA135508_conjecture_R1.H1 :=
    fun n hn => persists (m := 4) (by decide) hn (by decide)
  exact dvd_x_of_value (by omega) (le_refl r)
    (prime_mod_three_two three hr residue (by omega)) factor

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro p hp300 hp hp5 hmod hcomp _ _ _
  have hq_prime : (p - 2).minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : (p - 2).minFac ∣ p - 2 := Nat.minFac_dvd (p - 2)
  have hq_sq : (p - 2).minFac * (p - 2).minFac ≤ p - 2 := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  generalize (p - 2).minFac = q at hq_prime hq_dvd hq_sq
  have hp2 : p - 2 ≤ 298 := by omega
  have hq_le : q ≤ 17 := by nlinarith
  have hq_ne_two : q ≠ 2 := by
    rintro rfl
    have h2p : 2 ∣ p := by
      have : p = (p - 2) + 2 := by omega
      rw [this]
      exact dvd_add hq_dvd (dvd_refl 2)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h2p
    omega
  have hq_ne_three : q ≠ 3 := by
    rintro rfl
    have h3m : (p - 2) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_dvd
    omega
  have hq_ne_four : q ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hq_prime
  have hq_ge : 5 ≤ q := by
    have := hq_prime.two_le
    omega
  have hq_cases : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    interval_cases q <;> first | (simp; done) | exact absurd hq_prime (by decide)
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide)
      (persists (m := 4) (by decide) (by omega) (by decide)) hq_dvd
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide)
      (persists (m := 47) (by decide) (by omega)
        (prime_witness (r := 47) (by decide) (by decide) (by decide) (by decide))) hq_dvd
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide)
      (persists (m := 53) (by decide) (by omega)
        (prime_witness (r := 53) (by decide) (by decide) (by decide) (by decide))) hq_dvd
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide)
      (persists (m := 11) (by decide) (by omega)
        (prime_witness (r := 11) (by decide) (by decide) (by decide) (by decide))) hq_dvd
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide)
      (persists (m := 83) (by decide) (by omega)
        (prime_witness (r := 83) (by decide) (by decide) (by decide) (by decide))) hq_dvd
