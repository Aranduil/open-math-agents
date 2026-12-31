import OMAReductions.R_mse_3779447_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3779447_R1_H1

open ArithmeticFunction

private lemma odd_sum_range_two_mul_add_one {p : ℕ} (hp : Odd p) (k : ℕ) :
    Odd (∑ i ∈ Finset.range (2 * k + 1), p ^ i) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have h2 : Odd (p ^ (2 * k + 1)) := hp.pow
    have h3 : Odd (p ^ ((2 * k + 1) + 1)) := hp.pow
    rcases ih with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    rcases h3 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by rw [ha, hb, hc]; ring⟩

private lemma odd_finset_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ s, Odd (f a)) : Odd (∏ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end OMA.P_mse_3779447_R1_H1

theorem OMA.solution : OMA.R_mse_3779447_R1.H1 := by
  intro x hx
  have hx2_odd : Odd (x ^ 2) := hx.pow
  have hx2_ne : x ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hx2_odd
    exact Nat.not_odd_zero hx2_odd
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hx2_ne]
  apply OMA.P_mse_3779447_R1_H1.odd_finset_prod
  intro p hp
  have hdvd : p ∣ x ^ 2 := Nat.dvd_of_mem_primeFactors hp
  have hp_odd : Odd p := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq] at hx2_odd
    exact (Nat.odd_mul.mp hx2_odd).1
  simp only [mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact OMA.P_mse_3779447_R1_H1.odd_sum_range_two_mul_add_one hp_odd (x.factorization p)
