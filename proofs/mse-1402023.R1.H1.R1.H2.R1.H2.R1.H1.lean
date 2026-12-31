import OMAReductions.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://math.stackexchange.com/questions/1402023
namespace OMA.DivisorPower
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def number (n : ℕ) := ∏ p ∈ n.primeFactors, (n.primeFactorsList.count p + 1)

-- Only the small base needs to be factored. Scaling the multiplicities
-- then gives the local sums even when n ^ d is very large.
def total (n d : ℕ) := ∏ p ∈ n.primeFactors,
  ∑ i ∈ Finset.range (d * n.primeFactorsList.count p + 1), p ^ i

theorem number_eq {n : ℕ} (hn : n ≠ 0) : number n = σ 0 n := by
  rw [sigma_zero_apply, Nat.card_divisors hn]
  simp only [number, Nat.primeFactorsList_count_eq]

theorem total_eq {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) : total n d = σ 1 (n ^ d) := by
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero d hn), Nat.primeFactors_pow n hd]
  simp only [total, Nat.primeFactorsList_count_eq, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

def test (n : ℕ) : Bool :=
  let d := number n
  decide (total (total n 1) d ≠ (2 ^ (d + 1) - 1) * total n d)

theorem sound {n : ℕ} (hn : n ≠ 0) (h : test n = true) :
    σ 1 ((σ 1 n) ^ σ 0 n) ≠ (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) := by
  have hd := (sigma_pos 0 n hn).ne'
  have hs := (sigma_pos 1 n hn).ne'
  unfold test at h
  dsimp only at h
  have hx := of_decide_eq_true h
  rwa [number_eq hn, total_eq hn one_ne_zero, pow_one, total_eq hs hd, total_eq hn hd] at hx

set_option maxHeartbeats 4000000 in
theorem impossible (n : ℕ) (lo : 0 < n) (hi : n ≤ 1024) :
    σ 1 ((σ 1 n) ^ σ 0 n) ≠ (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) := by
  have cert : (List.range 1024).all (fun i => test (i + 1)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp cert (n - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact sound lo.ne' h

end OMA.DivisorPower

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n p _ hi lo _ _ _ h
  exact (OMA.DivisorPower.impossible n lo (by omega) h).elim
