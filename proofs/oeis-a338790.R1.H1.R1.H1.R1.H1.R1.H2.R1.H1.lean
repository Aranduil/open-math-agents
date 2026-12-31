import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For 300 < n ≤ 600 with n % 4 = 2, no divisor d of n has d² = σ(n). Since rad n
divides n, the hypothesis rad n ^ 2 = σ₁ n never holds. The divisors and σ are
computed as plain lists, so the kernel check is a fast Bool evaluation.
-/

namespace OMA.A338790BandA

/-- The divisors of `n` as a plain list. -/
def dl (n : ℕ) : List ℕ := (List.range (n + 1)).filter (fun e => decide (e ∣ n))

/-- No listed divisor squares to the divisor sum. -/
def chk (L : List ℕ) : Bool := L.all (fun d => d ^ 2 != L.sum)

theorem sig {n : ℕ} (h : n ≠ 0) : ∑ e ∈ n.divisors, e = (dl n).sum := by
  rw [← Nat.filter_dvd_eq_divisors h]
  simp only [Finset.sum, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.map_coe, Multiset.sum_coe, List.map_id', dl, Nat.succ_eq_add_one]

theorem rad_mem {n : ℕ} (h : n ≠ 0) : OMA.S_oeis_a338790.rad n ∈ dl n := by
  have hd : OMA.S_oeis_a338790.rad n ∣ n := Nat.prod_primeFactors_dvd n
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
  simp only [dl, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hd⟩

theorem key {n : ℕ} (h : n ≠ 0) (hc : chk (dl n) = true) :
    OMA.S_oeis_a338790.rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, sig h]
  have := List.all_eq_true.mp hc _ (rad_mem h)
  simpa using this

end OMA.A338790BandA

open OMA.A338790BandA in
theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 h4 _ hr
  exfalso
  have tab : (List.range 300).all (fun i => (301 + i) % 4 != 2 || chk (dl (301 + i))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp tab (n - 301) (List.mem_range.mpr (by omega))
  rw [show 301 + (n - 301) = n by omega] at h
  have h4' : (n % 4 != 2) = false := by simp [h4]
  rw [h4', Bool.false_or] at h
  exact key (by omega) h hr
