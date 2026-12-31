import OMAStatements.S_oeis_a060693
import Mathlib

open OMA.S_oeis_a060693 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a060693.main := fun n => by
  have tm : ∀ k ≤ n, (-1 : ℤ) ^ k * ((n.choose k * (2 * n - k).choose n / (n + 1 - k) : ℕ) : ℤ) *
      ((n + 1 - k : ℕ) : ℤ) ^ 2 =
      (-1 : ℤ) ^ k * ((n.choose k * (2 * n - k).choose n : ℕ) : ℤ) * ((n + 1 - k : ℕ) : ℤ) := fun k hk => by
    have hd : (n + 1 - k) ∣ n.choose k * (2 * n - k).choose n := by
      let j := n - k
      have h1 : (n + j).choose (2 * j) * (2 * j).choose j = (n + j).choose j * n.choose j := by
        simpa [show n + j - j = n by omega, show 2 * j - j = j by omega] using
          @Nat.choose_mul (n + j) (2 * j) j (by omega)
      have h2 : (n + j).choose j = (n + j).choose n := Nat.choose_symm_of_eq_add (by ring)
      have h3 : (j + 1) ∣ n.choose j * (n + j).choose n := by
        rw [mul_comm, ← h2, ← h1, ← Nat.centralBinom_eq_two_mul_choose]
        exact Dvd.dvd.mul_left (Nat.succ_dvd_centralBinom j) _
      rwa [show j + 1 = n + 1 - k by omega, Nat.choose_symm hk, show n + j = 2 * n - k by omega] at h3
    rw [sq, ← mul_assoc, mul_assoc ((-1 : ℤ) ^ k), ← Nat.cast_mul, Nat.div_mul_cancel hd]
  have req : ∀ j, (((n + j).choose n : ℕ) : ℤ) * ((j : ℤ) + 1) =
      ((n : ℤ) + 1) * (((j + (n + 1)).choose (n + 1) : ℕ) : ℤ) - (n : ℤ) * (((j + n).choose n : ℕ) : ℤ) := fun j => by
    have h := Nat.add_one_mul_choose_eq (j + n) n
    rw [show j + n + 1 = j + (n + 1) by ring] at h
    have h' : ((j + n + 1 : ℕ) : ℤ) * ((j + n).choose n : ℤ) =
        ((j + (n + 1)).choose (n + 1) : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h
    rw [show n + j = j + n by ring]; push_cast at h' ⊢; linear_combination h'
  have sf : ∀ f : ℕ → ℤ, ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f k =
      (fwdDiff 1)^[n] f 0 := fun f => by
    rw [fwdDiff_iter_eq_sum_shift]; exact sum_congr rfl fun _ _ => by simp [smul_eq_mul]
  have key : ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
      ((((n + j).choose n : ℕ) : ℤ) * ((j : ℤ) + 1)) = 1 + n + n ^ 2 := by
    simp only [req, mul_sub]; rw [sum_sub_distrib]
    rw [show ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
          (((n : ℤ) + 1) * ((j + (n + 1)).choose (n + 1) : ℤ)) =
        ((n : ℤ) + 1) * ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
          (fun r => ((r + (n + 1)).choose (n + 1) : ℤ)) j by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
      show ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * ((n : ℤ) * ((j + n).choose n : ℤ)) =
        (n : ℤ) * ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
          (fun r => ((r + n).choose n : ℤ)) j by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
      sf, sf, fwdDiff_iter_comp_add 1 (fun x => (x.choose (n + 1) : ℤ)) (n + 1) n 0,
      fwdDiff_iter_comp_add 1 (fun x => (x.choose n : ℤ)) n n 0,
      fwdDiff_iter_choose 1 n, (by simpa using fwdDiff_iter_choose 0 n : (fwdDiff 1)^[n] (fun x => (x.choose n : ℤ)) = fun _ => 1)]
    simp; ring
  rw [sum_congr rfl fun k hk => tm k (by simp at hk; omega), ← sum_range_reflect, ← key]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by omega, show 2 * n - (n - j) = n + j by omega,
    show n + 1 - (n - j) = j + 1 by omega, Nat.choose_symm (by omega : j ≤ n)]
  push_cast; ring
