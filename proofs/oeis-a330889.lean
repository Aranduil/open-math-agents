import OMAStatements.S_oeis_a330889
import Mathlib

open OMA.S_oeis_a330889 Finset PowerSeries

private lemma two_e (k : ℕ) : 2 * (k * (3 * k - 1) / 2) + k = 3 * k * k := by
  have hd : 2 ∣ k * (3 * k - 1) := by
    rcases Nat.even_or_odd k with h | ⟨j, rfl⟩
    · exact h.two_dvd.mul_right _
    · exact Dvd.dvd.mul_left ⟨3 * j + 1, by omega⟩ _
  rw [Nat.mul_div_cancel' hd]
  cases k with | zero => simp | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring

private lemma parts_sum (m k : ℕ) : 2 * (parts m k).sum + 3 * k = 2 * k * m + 3 * k * k := by
  induction k with
  | zero => simp [parts]
  | succ k ih =>
    have h : (parts m (k + 1)).sum = (parts m k).sum + (m + 3 * k) := by simp [parts, List.range_succ]
    rw [h]; nlinarith [ih]

private lemma inner (n k : ℕ) (hk : 1 ≤ k) :
    (∑ m ∈ Icc 1 n, if (parts m k).sum = n then k else 0) =
      if k * (3 * k - 1) / 2 ≤ n ∧ k ∣ n - k * (3 * k - 1) / 2 then k else 0 := by
  have he := two_e k; generalize k * (3 * k - 1) / 2 = e at he
  have hkk : k ≤ k * k := Nat.le_mul_self k
  have key : ∀ m, (parts m k).sum = n ↔ k * m + e = n + k := fun m => by
    have := parts_sum m k; constructor <;> intro h <;> nlinarith
  simp only [key]
  split_ifs with hc
  · obtain ⟨he', j, hj⟩ := hc
    have hn : n = e + k * j := by omega
    rw [sum_eq_single (j + 1)]
    · rw [if_pos (by rw [hn]; ring)]
    · intro m _ hm; rw [if_neg]; intro h; apply hm
      exact Nat.eq_of_mul_eq_mul_left hk (by rw [hn] at h; linarith)
    · exact fun h => absurd (mem_Icc.mpr ⟨by omega, by nlinarith⟩) h
  · refine sum_eq_zero fun m hm => if_neg fun h => hc ?_
    have hm1 := (mem_Icc.mp hm).1
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have h2 : k * i + e = n := by linarith
    exact ⟨by omega, ⟨i, by omega⟩⟩

private lemma inv_eq (k : ℕ) (hk : 1 ≤ k) :
    (1 - X ^ k : ℚ⟦X⟧)⁻¹ = mk (fun j => if k ∣ j then (1 : ℚ) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · ext n
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
    by_cases hkn : k ≤ n
    · have h1 : k ∣ n - k ↔ k ∣ n :=
        ⟨fun ⟨c, hc⟩ => ⟨c + 1, by rw [Nat.mul_succ]; omega⟩, fun h => Nat.dvd_sub h dvd_rfl⟩
      have h0 : n ≠ 0 := by omega
      rw [if_pos hkn, coeff_mk, if_neg h0]
      by_cases hd : k ∣ n <;> simp [hd, h1]
    · rw [if_neg hkn]; rcases eq_or_ne n 0 with rfl | h0
      · simp
      · rw [if_neg h0, if_neg (fun hd => hkn (Nat.le_of_dvd (by omega) hd)), sub_zero]
  · simp [show k ≠ 0 by omega]

private lemma term (n k : ℕ) (hk : 1 ≤ k) :
    coeff n ((k : ℚ⟦X⟧) * X ^ (k * (3 * k - 1) / 2) * (1 - X ^ k)⁻¹) =
      ((if k * (3 * k - 1) / 2 ≤ n ∧ k ∣ n - k * (3 * k - 1) / 2 then k else 0 : ℕ) : ℚ) := by
  rw [inv_eq k hk, ← map_natCast (C (R := ℚ)) k, mul_assoc, coeff_C_mul, mul_comm (X ^ _), coeff_mul_X_pow']
  split_ifs <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a330889.main := by
  intro n N hnN
  rw [map_sum, sum_congr rfl (fun k hk => term n k (mem_Icc.mp hk).1), ← Nat.cast_sum]
  congr 1; unfold a
  rw [sum_congr rfl (fun k hk => inner n k (mem_Icc.mp hk).1)]
  refine sum_subset (fun k hk => mem_Icc.mpr (by rw [mem_Icc] at hk; omega)) fun k hk hkn => ?_
  rw [mem_Icc] at hk hkn; rw [if_neg]; rintro ⟨h, -⟩
  have := two_e k; have := Nat.le_mul_self k; have : k ≤ k * (3 * k - 1) / 2 := by nlinarith
  omega
