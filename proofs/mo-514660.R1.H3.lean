import OMAReductions.R_mo_514660_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_514660_R1_H3

theorem kron_even_zero (c : ℤ) (d : ℕ) (hd0 : d ≠ 0) (h2 : 2 ∣ d) :
    OMA.S_mo_514660.kronecker (4 * c) d = 0 := by
  unfold OMA.S_mo_514660.kronecker OMA.S_mo_514660.kroneckerTwo
  have hc : (4 * c) % 2 = 0 := by omega
  have hf : d.factorization 2 ≠ 0 :=
    (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hd0 h2).ne'
  rw [if_pos hc, zero_pow hf, zero_mul]

theorem sign_abs (k : ℕ) (c : ℤ) (hpos : 0 < (-1 : ℤ) ^ k * (4 * c)) :
    (-1 : ℤ) ^ k * |c| = c := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h] at hpos ⊢
    have : 0 < c := by omega
    rw [abs_of_pos this]; ring
  · rw [h] at hpos ⊢
    have : c < 0 := by omega
    rw [abs_of_neg this]; ring

end OMA.P_mo_514660_R1_H3

theorem OMA.solution : OMA.R_mo_514660_R1.H3 := by
  intro k M χ a ha D hD4 hm hpos b n
  simp only [b]
  obtain ⟨c, rfl⟩ := hD4
  have h4c : 4 * c / 4 = c := by omega
  simp only [h4c] at hm ⊢
  have hsign := OMA.P_mo_514660_R1_H3.sign_abs k c hpos
  constructor
  · apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨j, hj⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      omega
    have hjd : (2 * n + 1) / d = j := by
      rw [hj]; exact Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hd0)
    rcases Nat.even_or_odd' j with ⟨t, ht | ht⟩
    · exfalso
      have h2 : 2 ∣ d * j := by
        rw [ht]; exact Dvd.dvd.mul_left (dvd_mul_right 2 t) d
      rw [← hj] at h2
      omega
    · have hcond : ((-1 : ℤ) ^ k * ((c.natAbs * ((2 * n + 1) / d) ^ 2 : ℕ) : ℤ)) % 4 = 2 ∨
          ((-1 : ℤ) ^ k * ((c.natAbs * ((2 * n + 1) / d) ^ 2 : ℕ) : ℤ)) % 4 = 3 := by
        rw [hjd, ht]
        push_cast
        try simp only [Int.natCast_natAbs]
        rw [← mul_assoc, hsign]
        have e : c * (2 * (t : ℤ) + 1) ^ 2 = c + 4 * (c * ((t : ℤ) ^ 2 + t)) := by ring
        rw [e]
        generalize c * ((t : ℤ) ^ 2 + t) = X
        omega
      rw [ha _ hcond, mul_zero]
  · unfold OMA.S_mo_514660.liftCoeff
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsub : n.divisors ⊆ (2 * n).divisors :=
        Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left n 2)
      refine (Finset.sum_subset hsub ?_).symm.trans (Finset.sum_congr rfl ?_)
      · intro d hd2 hdn
        have hd2n := Nat.dvd_of_mem_divisors hd2
        have hd0 : d ≠ 0 := by
          rintro rfl
          rw [zero_dvd_iff] at hd2n
          omega
        have h2 : 2 ∣ d := by
          by_contra h
          have cop : Nat.Coprime d 2 :=
            Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h)
          have : d ∣ n := cop.dvd_of_dvd_mul_left hd2n
          exact hdn (Nat.mem_divisors.mpr ⟨this, by omega⟩)
        rw [OMA.P_mo_514660_R1_H3.kron_even_zero c d hd0 h2]
        simp
      · intro d hd
        have hdn := Nat.dvd_of_mem_divisors hd
        rw [Nat.mul_div_assoc 2 hdn]
        have e : (4 * c).natAbs = 4 * c.natAbs := by
          rw [Int.natAbs_mul]; rfl
        rw [e]
        ring_nf
