import OMAReductions.R_mo_476702_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @retiredrats
-- Source: https://mathoverflow.net/questions/476702

-- Uses Wilson and an exact congruence over the second block of factorials.
namespace FactorialBand

open Finset

def A (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, k.factorial

lemma A_zero : A 0 = 0 := by simp [A]

lemma A_succ (n : ℕ) : A (n+1) = A n + (n+1).factorial := by
  have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  unfold A
  rw [hi,sum_insert (by simp),Nat.add_comm]

/-- A whole second block of factorials reduces with no binomial denominators. -/
theorem shifted {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (p+i).factorial ≡ p.factorial * i.factorial [MOD p^2] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have fp : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    have hz : p * (p.factorial * i.factorial) ≡ 0 [MOD p^2] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      rw [pow_two]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left fp _)
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    refine (ih.mul_left (p+i+1)).trans ?_
    rw [Nat.add_assoc p, Nat.add_mul, Nat.mul_left_comm p.factorial (i+1)]
    simpa only [Nat.zero_add] using hz.add_right ((i+1)*(p.factorial*i.factorial))

theorem sum_shift {p : ℕ} (hp : p.Prime) (i : ℕ) :
    A (p+i) ≡ A (p-1) + p.factorial * (1 + A i) [MOD p^2] := by
  induction i with
  | zero =>
    have he := A_succ (p-1)
    rw [Nat.sub_add_cancel hp.pos] at he
    rw [Nat.add_zero,A_zero,Nat.add_zero,Nat.mul_one,he]
  | succ i ih =>
    rw [← Nat.add_assoc,A_succ, A_succ i]
    refine (ih.add (shifted hp (i+1))).trans ?_
    rw [← Nat.add_assoc 1, Nat.mul_add p.factorial (1 + A i), Nat.add_assoc]

theorem residue (p : ℕ) (hp : p.Prime) (hd : p ∣ A (p-1)) :
    A (2*p-1) + p ≡ A (p-1) [MOD p^2] := by
  have hw : p ∣ (p-1).factorial+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
        (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp, neg_add_cancel]
  have hw' : p^2 ∣ p.factorial+p := by
    have eq : p.factorial = p*(p-1).factorial := by
      have h := Nat.factorial_succ (p-1)
      rwa [Nat.sub_add_cancel hp.pos] at h
    rw [eq,pow_two]
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_dvd_mul_left p hw
  have hm : p^2 ∣ p.factorial*A (p-1) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial hp.pos le_rfl) hd
  have h := (sum_shift hp (p-1)).add_right p
  rw [show p+(p-1)=2*p-1 by have := hp.pos; omega] at h
  apply h.trans
  rw [Nat.mul_add,Nat.mul_one, Nat.add_assoc, Nat.add_right_comm p.factorial]
  simpa only [Nat.add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_add hw' hm)).add_left (A (p-1))

lemma truncate (k n r : ℕ) (hkn : k ≤ n)
    (h : ∀ j : ℕ, k < j → r ∣ j.factorial) :
    A n ≡ A k [MOD r] := by
  induction n, hkn using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ n hn ih =>
    rw [A_succ]
    have hz := Nat.modEq_zero_iff_dvd.mpr (h (n+1) (by omega))
    exact (ih.add hz).trans (by rw [Nat.add_zero])

/-- No largest-prime condition is needed. One residue of the first p-1 terms
    decides square divisibility for the entire tail. -/
theorem criterion (p n : ℕ) (hp : p.Prime) (hn : 2*p ≤ n) :
    p^2 ∣ A n ↔ A (p-1) ≡ p [MOD p^2] := by
  have cut := truncate (2*p-1) n (p^2) (by omega) (by
    intro j hj
    have ht : p.factorial * (j-p).factorial ∣ j.factorial :=
      Nat.factorial_mul_factorial_dvd_factorial (by omega)
    rw [pow_two]
    exact (Nat.mul_dvd_mul (Nat.dvd_factorial hp.pos (le_refl p))
      (Nat.dvd_factorial hp.pos (show p ≤ j-p by omega))).trans ht)
  have dv : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right _ _
  constructor
  · intro h
    have short := truncate (p-1) n p (by omega) (by
      intro j hj
      exact Nat.dvd_factorial hp.pos (by omega))
    have e : p ∣ A (p-1) :=
      Nat.modEq_zero_iff_dvd.mp (short.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dv.trans h)))
    have zero := cut.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
    have result := (residue p hp e).symm.trans (zero.add_right p)
    rwa [Nat.zero_add] at result
  · intro h
    have e : p ∣ A (p-1) :=
      Nat.modEq_zero_iff_dvd.mp ((h.of_dvd dv).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have z : A (2*p-1)+p ≡ 0+p [MOD p^2] := by
      rw [Nat.zero_add]
      exact (residue p hp e).trans h
    exact Nat.modEq_zero_iff_dvd.mp (cut.trans (Nat.ModEq.add_right_cancel' p z))

end FactorialBand

theorem OMA.solution : OMA.R_mo_476702_R1_H2_R1_H2_R2.H2 := by
  exact FactorialBand.criterion
