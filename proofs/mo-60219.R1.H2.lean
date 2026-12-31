import OMAReductions.R_mo_60219_R1
import Mathlib

-- Credit: @benfavre

namespace OMAProof60219

open OMA.S_mo_60219
theorem den_eq_one (x : ℚ) (hv : ∀ p : ℕ, p.Prime → padicValRat p x = 0) : x.den = 1 := by
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have := Fact.mk hp
  have hcop : ¬ (p ∣ x.num.natAbs) := by
    intro hcon
    have : p = 1 := Nat.eq_one_of_dvd_coprimes x.reduced hcon hpd
    exact hp.one_lt.ne' this
  have h1 : padicValInt p x.num = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro hcon
    exact hcop (Int.natAbs_dvd_natAbs.mpr (by exact_mod_cast hcon))
  have h2 : 1 ≤ padicValNat p x.den := one_le_padicValNat_of_dvd x.den_nz hpd
  have := hv p hp
  rw [padicValRat_def, h1] at this
  omega

theorem sunit_empty (x : ℚ) (h : IsSUnit ∅ x) : x = 1 ∨ x = -1 := by
  obtain ⟨hx0, hv⟩ := h
  have hv' : ∀ p : ℕ, p.Prime → padicValRat p x = 0 := fun p hp => hv p hp (Finset.notMem_empty p)
  have hd : x.den = 1 := den_eq_one x hv'
  have hnum : x.num.natAbs = 1 := by
    by_contra hc
    have hne0 : x.num.natAbs ≠ 0 := by
      simpa [Int.natAbs_eq_zero, Rat.num_eq_zero] using hx0
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
    have := Fact.mk hp
    have h1 : 1 ≤ padicValNat p x.num.natAbs := one_le_padicValNat_of_dvd hne0 hpd
    have h0 := hv' p hp
    rw [padicValRat_def, hd, padicValInt] at h0
    have hone : padicValNat p 1 = 0 := by simp
    rw [hone] at h0
    omega
  rcases Int.natAbs_eq_iff.mp hnum with h | h
  · left; rw [← Rat.num_div_den x, hd, h]; norm_num
  · right; rw [← Rat.num_div_den x, hd, h]; norm_num


theorem main2 : ∀ (S : Finset ℕ), ¬ S.Nonempty → (∀ p ∈ S, p.Prime) →
    ∃ C k δ : ℝ, 0 < C ∧ 0 < k ∧ 0 < δ ∧ δ < 1 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (n + 1) → ℚ, (∀ i, IsSUnit S (x i)) →
        (∀ I : Finset (Fin (n + 1)), I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
          C ^ (-((n : ℝ) ^ k)) * heightH S x ^ (1 - δ) < sumN S x := by
  intro S hS _
  have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
  subst hSe
  refine ⟨1, 1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n hn x hx hsub
  -- every entry is 1 or -1
  have hpm : ∀ i, x i = 1 ∨ x i = -1 := fun i => sunit_empty _ (hx i)
  -- all entries agree
  have hall : ∀ i, x i = x 0 := by
    intro i
    by_contra hne
    have hi0 : i ≠ 0 := by rintro rfl; exact hne rfl
    have : x i + x 0 = 0 := by
      rcases hpm i with h1 | h1 <;> rcases hpm 0 with h2 | h2 <;>
        simp [h1, h2] at hne ⊢
    refine hsub {i, 0} ⟨i, by simp⟩ ?_
    rw [Finset.sum_pair hi0]
    exact this
  have habs : |((x 0 : ℚ) : ℝ)| = 1 := by
    rcases hpm 0 with h | h <;> rw [h] <;> norm_num
  have hsum : (∑ i, x i) = (n + 1 : ℕ) * x 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hall i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    ring
  have hH : heightH ∅ x = 1 := by
    unfold heightH
    rw [Finset.prod_empty, mul_one]
    have : (fun i => |((x i : ℚ) : ℝ)|) = fun _ => (1 : ℝ) := by
      funext i
      rcases hpm i with h | h <;> rw [h] <;> norm_num
    rw [this, Finset.sup'_const]
  have hN : sumN ∅ x = (n : ℝ) + 1 := by
    unfold sumN
    rw [Finset.prod_empty, mul_one, hsum]
    push_cast
    rw [abs_mul, habs, mul_one, abs_of_nonneg (by positivity)]
  rw [hH, hN, Real.one_rpow, Real.one_rpow, one_mul]
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end OMAProof60219

theorem OMA.solution : OMA.R_mo_60219_R1.H2 := OMAProof60219.main2
