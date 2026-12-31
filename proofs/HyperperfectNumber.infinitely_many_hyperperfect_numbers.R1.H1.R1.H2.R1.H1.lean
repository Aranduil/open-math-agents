import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1_H2_R1

/-! # Hyperperfect power-shift prime family

Credit: @para1lel. -/

namespace HyperShift
open Polynomial
open scoped Polynomial

private theorem sixth_order {z : ℂ} (hq : z^2 = z-1) : orderOf z = 6 := by
  have h3 : z^3 = -1 := by linear_combination (z+1)*hq
  have h6 : z^6 = 1 := by rw [show (6:ℕ) = 3*2 by decide,pow_mul,h3]; norm_num
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) h6
  intro p hp hd
  have h : p = 2 ∨ p = 3 := by have := Nat.le_of_dvd (by decide : 0 < 6) hd; interval_cases p <;> norm_num at *
  rcases h with rfl | rfl
  · norm_num [h3]
  · change z^2 ≠ 1
    intro he
    have hz : z = 2 := by linear_combination he - hq
    rw [hz] at hq; norm_num at hq

private theorem bad_residue {z : ℂ} {k : ℕ} (hz : z^k = z-1) (hq : z^2 = z-1) : k%6=2 := by
  have ho := sixth_order hq
  have hf : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
  have hm := hf.pow_eq_pow_iff_modEq.mp (hz.trans hq.symm)
  simpa [Nat.ModEq,ho] using hm

/-- Selmer's coprime-mirror argument for X^k-X+1. -/
theorem irreducible_good {k : ℕ} (hk : 1 < k) (hr : k%6 ≠ 2) : Irreducible (X^k-X+1 : ℤ[X]) := by
  have hp : (X^k-X+1 : ℤ[X]) = trinomial 0 1 k 1 (-1) 1 := by simp [trinomial]; ring
  rw [hp]
  apply IsUnitTrinomial.irreducible_of_coprime' ⟨0,1,k,zero_lt_one,hk,1,-1,1,rfl⟩
  rintro z ⟨h1,h2⟩
  rw [trinomial_mirror zero_lt_one hk (1 : ℤˣ).ne_zero (1 : ℤˣ).ne_zero] at h2
  simp [trinomial] at h1 h2
  have hpow : z^k = z-1 := by linear_combination h1
  have hprev : z^(k-1) = z := by linear_combination h1 - h2
  have he : z^k = z^2 := by nth_rw 1 [show k=k-1+1 by omega]; rw [pow_succ,hprev,pow_two]
  exact hr (bad_residue hpow (he.symm.trans hpow))

/-- In the exceptional residue, the sixth cyclotomic polynomial divides the trinomial. -/
theorem exceptional_factor (m : ℕ) : (X^2-X+1 : ℤ[X]) ∣ X^(6*m+2)-X+1 := by
  have h6 : (X^2-X+1 : ℤ[X]) ∣ X^6-1 := ⟨(X+1)*(X^3-1),by ring⟩
  have hm := h6.trans (sub_one_dvd_pow_sub_one (X^6 : ℤ[X]) m)
  convert dvd_add (dvd_mul_of_dvd_left hm (X^2)) (dvd_refl (X^2-X+1 : ℤ[X])) using 1
  rw [pow_add,pow_mul]; ring

private theorem trinomial_degree {k : ℕ} (hk : 1 < k) : (X^k-X+1 : ℤ[X]).natDegree = k := by
  have hp : (X^k-X+1 : ℤ[X]) = trinomial 0 1 k 1 (-1) 1 := by simp [trinomial]; ring
  rw [hp,trinomial_natDegree zero_lt_one hk one_ne_zero]

theorem irreducible_iff {k : ℕ} (hk : 1 < k) :
    Irreducible (X^k-X+1 : ℤ[X]) ↔ k = 2 ∨ k%6 ≠ 2 := by
  have hq : Irreducible (X^2-X+1 : ℤ[X]) := by rw [← cyclotomic_six]; exact cyclotomic.irreducible (by decide)
  constructor
  · intro hi
    by_contra! h
    have he : k = 6*(k/6)+2 := by omega
    have hd : (X^2-X+1 : ℤ[X]) ∣ X^k-X+1 := by rw [he]; exact exceptional_factor _
    have hle := natDegree_le_of_dvd (hq.associated_of_dvd hi hd).dvd' hq.ne_zero
    rw [trinomial_degree hk,trinomial_degree (by decide : 1 < 2)] at hle
    omega
  · rintro (rfl | h); exact hq; exact irreducible_good hk h

end HyperShift

theorem OMA.solution : OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1_H2_R1.H1 := fun _ hk => HyperShift.irreducible_iff hk
