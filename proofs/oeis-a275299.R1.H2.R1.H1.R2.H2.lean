import OMAReductions.R_oeis_a275299_R1_H2_R1_H1_R2

/-!
# The common prime recurrence on the divisor-sum side

Source: https://oeis.org/A002325
Credit: @retiredrats

The divisors of pn are the union of the divisors of n and p times
the divisors of n. Their intersection consists of p times the divisors
of n/p if p divides n, and is empty otherwise.
-/

namespace Divisors275

open Finset

private theorem unite {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    (p*n).divisors = n.divisors ∪ n.divisors.image (p*·) := by
  ext d
  simp only [Nat.mem_divisors,mem_union,mem_image]
  have nz := mul_ne_zero hp.ne_zero hn.ne'
  constructor
  · rintro ⟨h,_⟩
    by_cases hd : p ∣ d
    · obtain ⟨x,rfl⟩ := hd
      exact Or.inr ⟨x,⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp h,hn.ne'⟩,rfl⟩
    · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h,hn.ne'⟩
  · rintro (⟨h,_⟩|⟨x,⟨hx,_⟩,rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right h p,nz⟩
    · exact ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mpr hx,nz⟩

private theorem common {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    n.divisors ∩ n.divisors.image (p*·) =
      if p ∣ n then (n/p).divisors.image (p*·) else ∅ := by
  split
  next h =>
    have nn := (Nat.div_pos (Nat.le_of_dvd hn h) hp.pos).ne'
    ext d
    simp only [mem_inter, Nat.mem_divisors,mem_image]
    constructor
    · rintro ⟨⟨he,_⟩,x,_,rfl⟩
      exact ⟨x,⟨(Nat.dvd_div_iff_mul_dvd h).mpr he,nn⟩,rfl⟩
    · rintro ⟨x,⟨hx,_⟩,rfl⟩
      have he := (Nat.dvd_div_iff_mul_dvd h).mp hx
      exact ⟨⟨he,hn.ne'⟩,x,⟨dvd_trans (dvd_mul_left _ p) he,hn.ne'⟩,rfl⟩
  next h =>
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨e,f⟩ := mem_inter.mp hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp f
    exact h (dvd_trans (dvd_mul_right _ _) (Nat.mem_divisors.mp e).1)

private theorem weight {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    ∑ d ∈ s.image (p*·), ZMod.χ₈' (d:ℕ) = ZMod.χ₈' p * ∑ d ∈ s, ZMod.χ₈' (d:ℕ) := by
  rw [sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h),mul_sum]
  exact sum_congr rfl (fun i _ => by rw [Nat.cast_mul,map_mul])

end Divisors275

open Finset Divisors275

theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H1_R2.H2 := by
  unfold OMA.R_oeis_a275299_R1_H2_R1_H1_R2.H2
  intro D p n hp hn
  have h := sum_union_inter (s₁:=n.divisors) (s₂:=n.divisors.image (p*·))
    (f:=fun d : ℕ => ZMod.χ₈' d)
  rw [← unite hp hn, common hp hn, weight hp] at h
  unfold D
  by_cases dv : p ∣ n
  · rw [if_pos dv, weight hp] at h
    rw [if_pos dv,add_mul,one_mul]
    exact h
  · rw [if_neg dv,sum_empty] at h
    rw [if_neg dv,mul_zero,add_mul,one_mul]
    exact h
