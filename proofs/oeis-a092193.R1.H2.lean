import OMAReductions.R_oeis_a092193_R1

/-!
Multiplying H_k by p and removing H_{k/p} leaves precisely the
terms p/i with p ∤ i. Keep an explicit denominator prime to p
throughout the induction, then clear it at the end.
-/

open Finset

private theorem harmonic_step (k : ℕ) :
    OMA.S_oeis_a092193.harmonic (k+1) = OMA.S_oeis_a092193.harmonic k + 1 / ((k+1 : ℕ) : ℚ) := by
  unfold OMA.S_oeis_a092193.harmonic
  rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by
    ext i; simp only [mem_Icc,mem_insert]; omega,
    sum_insert (by simp),add_comm]

private theorem clear (p k : ℕ) (hp : p.Prime) :
    ∃ b : ℕ, ¬ p ∣ b ∧ ∃ a : ℤ,
      ((p : ℚ)*OMA.S_oeis_a092193.harmonic k - OMA.S_oeis_a092193.harmonic (k/p))*b = p*(a : ℚ) := by
  induction k with
  | zero => exact ⟨1,hp.not_dvd_one,0,by simp [OMA.S_oeis_a092193.harmonic]⟩
  | succ k ih =>
    obtain ⟨b,hb,a,h⟩ := ih
    rw [harmonic_step k, Nat.succ_div]
    by_cases d : p ∣ k+1
    · simp only [if_pos d]
      refine ⟨b,hb,a,?_⟩
      have eq : k+1 = p*(k/p+1) := by
        have ht := Nat.mul_div_cancel' d
        rw [Nat.succ_div, if_pos d] at ht
        exact ht.symm
      have cancel : (p : ℚ) * (1 / ((k+1 : ℕ) : ℚ)) = 1 / ((k/p+1 : ℕ) : ℚ) := by
        rw [eq,Nat.cast_mul]
        have pn := hp.pos
        field_simp
      rw [harmonic_step (k/p),mul_add,cancel,add_sub_add_right_eq_sub]
      exact h
    · simp only [if_neg d,add_zero]
      refine ⟨b*(k+1),fun dv => (hp.dvd_mul.mp dv).elim hb d,
        a*((k+1 : ℕ) : ℤ) + b,?_⟩
      rw [Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
      have nz : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
      linear_combination ((k+1 : ℕ) : ℚ) * h +
        (p : ℚ) * b * (one_div_mul_cancel nz)

theorem OMA.solution : OMA.R_oeis_a092193_R1.H2 := by
  intro p hp k _ hd
  obtain ⟨b,hb,a,h⟩ := clear p k hp
  let x := OMA.S_oeis_a092193.harmonic k
  let y := OMA.S_oeis_a092193.harmonic (k/p)
  have dn : ¬ p ∣ x.den := by
    intro dv
    have num : p ∣ x.num.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd num dv)
  have eq : (y.num : ℚ) * (x.den * (b : ℚ)) =
      p * ((x.num : ℚ)*b - (a : ℚ)*x.den) * y.den := by
    change ((p : ℚ)*x-y)*b = p*(a : ℚ) at h
    have hx : (x.num : ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp (Rat.num_div_den x)
    have hy : (y.num : ℚ) = y*y.den := (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp (Rat.num_div_den y)
    rw [hx,hy]
    linear_combination -(x.den : ℚ) * y.den * h
  have eqZ : y.num * ((x.den : ℤ) * b) =
      (p : ℤ) * ((x.num*b-a*x.den)*y.den) := by
    rw [← mul_assoc (p : ℤ)]
    exact_mod_cast eq
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (prime.dvd_mul.mp ⟨_,eqZ⟩).resolve_right
    (fun dv => (hp.dvd_mul.mp (by exact_mod_cast dv : p ∣ x.den*b)).elim dn hb)

