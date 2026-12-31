import OMAReductions.R_oeis_a107360_c2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A107360

namespace OMA.P_oeis_a107360_c2_R1_H1

theorem odd_prime {p : ℕ} (m : (2^p-1).Prime) (w : ((2^p+1)/3).Prime) :
    p.Prime ∧ p%2 = 1 := by
  have h : p ≠ 1 := by
    rintro rfl
    exact (by decide : ¬Nat.Prime (2^1-1)) m
  have pp := (Nat.prime_of_pow_sub_one_prime h m).2
  refine ⟨pp,pp.eq_two_or_odd.resolve_left ?_⟩
  rintro rfl
  exact (by decide : ¬Nat.Prime ((2^2+1)/3)) w

/-- For every simultaneous exponent after 5, the number 2p+1 is composite.
Fermat would force it to divide one of the two larger primes. -/
theorem obstruction {p : ℕ} (m : (2^p-1).Prime) (w : ((2^p+1)/3).Prime)
    (large : 5 < p) : ¬Nat.Prime (2*p+1) := by
  intro prime
  let q := 2*p+1
  have hq : q.Prime := prime
  let _ : Fact q.Prime := ⟨hq⟩
  have lo : 3 < q := by unfold q;omega
  have big (n : ℕ) (hn : 6 ≤ n) : 6*n+5 < 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ];omega
  have size := big p large
  have nz : (2 : ZMod q) ≠ 0 := by
    have no : ¬q ∣ 2 := fun h => lo.not_ge ((Nat.le_of_dvd (by decide) h).trans (by decide))
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp no)
  have fer : ((2 : ZMod q)^p)^2 = 1 := by
    rw [← pow_mul,show p*2 = q-1 by unfold q;omega]
    exact ZMod.pow_card_sub_one_eq_one nz
  have prod : q ∣ (2^p-1)*(2^p+1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2^p),Nat.cast_add,Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat]
    linear_combination fer
  rcases hq.dvd_mul.mp prod with d|d
  · have e := (Nat.dvd_prime m).mp d
    unfold q at e
    omega
  · have mod3 : 3 ∣ 2^p+1 := by
      have hp := (odd_prime m w).2
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
        show p = 2*(p/2)+1 by omega,pow_succ,pow_mul,
        show (2:ZMod 3)^2 = 1 by decide,one_pow,one_mul]
      decide
    have both : 3*q ∣ 2^p+1 := by
      have cop : q.Coprime 3 := hq.coprime_iff_not_dvd.mpr
        (fun h => lo.not_ge (Nat.le_of_dvd (by decide) h))
      exact cop.symm.mul_dvd_of_dvd_of_dvd mod3 d
    have wd : q ∣ (2^p+1)/3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      (by rw [Nat.mul_div_cancel' mod3];exact both)
    have e := (Nat.dvd_prime w).mp wd
    unfold q at e
    omega

end OMA.P_oeis_a107360_c2_R1_H1

theorem OMA.solution : OMA.R_oeis_a107360_c2_R1.H1 := by
  intro p even m w
  have odd := (OMA.P_oeis_a107360_c2_R1_H1.odd_prime m w).2
  omega
