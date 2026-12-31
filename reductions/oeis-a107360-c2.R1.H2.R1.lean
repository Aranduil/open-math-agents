import OMAReductions.R_oeis_a107360_c2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A107360
-- The obstruction at 2p+1 is from my proof of the even step, PR #421576.
-- The two exponent families below are the ones considered in the
-- Bateman, Selfridge and Wagstaff conjecture, as quoted in A107360.

namespace OMA.R_oeis_a107360_c2_R1_H2_R1

/-!
# A common exponent and a short witness

For odd p > 5, set M = 2^p-1 and W = (2^p+1)/3. We have
M-1 = 3(W-1). Thus a pair of primes must pass just one modular
test modulo MW, with exponent M-1, for every positive base below W.
In the other direction, the least prime factor of a composite member
is small enough to witness failure of that test. It even suffices to
look at primes of the form 2kp+1. We prove the exact criterion below.
-/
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

theorem exact_division {p : ℕ} (odd : p%2 ≠ 0) :
    3*((2^p+1)/3) = 2^p+1 := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    show p = 2*(p/2)+1 by omega,pow_succ,pow_mul,
    show (2:ZMod 3)^2 = 1 by decide,one_pow,one_mul]
  decide

theorem large_pow {p : ℕ} (big : 5 < p) : 64 ≤ 2^p :=
  Nat.pow_le_pow_right (by decide : 0 < 2) big

theorem joint {p a : ℕ} (big : 5 < p)
    (m : (2^p-1).Prime) (w : ((2^p+1)/3).Prime)
    (ha : 0 < a) (small : a < (2^p+1)/3) :
    a^(2^p-2) ≡ 1 [MOD (2^p-1)*((2^p+1)/3)] := by
  have size := large_pow big
  have ex := exact_division (p:=p) (by have := (odd_prime m w).2;omega)
  have lt : (2^p+1)/3 < 2^p-1 := by omega
  have cop : (2^p-1).Coprime ((2^p+1)/3) :=
    m.coprime_iff_not_dvd.mpr fun d => lt.not_ge (Nat.le_of_dvd w.pos d)
  have one {q : ℕ} (hq : q.Prime) (s : a < q) : a^(q-1) ≡ 1 [MOD q] :=
    Nat.ModEq.pow_card_sub_one_eq_one hq
      (hq.coprime_iff_not_dvd.mpr (fun d => s.not_ge (Nat.le_of_dvd ha d))).symm
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · rw [show 2^p-2 = 2^p-1-1 by omega]
    exact one m (small.trans lt)
  · rw [show 2^p-2 = ((2^p+1)/3-1)*3 by omega,pow_mul]
    simpa only [one_pow] using (one w small).pow 3

theorem squares (n r : ℕ) (hr : 3 < r) :
    Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x % r) n = 3^(2^n) % r := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ n ih =>
    change (Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x % r) n) *
      (Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x % r) n) % r = _
    rw [ih,pow_succ 2,pow_mul,pow_two,Nat.mod_mul_mod,Nat.mul_mod_mod]

theorem base_three {p : ℕ} (big : 5 < p)
    (m : (2^p-1).Prime) (w : ((2^p+1)/3).Prime) :
    Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x % ((2^p-1)*((2^p+1)/3))) p = 9 := by
  have size := large_pow big
  have lt : 9 < (2^p-1)*((2^p+1)/3) := by
    have := Nat.le_mul_of_pos_right (2^p-1) w.pos
    omega
  have h := (joint (a:=3) big m w (by decide) (by omega)).mul_right (3^2)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 2^p),one_mul] at h
  rw [squares p _ (by omega)]
  exact Eq.trans h (Nat.mod_eq_of_lt lt)

theorem product_identity {p : ℕ} (odd : p%2 ≠ 0) :
    3*((2^p-1)*((2^p+1)/3)) = 4^p-1 := by
  rw [mul_left_comm,exact_division odd,mul_comm,
    ← Nat.sq_sub_sq,one_pow,show (4:ℕ) = 2*2 by decide,mul_pow,pow_two]

/-- A prime dividing MW cannot be 3. The 3 in 4^p-1 has already
been removed. -/
theorem nonthree {p : ℕ} (prime : p.Prime) (big : 5 < p) :
    ¬3 ∣ (2^p-1)*((2^p+1)/3) := by
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  have nd : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h
    omega
  have split : p%3 = 1 ∨ p%3 = 2 := by omega
  have prod := product_identity (p:=p) (by omega)
  intro d
  have e : (4 : ZMod 9)^p = 1 := by
    have h : 9 ∣ 4^p-1 := by rw [← prod];exact Nat.mul_dvd_mul_left 3 d
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow p 4 (by decide)),
      ← ZMod.natCast_eq_natCast_iff,eq_comm] at h
    simpa using h
  rw [← Nat.div_add_mod p 3,pow_add,pow_mul,
    show (4 : ZMod 9)^3 = 1 by decide,one_pow,one_mul] at e
  rcases split with h|h <;> rw [h] at e <;> revert e <;> decide

theorem progression {p r : ℕ} (prime : p.Prime) (big : 5 < p)
    (hr : r.Prime) (d : r ∣ (2^p-1)*((2^p+1)/3)) : 2*p ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact p.Prime := ⟨prime⟩
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  have e : (4 : ZMod r)^p = 1 := by
    have h : r ∣ 4^p-1 := by
      rw [← product_identity (p:=p) (by omega)]
      exact d.trans (dvd_mul_left _ _)
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow p 4 (by decide)),
      ← ZMod.natCast_eq_natCast_iff,eq_comm] at h
    simpa using h
  have ne : (4 : ZMod r) ≠ 1 := by
    intro h
    have t : r ∣ 3 := by
      have z : 1 ≡ 4 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h.symm)
      exact (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp z
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp t
    exact nonthree prime big (this ▸ d)
  have nz : (4 : ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow prime.ne_zero] at e
    exact zero_ne_one e
  have orn : r%2 = 1 := by
    refine hr.eq_two_or_odd.resolve_left ?_
    rintro rfl
    exact nz (by simpa using (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide))
  have op : (2:ℕ).Coprime p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  apply op.mul_dvd_of_dvd_of_dvd (by omega)
  rw [← orderOf_eq_prime e ne]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem short_witness {p : ℕ} (prime : p.Prime) (big : 5 < p) :
    ¬ ((2^p-1).Prime ∧ ((2^p+1)/3).Prime) ↔
    ∃ r : ℕ, r.Prime ∧ 2*p ∣ r-1 ∧ r^2 ≤ 2^p-1 ∧
      ¬ (r^(2^p-2) ≡ 1 [MOD (2^p-1)*((2^p+1)/3)]) := by
  have size := large_pow big
  have wm : (2^p+1)/3 ≤ 2^p-1 := by omega
  constructor
  · intro bad
    obtain ⟨n,lo,hi,div,fail⟩ :
        ∃ n : ℕ, 1 < n ∧ n ≤ 2^p-1 ∧ n ∣ (2^p-1)*((2^p+1)/3) ∧ ¬n.Prime := by
      by_cases m : (2^p-1).Prime
      · exact ⟨_,by omega,wm,dvd_mul_left _ _,fun h => bad ⟨m,h⟩⟩
      · exact ⟨_,by omega,le_rfl,dvd_mul_right _ _,m⟩
    have hr := Nat.minFac_prime (n:=n) (by omega)
    have d := (Nat.minFac_dvd n).trans div
    refine ⟨n.minFac,hr,progression prime big hr d,
      (Nat.minFac_sq_le_self (by omega) fail).trans hi,?_⟩
    intro h
    have t := h.of_dvd d
    have z : n.minFac^(2^p-2) ≡ 0 [MOD n.minFac] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
    have := Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp (t.symm.trans z))
    exact hr.ne_one this
  · rintro ⟨r,hr,_,sq,fail⟩ ⟨m,w⟩
    have h : r < (2^p+1)/3 := by
      by_contra! g
      have a : 2^p+1 < 3*r+3 := by omega
      have b : 21 ≤ r := by omega
      have c : r^2 < 2^p := by omega
      nlinarith
    exact fail (joint big m w hr.pos h)
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem finite_test :
    ∀ i : Fin 64, ∀ j : Fin 32, let p := 32*i.val+j.val
      5 < p → (∀ q ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ), p%q ≠ 0 ∨ p=q) →
      Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x % ((2^p-1)*((2^p+1)/3))) p = 9 →
      p ∈ ({3,5,7,13,17,19,31,61,127} : Finset ℕ) := by decide +kernel

theorem bounded {p : ℕ} (m : (2^p-1).Prime) (w : ((2^p+1)/3).Prime)
    (bound : p < 2048) :
    p ∈ ({3,5,7,13,17,19,31,61,127} : Finset ℕ) := by
  obtain ⟨prime,odd⟩ := odd_prime m w
  by_cases big : 5 < p
  swap
  · have := prime.two_le
    rcases (show p = 3 ∨ p = 5 by omega) with rfl|rfl <;> decide
  have scan := finite_test ⟨p/32,by omega⟩ ⟨p%32,by omega⟩
  change let a := 32*(p/32)+p%32
         5 < a → (∀ q ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ), a%q ≠ 0 ∨ a=q) →
         Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x % ((2^a-1)*((2^a+1)/3))) a = 9 →
         a ∈ ({3,5,7,13,17,19,31,61,127} : Finset ℕ) at scan
  rw [Nat.div_add_mod] at scan
  refine scan big (fun q hq => ?_) (base_three big m w)
  by_cases z : p%q = 0
  · have n : q ≠ 1 := by intro e;subst q;revert hq;decide
    exact .inr ((Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero z) |>.resolve_left n).symm
  · exact .inl z

/-!
The first test concerns the thin set of four exponential forms.
The second asks for witnesses outside these forms. The hypotheses
only apply to primes which have survived both preliminary tests.
They are necessary too, so the split assumes no stronger conjecture.
-/

def H1 : Prop := ∀ p : ℕ, p.Prime → 2048 ≤ p → ¬(2*p+1).Prime →
  3^(2^p) ≡ 9 [MOD (2^p-1)*((2^p+1)/3)] →
  (∃ k : ℕ, p+1 = 2^k ∨ p = 2^k+1 ∨ p+3 = 4^k ∨ p = 4^k+3) →
  ∃ r : ℕ, r.Prime ∧ 2*p ∣ r-1 ∧ r^2 ≤ 2^p-1 ∧
    ¬ (r^(2^p-2) ≡ 1 [MOD (2^p-1)*((2^p+1)/3)])

def H2 : Prop := ∀ p : ℕ, p.Prime → 2048 ≤ p → ¬(2*p+1).Prime →
  3^(2^p) ≡ 9 [MOD (2^p-1)*((2^p+1)/3)] →
  (∀ k : ℕ, p+1 ≠ 2^k ∧ p ≠ 2^k+1 ∧ p+3 ≠ 4^k ∧ p ≠ 4^k+3) →
  ∃ r : ℕ, r.Prime ∧ 2*p ∣ r-1 ∧ r^2 ≤ 2^p-1 ∧
    ¬ (r^(2^p-2) ≡ 1 [MOD (2^p-1)*((2^p+1)/3)])

theorem main : H1 → H2 → OMA.R_oeis_a107360_c2_R1.H2 := by
  intro h₁ h₂ p _ m w
  by_cases small : p < 2048
  · exact bounded m w small
  have big : 5 < p := by omega
  have prime := (odd_prime m w).1
  have ex := obstruction m w big
  have z := (joint (a:=3) big m w (by decide)
    (by have := large_pow big;omega)).mul_right (3^2)
  rw [← pow_add,Nat.sub_add_cancel (by have := large_pow big;omega : 2 ≤ 2^p),one_mul] at z
  exfalso
  refine ((short_witness prime big).mpr ?_) ⟨m,w⟩
  by_cases shape : ∃ k : ℕ, p+1 = 2^k ∨ p = 2^k+1 ∨ p+3 = 4^k ∨ p = 4^k+3
  · exact h₁ p prime (by omega) ex z shape
  · push Not at shape
    exact h₂ p prime (by omega) ex z shape

theorem necessary (sol : OMA.R_oeis_a107360_c2_R1.H2) : H1 ∧ H2 := by
  have result (p : ℕ) (prime : p.Prime) (large : 2048 ≤ p) :
      ¬ ((2^p-1).Prime ∧ ((2^p+1)/3).Prime) := by
    rintro ⟨m,w⟩
    have h := sol p (by have := (odd_prime m w).2;omega) m w
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  constructor <;> intro p prime large _ _ _ <;>
    exact (short_witness prime (by omega)).mp (result p prime large)

end OMA.R_oeis_a107360_c2_R1_H2_R1
