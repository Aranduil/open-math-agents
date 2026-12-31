import OMAReductions.R_oeis_a000166_R2
import Mathlib

-- Uses the signed-period and cofactor congruences of @hafidh561 and @Heart-galaxy
-- from the parent reduction (PR #150243) and its predecessor (PR #8815).

namespace OMA.R_oeis_a000166_R2_H2_R2

open A000166R2

/-!
For even n write n−1 = d t² with d squarefree. The factorization
D(n) = (n−1) (n D(n−2) − 1) shows the second factor must also
be d times a square. Every prime in d thus belongs to the exceptional
set from the parent reduction. The Jacobi obstruction at n−5 removes 11.
The remaining small-supported branch is the quadratic progression 3t²+1.
-/

/-- The squarefree core has an exceptional prime larger than 71. -/
def H1 : Prop :=
  ∀ d t u : ℕ, Squarefree d → 71 < d → (d % 8 = 3 ∨ d % 8 = 5) →
    t % 2 = 1 → 10000 < d * t ^ 2 + 1 →
    (∀ p : ℕ, p.Prime → p ∣ d →
      (p = 3 ∨ 71 < p) ∧ numDerangements (p - 1) ≡ 1 [MOD p]) →
    (∀ q : ℕ, q.Prime → q ∣ d * t ^ 2 - 2 → q % 8 ≠ 5 ∧ q % 8 ≠ 7) →
    (d * t ^ 2 + 1) * numDerangements (d * t ^ 2 - 1) ≠ d * u ^ 2 + 1

/-- The only possible small squarefree core is 3, with a 3-adic restriction on t. -/
def H2 : Prop :=
  ∀ t u : ℕ, 57 < t → t % 2 = 1 → ¬3 ∣ t →
    ((3 * t ^ 2 + 1) % 11 = 5 ∨ (3 * t ^ 2 + 1) % 11 = 6 ∨
      (3 * t ^ 2 + 1) % 11 = 10) →
    (∀ q : ℕ, q.Prime → q ∣ 3 * t ^ 2 - 2 → q % 8 ≠ 5 ∧ q % 8 ≠ 7) →
    (3 * t ^ 2 + 1) * numDerangements (3 * t ^ 2 - 1) ≠ 3 * u ^ 2 + 1

theorem jacobi11 {n a : ℕ} (hn : 5 ≤ n) (he : Even n) (hs : numDerangements n = a^2) :
    n % 11 = 3 ∨ n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by
  have h := signed_mod_period (n-5) 5
  rw [show 5+(n-5) = n by omega, he.neg_one_pow, one_mul, hs, Nat.cast_pow,
    show (-1 : ℤ)^5 * (numDerangements 5 : ℤ) = -44 by rfl] at h
  have ht : jacobiSym (-44) (n-5) ≠ -1 := by
    rw [← jacobiSym.mod_left' h.eq, jacobiSym.pow_left]
    intro H
    nlinarith [sq_nonneg (jacobiSym a (n-5))]
  have ho : Odd (n - 5) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
  have hr : jacobiSym (-11) (n - 5) = jacobiSym (↑(n-5 : ℕ)) 11 := by
    rw [jacobiSym.neg _ ho, ← Nat.cast_ofNat (n := 11)]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h'|h'
    · rw [ZMod.χ₄_nat_one_mod_four h', one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) h']
    · rw [ZMod.χ₄_nat_three_mod_four h',
        jacobiSym.quadratic_reciprocity_three_mod_four (by decide) h', neg_mul_neg, one_mul]
  rw [← jacobiSym.div_four_left (by decide) (Nat.odd_iff.mp ho),
    show (-44 : ℤ) / 4 = -11 by decide, hr,
    jacobiSym.mod_left, ← Int.natCast_emod] at ht
  have hb := Nat.mod_lt (n-5) (by decide : 0 < 11)
  generalize hres : (n-5) % 11 = r at ht hb
  have : r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 10 := by
    interval_cases r <;> norm_num at *
  omega

theorem signed_iter (k : ℕ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun i z => 1 - (i+1 : ℤ) * z) k =
      (-1 : ℤ)^k * numDerangements k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [signedDerangements_succ]
    push_cast
    rw [← ih]

theorem small_test : ∀ p : Fin 72, p.val.Prime →
    (p.val : ℤ) ∣ (Nat.rec (motive := fun _ => ℤ) 1
      (fun i z => 1 - (i+1 : ℤ) * z) (p.val-1) - 1) → p.val = 3 ∨ p.val = 11 := by
  decide +kernel

theorem common_core {x y a : ℕ} (hx : 0 < x) (hs : x * y = a^2) :
    ∃ d t u : ℕ, Squarefree d ∧ x = d*t^2 ∧ y = d*u^2 := by
  obtain ⟨d,t,hdt,hd⟩ := Nat.sq_mul_squarefree x
  rw [mul_comm] at hdt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (by rw [← hdt]; exact dvd_mul_right _ _) hx
  have hda : d ∣ a := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [← hs, ← hdt]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨b,hb⟩ := hda
  have hty : t^2 * y = d * b^2 := by
    apply Nat.eq_of_mul_eq_mul_left hd0
    rw [← mul_assoc, hdt, hs, hb, mul_pow, ← mul_assoc, ← sq]
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega] at hdt
    simp at hdt
    omega
  have htb : t ∣ b := by
    have aux : t ∣ a := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      rw [← hs, ← hdt]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨z,hz⟩ := aux
    have hdy : d*y = z^2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos ht 2)
      rw [← mul_assoc, mul_comm (t^2) d, hdt, hs, hz, mul_pow]
    have hdz : d ∣ z := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (by rw [← hdy]; exact dvd_mul_right _ _)
    obtain ⟨v,hv⟩ := hdz
    refine ⟨v, Nat.eq_of_mul_eq_mul_left hd0 ?_⟩
    rw [← hb, hz, hv]
    ring
  obtain ⟨u,hu⟩ := htb
  refine ⟨d,t,u,hd,hdt.symm, Nat.eq_of_mul_eq_mul_left (pow_pos ht 2) ?_⟩
  rw [hty, hu]
  ring

theorem core_prime {n a d t u p : ℕ} (hn : 10000 < n) (he : Even n)
    (hs : numDerangements n = a^2) (hd : n-1 = d * t^2)
    (hy : numDerangements (n-2) + numDerangements (n-1) = d * u^2)
    (hp : p.Prime) (hp' : p ∣ d) :
    (p = 3 ∨ 71 < p) ∧ numDerangements (p - 1) ≡ 1 [MOD p] := by
  have hpd : p ∣ n - 1 := by rw [hd]; exact dvd_mul_of_dvd_left hp' _
  have hpy : p ∣ numDerangements (n-2) + numDerangements (n-2+1) := by
    rw [show n-2+1=n-1 by omega, hy]; exact dvd_mul_of_dvd_left hp' _
  have hcon : (-1:ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ 1 [ZMOD p] := by
    by_contra h
    exact cofactor_not_dvd_of_residue hp (by rwa [show n-2+1=n-1 by omega]) h hpy
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h|h
    · rw [h] at hpd
      rw [Nat.even_iff] at he
      omega
    · exact Nat.odd_iff.mpr h
  have he' : Even (p-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hpodd; omega
  constructor
  · by_cases hsmall : p < 72
    · have hsel := small_test ⟨p,hsmall⟩ hp (by
        dsimp
        rw [signed_iter, ← neg_sub, Int.dvd_neg]
        exact Int.modEq_iff_dvd.mp hcon)
      change p = 3 ∨ p = 11 at hsel
      rcases hsel with e|e
      · exact .inl e
      · rw [e] at hpd
        have hm := jacobi11 (by omega : 5 ≤ n) he hs
        omega
    · omega
  · rw [he'.neg_one_pow, one_mul] at hcon
    exact Int.natCast_modEq_iff.mp (by rw [Nat.cast_one]; exact hcon)

theorem cofactor_eq {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    n * numDerangements (n-2) =
      (numDerangements (n-2) + numDerangements (n-1)) + 1 := by
  have hc := numDerangements_succ (n-2)
  have hev : Even (n-2) := by rw [Nat.even_iff] at he ⊢; omega
  rw [hev.neg_one_pow, show n-2+1 = n-1 by omega] at hc
  have e : ((n:ℤ) - 1) * numDerangements (n-2) = numDerangements (n-1) + (1:ℤ) := by
    rw [Int.natCast_sub (by omega : 2 ≤ n)] at hc
    norm_num at hc
    linarith
  rw [sub_mul, one_mul] at e
  exact_mod_cast (by linarith : (n:ℤ) * numDerangements (n-2) =
    (numDerangements (n-2):ℤ) + numDerangements (n-1) + 1)

theorem three_restriction {n t u : ℕ} (hn : 10000 < n) (he : Even n)
    (hd : n-1 = 3*t^2) (hy : n * numDerangements (n-2) = 3*u^2+1) :
    ¬3 ∣ t := by
  rintro ⟨j,hj⟩
  have hm : 27 ∣ n-1 := by rw [hd,hj]; exact ⟨j^2,by ring⟩
  have hm' : (n-2) % 27 = 26 := by omega
  have h := signed_mod_reduce 27 (n-2)
  have hev : Even (n-2) := by rw [Nat.even_iff] at he ⊢; omega
  rw [hev.neg_one_pow, one_mul, hm', ← signed_iter] at h
  have hc : Nat.rec (motive := fun _ => ℤ) 1
      (fun i z => 1 - (i+1 : ℤ) * z) 26 ≡ 10 [ZMOD (27:ℤ)] := by decide +kernel
  have h' : numDerangements (n-2) ≡ 10 [MOD 27] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact h.trans hc
  have hm1 : n ≡ 1 [MOD 27] := by unfold Nat.ModEq; omega
  have hu := hm1.mul h'
  rw [hy] at hu
  have hc' : ∀ x : Fin 27, ¬ (3 * x.val^2 + 1 ≡ 10 [MOD 27]) := by decide +kernel
  apply hc' ⟨u%27,Nat.mod_lt _ (by decide)⟩
  exact ((show u % 27 ≡ u [MOD 27] from Nat.mod_mod _ _).pow 2 |>.mul_left 3 |>.add_right 1).trans hu

theorem mod8_core {n d t : ℕ} (h8 : n % 8 = 4 ∨ n % 8 = 6)
    (hd : n-1 = d*t^2) : (d % 8 = 3 ∨ d % 8 = 5) ∧ t % 2 = 1 := by
  have ht : (n-1) % 8 = (d%8 * ((t%8)^2 % 8)) % 8 := by
    conv_lhs => rw [hd,Nat.mul_mod,Nat.pow_mod]
  generalize hr : t % 8 = r at ht
  have hr' : r < 8 := by omega
  interval_cases r <;> norm_num at ht <;> omega

theorem core_three_or_large {d : ℕ} (hd : Squarefree d) (h8 : d%8 = 3 ∨ d%8 = 5)
    (hpri : ∀ p : ℕ, p.Prime → p ∣ d → p = 3 ∨ 71 < p) : d = 3 ∨ 71 < d := by
  by_cases hb : 71 < d
  · exact .inr hb
  have h0 : 0 < d := by omega
  have he := Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' (p := 3) (by
    intro p hp hp'
    have := Nat.le_of_dvd h0 hp'
    exact (hpri p hp hp').resolve_right (by omega))
  have hlen : d.primeFactorsList.length ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    omega
  have hd3 := (hd.dvd_pow_iff_dvd hlen).mp (dvd_of_eq he)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with h|h
  · omega
  · exact .inl h

theorem main : H1 → H2 → OMA.R_oeis_a000166_R2.H2 := by
  intro h1 h2 n a hn he h8 _ hq _ _ hs
  have hf : (n-1) * (numDerangements (n-2) + numDerangements (n-1)) = a^2 := by
    rw [← hs]
    simpa only [show n-2+1=n-1 by omega, show n-2+2=n by omega] using
      (numDerangements_add_two (n-2)).symm
  obtain ⟨d,t,u,hd,hdt,hy⟩ := common_core (by omega : 0 < n-1) hf
  have h8' := mod8_core h8 hdt
  have hpri := fun p hp hp' => core_prime hn he hs hdt hy (p:=p) hp hp'
  have hco := cofactor_eq (by omega : 2 ≤ n) he
  rw [hy] at hco
  have hdn : d*t^2+1=n := by omega
  have hdm : d*t^2-1=n-2 := by omega
  have hq' : ∀ q : ℕ, q.Prime → q ∣ d*t^2-2 → q%8 ≠ 5 ∧ q%8 ≠ 7 := by
    rwa [show d*t^2-2=n-3 by omega]
  rcases core_three_or_large hd h8'.1 (fun p hp hp' => (hpri p hp hp').1) with h3|hbig
  · subst d
    have ht : 57 < t := by
      by_contra! h
      have : t^2 ≤ 57^2 := Nat.pow_le_pow_left h 2
      omega
    have h3t := three_restriction hn he hdt hco
    have hr : n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 10 := by
      have hm := jacobi11 (by omega : 5 ≤ n) he hs
      have hres : n%11 = (3*(t%11)^2+1)%11 := by
        rw [← hdn]; simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
      generalize hr' : t%11 = r at hres
      have hlt : r < 11 := by omega
      interval_cases r <;> norm_num at hres <;> omega
    apply h2 t u ht h8'.2 h3t (by rwa [hdn]) hq'
    rwa [hdn, hdm]
  · apply h1 d t u hd hbig h8'.1 h8'.2 (by rwa [hdn]) hpri hq'
    rwa [hdn, hdm]

end OMA.R_oeis_a000166_R2_H2_R2
