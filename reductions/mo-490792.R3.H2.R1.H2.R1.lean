import OMAReductions.R_mo_490792_R3_H2_R1

-- Reduction mo-490792.R3.H2.R1.H2.R1 of step mo-490792.R3.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
For P = n^6 + 6^n prime and k = (P - 1) / 24, put x = 6^k and y = 7^(6*k)
in the field modulo P. Quadratic reciprocity gives y^2 = -1 and determines
x^2 as the Jacobi symbol of 6 modulo n. Thus x must be one of two specific
values in each sign class. The local lemmas also work over composite moduli
satisfying these power identities.

The two hypotheses are sufficient exclusions of simultaneous congruences.
They may exclude composites as well. All admissible indices through 5000
are settled unconditionally at the end of the file.
-/

namespace OMA.R_mo_490792_R3_H2_R1_H2_R1

private lemma avoid_three {n : ℕ} (hn : 301 < n)
    (hp : (n^6 + 6^n).Prime) : ¬ 3 ∣ n := by
  intro h
  have h₁ : 3 ∣ n^6 := dvd_trans h (dvd_pow_self n (by decide))
  have h₂ : 3 ∣ 6^n := dvd_trans (by decide : 3 ∣ 6) (dvd_pow_self 6 (by omega))
  have hbig : 6 ≤ 6^n := by simpa using
    (pow_le_pow_right' (by decide : 1 ≤ (6 : ℕ)) (by omega : 1 ≤ n))
  exact Nat.not_prime_of_dvd_of_lt (dvd_add h₁ h₂) (by decide) (by omega) hp

private lemma avoid_five {n : ℕ} (hn : 301 < n)
    (hp : (n^6 + 6^n).Prime) : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 := by
  by_contra h
  have hn₁ : n^6 ≡ 4 [MOD 5] := by
    have cases : n % 5 = 2 ∨ n % 5 = 3 := by omega
    change n^6 % 5 = 4 % 5
    rw [Nat.pow_mod]
    rcases cases with e | e <;> rw [e]
  have hn₂ : 6^n ≡ 1 [MOD 5] := by
    simpa using (show 6 ≡ 1 [MOD 5] by decide).pow n
  have hd : 5 ∣ n^6 + 6^n := Nat.modEq_zero_iff_dvd.mp
    ((hn₁.add hn₂).trans (by decide : 4 + 1 ≡ 0 [MOD 5]))
  have hbig : 6 ≤ 6^n := by simpa using
    (pow_le_pow_right' (by decide : 1 ≤ (6 : ℕ)) (by omega : 1 ≤ n))
  exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega) hp

private lemma twelve_unit {n : ℕ} (ho : Odd n) (h3 : ¬3 ∣ n) :
    n^2 % 24 = 1 := by
  have h₂ := Nat.odd_iff.mp ho
  have h : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨
      n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h]

private lemma candidate_mod {n : ℕ} (hn : 301 < n) (ho : Odd n) (h3 : ¬3 ∣ n) :
    (n^6 + 6^n) % 24 = 1 := by
  have h₂ : n^2 ≡ 1 [MOD 24] := twelve_unit ho h3
  have h₆ : n^6 ≡ 1 [MOD 24] := by
    simpa only [← pow_mul, one_pow] using h₂.pow 3
  have hd : 24 ∣ 6^n :=
    dvd_trans (by decide : 24 ∣ (6 : ℕ)^3) (pow_dvd_pow 6 (by omega))
  exact (h₆.add hd.modEq_zero_nat)

private lemma symbol_at_index {n P : ℕ} (ho : Odd n) (hP : P = n^6 + 6^n)
    (hp4 : P % 4 = 1) :
    jacobiSym (n : ℤ) P = jacobiSym 6 n := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hp4, hP]
  have he : ((n^6 + 6^n : ℕ) : ℤ) % n = (6 : ℤ)^n % n := by
    push_cast
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd (dvd_pow_self _ (by decide : 6 ≠ 0)),
      zero_add, Int.emod_emod]
  rw [jacobiSym.mod_left, he, ← jacobiSym.mod_left, jacobiSym.pow_left]
  rcases jacobiSym.trichotomy 6 n with h | h | h
  · rw [h, zero_pow ho.pos.ne']
  · rw [h, one_pow]
  · rw [h, ho.neg_one_pow]

private lemma sixth_relation {n P : ℕ} (hP : P = n^6 + 6^n) :
    (n : ZMod P)^6 = -(6 : ZMod P)^n := by
  apply eq_neg_of_add_eq_zero_left
  have h := ZMod.natCast_self P
  conv_lhs at h => arg 1; rw [hP]
  push_cast at h
  exact h

/-- Raising the sixth-power relation to d = (P - 1) / 12 gives
6^(nd) equal to the Jacobi sign. Raise to n once more and use
n^2 = 1 modulo 24 to remove n from the exponent. -/
private lemma twelfth_power_test {n P : ℕ} (hn : 301 < n) (ho : Odd n)
    (hP : P = n^6 + 6^n) (hp : P.Prime) :
    (6 : ZMod P)^(P / 12) = (jacobiSym 6 n : ZMod P) := by
  have : Fact P.Prime := ⟨hp⟩
  have h3 := avoid_three hn (hP ▸ hp)
  have hm := twelve_unit ho h3
  have h24 : P % 24 = 1 := hP.symm ▸ candidate_mod hn ho h3
  have h6 : (6 : ZMod P) ≠ 0 := by
    have hbig : n ≤ n^6 := by simpa using
      (pow_le_pow_right' (by omega : 1 ≤ n) (by decide : 1 ≤ 6))
    have hlt : 6 < P := hP.symm ▸ lt_of_lt_of_le (show 6 < n^6 by omega) (Nat.le_add_right _ _)
    have hd : ¬ P ∣ 6 := Nat.not_dvd_of_pos_of_lt (by decide) hlt
    simpa using (mt (ZMod.natCast_eq_zero_iff 6 P).mp hd)
  let d := P / 12
  have he : Even d := ⟨P / 24, by dsimp [d]; omega⟩
  have hχ : ((jacobiSym 6 n : ℤ) : ZMod P) = (6 : ZMod P)^(n*d) := by
    rw [← symbol_at_index ho hP (by omega), ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.eq_pow, Int.cast_natCast, show P / 2 = 6 * d by dsimp [d]; omega,
      pow_mul, sixth_relation hP, he.neg_pow, pow_mul]
  have hχn : jacobiSym 6 n ^ n = jacobiSym 6 n := by
    rcases jacobiSym.trichotomy 6 n with h | h | h
    · rw [h, zero_pow ho.pos.ne']
    · rw [h, one_pow]
    · rw [h, ho.neg_one_pow]
  have hmul : n * d * n = (P - 1) * (2 * (n^2 / 24)) + d := by
    have hnd : n^2 = 24 * (n^2 / 24) + 1 := by omega
    rw [show P - 1 = 12*d by dsimp [d]; omega, show n*d*n = n^2*d by ring]
    conv_lhs => rw [hnd]
    ring
  have hc := congrArg (fun a : ZMod P => a^n) hχ
  rw [← Int.cast_pow, hχn, ← pow_mul, hmul, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one h6,
    one_pow, one_mul] at hc
  exact hc.symm

private lemma candidate_mod_seven {n P : ℕ} (ho : Odd n) (hd : 7 ∣ n)
    (hP : P = n^6 + 6^n) : P % 7 = 6 := by
  have h7 : P ≡ 6 [MOD 7] := by
    have h₀ : n^6 ≡ 0 [MOD 7] := (dvd_trans hd (dvd_pow_self _ (by decide : 6 ≠ 0))).modEq_zero_nat
    obtain ⟨k, hk⟩ := ho
    have h₆ : 6^n ≡ 6 [MOD 7] := by
      rw [hk, pow_succ, pow_mul]
      simpa only [one_pow, one_mul] using
        ((show 6^2 ≡ 1 [MOD 7] by decide).pow k).mul_right 6
    rw [hP]
    exact (h₀.add h₆)
  exact h7

private lemma seventh_symbol {n P : ℕ} (ho : Odd n) (hd : 7 ∣ n)
    (hP : P = n^6 + 6^n) (hp4 : P % 4 = 1) : jacobiSym 7 P = -1 := by
  have h7 := candidate_mod_seven ho hd hP
  change jacobiSym ((7 : ℕ) : ℤ) P = -1
  have hmod : (P : ℤ) % 7 = 6 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) hp4,
    jacobiSym.mod_left]
  norm_num [hmod]

private lemma seven_test {n P : ℕ} (hn : 301 < n) (ho : Odd n) (hd : 7 ∣ n)
    (hP : P = n^6 + 6^n) (hp : P.Prime) : (7 : ZMod P)^(P/2) = -1 := by
  have : Fact P.Prime := ⟨hp⟩
  have h24 : P % 24 = 1 := hP.symm ▸ candidate_mod hn ho (avoid_three hn (hP ▸ hp))
  have hh := legendreSym.eq_pow P 7
  rw [jacobiSym.legendreSym.to_jacobiSym, seventh_symbol ho hd hP (by omega)] at hh
  simpa using hh.symm

private lemma signs {n : ℕ} (ho : Odd n) (h3 : ¬ 3 ∣ n) :
    ((n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 19 ∨ n % 24 = 23) ∧ jacobiSym 6 n = 1) ∨
    ((n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17) ∧ jacobiSym 6 n = -1) := by
  have h₂ := Nat.odd_iff.mp ho
  rw [jacobiSym.mod_right 6 ho]
  change _ ∧ jacobiSym 6 (n % 24) = 1 ∨ _ ∧ jacobiSym 6 (n % 24) = -1
  have h : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨
      n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

private lemma forced_collision {n P : ℕ} (hn : 301 < n) (ho : Odd n) (hd : 7 ∣ n)
    (hP : P = n^6 + 6^n) (hp : P.Prime) :
    let x := (6 : ZMod P)^(P / 24)
    let y := (7 : ZMod P)^(P / 4)
    y^2 = -1 ∧
      (((n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 19 ∨ n % 24 = 23) ∧ (x = 1 ∨ x = -1)) ∨
       ((n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17) ∧ (x = y ∨ x = -y))) := by
  have : Fact P.Prime := ⟨hp⟩
  have h₃ := avoid_three hn (hP ▸ hp)
  have h24 : P % 24 = 1 := hP.symm ▸ candidate_mod hn ho h₃
  have hx := twelfth_power_test hn ho hP hp
  have hy := seven_test hn ho hd hP hp
  rw [show P / 12 = P / 24 * 2 by omega, pow_mul] at hx
  rw [show P / 2 = P / 4 * 2 by omega, pow_mul] at hy
  refine ⟨hy, ?_⟩
  rcases signs ho h₃ with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · rw [hs, Int.cast_one] at hx
    exact Or.inl ⟨hr, sq_eq_one_iff.mp hx⟩
  · rw [hs, Int.cast_neg, Int.cast_one] at hx
    exact Or.inr ⟨hr, sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm)⟩

/-- A fourth root of -1 modulo any prime divisor yields order eight. -/
private lemma restrict_factor {P q : ℕ} (h24 : P % 24 = 1)
    (hy : ((7 : ZMod P)^(P / 4))^2 = -1)
    (hq : q.Prime) (hd : q ∣ P) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h₂ : q ≠ 2 := by rintro rfl; omega
  have h₁ : (-1 : ZMod q) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two (by rwa [ringChar.eq (ZMod q) q])
  let t := (7 : ZMod q)^(P / 8)
  have ht : t^4 = -1 := by
    have hz := congrArg (ZMod.castHom hd (ZMod q)) hy
    rw [show P / 4 = P / 8 * 2 by omega, pow_mul] at hz
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
    simpa only [t, map_pow, map_ofNat, map_neg, map_one] using hz
  have hz : t ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at ht
    exact neg_ne_zero.mpr one_ne_zero ht.symm
  have hord : orderOf t = 2^(2+1) := by
    refine orderOf_eq_prime_pow ?_ ?_
    · exact fun h => h₁ (ht.symm.trans h)
    · rw [show 2^(2+1) = 4*2 by decide, pow_mul, ht]
      norm_num
  have hm := ZMod.orderOf_dvd_card_sub_one hz
  rw [hord] at hm
  have := hq.two_le
  omega

private lemma factor_mod_24 {n P q : ℕ} (ho : Odd n)
    (hP : P = n^6 + 6^n) (hq : q.Prime) (hd : q ∣ P) (h8 : q % 8 = 1) :
    q % 24 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq₂ := hq.two_le
  have h₆ : ((-6 : ℤ) : ZMod q) ≠ 0 := by
    have h6 : ¬q ∣ 6 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using (mt (ZMod.natCast_eq_zero_iff 6 q).mp h6)
  have heq : (((-6 : ℤ) : ZMod q)^n) = (n : ZMod q)^6 := by
    have h := (ZMod.natCast_eq_zero_iff P q).mpr hd
    rw [hP] at h
    push_cast at h ⊢
    rw [ho.neg_pow, eq_comm]
    exact eq_neg_of_add_eq_zero_left h
  have hl : legendreSym q (-6) = 1 := by
    have he : (legendreSym q (-6))^n = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.pow_left,
          ← jacobiSym.legendreSym.to_jacobiSym]
      apply (legendreSym.eq_one_iff q (by rw [Int.cast_pow]; exact pow_ne_zero n h₆)).mpr
      rw [Int.cast_pow, heq]
      exact ⟨(n : ZMod q)^3, by ring⟩
    rw [jacobiSym.legendreSym.to_jacobiSym] at he ⊢
    rcases jacobiSym.trichotomy (-6) q with h | h | h
    · rw [h, zero_pow ho.pos.ne'] at he
      contradiction
    · exact h
    · rw [h, ho.neg_one_pow] at he
      norm_num at he
  rw [show (-6 : ℤ) = -1 * 2 * 3 by decide, legendreSym.mul, legendreSym.mul,
    legendreSym.at_neg_one (by omega), legendreSym.at_two (by omega),
    ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight,
    jacobiSym.legendreSym.to_jacobiSym] at hl
  have h3 : jacobiSym 3 q = 1 := by
    simpa [show q % 2 ≠ 0 by omega, show q % 4 = 1 by omega, h8] using hl
  change jacobiSym ((3 : ℕ) : ℤ) q = 1 at h3
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (by omega),
    jacobiSym.mod_left] at h3
  have hm : (q : ℤ) % 3 = 1 := by
    by_contra h
    have hr : (q : ℤ) % 3 = 0 ∨ (q : ℤ) % 3 = 2 := by omega
    rcases hr with h' | h' <;> norm_num [h'] at h3
  omega

/-- The two power equalities strongly constrain every prime divisor, even without
assuming primality of P. The quarter power of 7 yields an element of order 8.
Then -6 is a square, so reciprocity forces q to be 1 modulo 3 as well.
The fourth power of x has exponent coprime to 7. -/
private lemma local_conditions {n P : ℕ} (ho : Odd n) (hd : 7 ∣ n)
    (hP : P = n^6 + 6^n) (h24 : P % 24 = 1)
    (hy : ((7 : ZMod P)^(P / 4))^2 = -1)
    (hx : ((6 : ZMod P)^(P / 24))^4 = 1) :
    ∀ q : ℕ, q.Prime → q ∣ P → q % 24 = 1 ∧ ¬ 7 ∣ orderOf (6 : ZMod q) := by
  intro q hq h
  refine ⟨factor_mod_24 ho hP hq h (restrict_factor h24 hy hq h), ?_⟩
  have hm := congrArg (ZMod.castHom h (ZMod q)) hx
  simp only [map_pow, map_ofNat, map_one, ← pow_mul] at hm
  intro h7
  have hdiv : 7 ∣ P / 24 * 4 := h7.trans (orderOf_dvd_of_pow_eq_one hm)
  have hmod := candidate_mod_seven ho hd hP
  omega

/-- Read the exponent from the most significant octal digit, reducing after each digit. -/
private lemma octal_eval (m e k : ℕ) (hk : e < 8^k) :
    ((Nat.rec (motive := fun _ => ℕ) 1 (fun i r =>
        (r^8 * 6^(e / 8^(k - (i+1)) % 8)) % m) k : ℕ) : ZMod m) = (6 : ZMod m)^e := by
  suffices H : ∀ j ≤ k, ((Nat.rec (motive := fun _ => ℕ) 1 (fun i r =>
        (r^8 * 6^(e / 8^(k - (i+1)) % 8)) % m) j : ℕ) : ZMod m) =
          (6 : ZMod m)^(e / 8^(k-j)) by
    simpa using H k le_rfl
  intro j
  induction j with
  | zero => intro _; simp [Nat.div_eq_of_lt hk]
  | succ i ih =>
    intro hi
    dsimp only
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ih (by omega), ← pow_mul, ← pow_add]
    congr 1
    rw [show k - i = k - (i+1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private lemma reject_by_octal (n : ℕ) (hn : 301 < n) (ho : Odd n)
    (hf : let P := n^6 + 6^n
          let e := P / 12
          let v := Nat.rec (motive := fun _ => ℕ) 1 (fun i r =>
            (r^8 * 6^(e / 8^(n - (i+1)) % 8)) % P) n
          e < 8^n ∧ v^2 % P ≠ 1) : ¬ (n^6 + 6^n).Prime := by
  intro hp
  let P := n^6 + 6^n
  have hp' : P.Prime := hp
  have : Fact (1 < P) := ⟨hp'.one_lt⟩
  have hχ := twelfth_power_test hn ho (show P = n^6 + 6^n from rfl) hp'
  have hleg : ((jacobiSym 6 n : ℤ) : ZMod P)^2 = 1 := by
    have h₃ := avoid_three hn hp
    have hc : Nat.Coprime 6 n := Nat.Coprime.mul_left (Nat.coprime_two_left.mpr ho)
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h₃)
    have hgc : (6 : ℤ).gcd n = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
    rw [← Int.cast_pow, jacobiSym.sq_one hgc, Int.cast_one]
  have htest := (octal_eval P (P / 12) n hf.1).trans hχ
  apply hf.2
  rw [← ZMod.val_natCast, Nat.cast_pow, htest, hleg, ZMod.val_one]

-- Of the 335 indices in this progression, 297 share a factor with B.
-- The other 38 violate the square of the twelfth-power identity.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private lemma below_5001 {n : ℕ} (hn : 301 < n) (ho : Odd n) (hd : 7 ∣ n) (hl : n < 5001) :
    ¬ (n^6 + 6^n).Prime := by
  let B : ℕ := 3*5*11*29*53*59*83*101*107*149*173*179*197*241*251*269*347*419*439*
    587*607*677*727*751*1033*1091*1229*1297*1399*2027*2161*2237*2333*3347*4931*5569*5689*5737*8929*
    13999*14431*18869*21341*29209*30941*38261*44987*47339*59929*71887*73327*75703*84011
  have h : ∀ m ∈ List.range' 315 335 14,
          let P := m^6 + 6^m
          let e := P / 12
          let v := Nat.rec (motive := fun _ => ℕ) 1 (fun i r =>
            (r^8 * 6^(e / 8^(m - (i+1)) % 8)) % P) m
          P.gcd B ≠ 1 ∨ (e < 8^m ∧ v^2 % P ≠ 1) := by
    unfold B
    decide +kernel
  have hn' : n ∈ List.range' 315 335 14 := by
    rw [List.mem_range']
    have := Nat.odd_iff.mp ho
    exact ⟨n / 14 - 22, by omega, by omega⟩
  rcases h n hn' with hg | hv
  · intro hp
    have hb : B < 6^n := lt_of_lt_of_le (by decide +kernel : B < 6^300)
      (pow_le_pow_right' (by decide) (by omega))
    have hf : B < n^6 + 6^n := lt_of_lt_of_le hb (Nat.le_add_left _ _)
    exact hg (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hf)).gcd_eq_one
  · exact reject_by_octal n hn ho hv

/-- Positive Jacobi sign. Exclude a simultaneous square root of -1 from 7
and a return to 1 or -1 from 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → 7 ∣ n →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
    (n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 19 ∨ n % 24 = 23) →
    let P := n^6 + 6^n
    let x := (6 : ZMod P)^(P / 24)
    let y := (7 : ZMod P)^(P / 4)
    (∀ q : ℕ, q.Prime → q ∣ P → q % 24 = 1 ∧ ¬ 7 ∣ orderOf (6 : ZMod q)) →
    y^2 ≠ -1 ∨ (x ≠ 1 ∧ x ≠ -1)

/-- Negative Jacobi sign. Exclude a common square root of -1 up to sign. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → 7 ∣ n →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
    (n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17) →
    let P := n^6 + 6^n
    let x := (6 : ZMod P)^(P / 24)
    let y := (7 : ZMod P)^(P / 4)
    (∀ q : ℕ, q.Prime → q ∣ P → q % 24 = 1 ∧ ¬ 7 ∣ orderOf (6 : ZMod q)) →
    y^2 ≠ -1 ∨ (x ≠ y ∧ x ≠ -y)

theorem main : H1 → H2 → OMA.R_mo_490792_R3_H2_R1.H2 := by
  intro h₁ h₂ n hn ho hd
  by_cases hsmall : n < 5001
  · exact below_5001 hn ho hd hsmall
  intro hp
  have h5 := avoid_five hn hp
  have h24 := candidate_mod hn ho (avoid_three hn hp)
  obtain ⟨hy, h⟩ := forced_collision hn ho hd rfl hp
  have hx : ((6 : ZMod (n^6+6^n))^((n^6+6^n) / 24))^4 = 1 := by
    rw [pow_mul (6 ^ ((n^6+6^n) / 24) : ZMod (n^6+6^n)) 2 2]
    rcases h with ⟨_, he⟩ | ⟨_, he⟩
    · rcases he with he | he <;> rw [he] <;> norm_num
    · rcases he with he | he
      · rw [he, hy]; norm_num
      · rw [he, neg_sq, hy]; norm_num
  have hq := local_conditions ho hd rfl h24 hy hx
  rcases h with ⟨hr, he⟩ | ⟨hr, he⟩
  · have ht := (h₁ n (by omega) hd h5 hr hq).resolve_left (not_not.mpr hy)
    exact he.elim ht.1 ht.2
  · have ht := (h₂ n (by omega) hd h5 hr hq).resolve_left (not_not.mpr hy)
    exact he.elim ht.1 ht.2

end OMA.R_mo_490792_R3_H2_R1_H2_R1
