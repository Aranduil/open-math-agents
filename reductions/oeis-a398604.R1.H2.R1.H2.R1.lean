import OMAReductions.R_oeis_a398604_R1_H2_R1

-- Reduction oeis-a398604.R1.H2.R1.H2.R1 of step oeis-a398604.R1.H2.R1.H2
-- Credit: @thatoneguy006

namespace OMA.R_oeis_a398604_R1_H2_R1_H2_R1

open OMA.S_oeis_a398604

-- Parent bounded window by @sunidhiashtekar. See also Pfoertner's
-- https://oeis.org/A093365/a093365.cpp.txt for the forced step modulus.
-- The finite sieves below ask only for necessary residue checks. No
-- representation search and no primality tests above 1222 are needed
-- for the window terms. The surviving triples are handled below.

/-- A prime dividing the step removes one or both of the two congruences. -/
def H1 : Prop :=
  ∀ t q j : ℕ, 1 ≤ t → t ≤ 223606 → 1 ≤ q → q ≤ 76973 → j < 38 →
    t.Coprime (17556*q) → (∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p) →
    37*(17556*q) ≤ t^2 + j*(17556*q) → t^2 + j*(17556*q) ≤ 50000000000 →
    (23 ∣ q ∨ 31 ∣ q) →
    (¬23 ∣ q → (∃ a : ℕ, 15 ≤ a ∧ a < 23 ∧ a*(17556*q) ≡ t^2 + j*(17556*q) [MOD 529])) →
    (¬31 ∣ q → (∃ b : ℕ, 7 ≤ b ∧ b < 31 ∧ b*(17556*q) ≡ t^2 + j*(17556*q) [MOD 961])) →
    (∀ r : ℕ, r.Prime → r%4 = 3 → 43 ≤ r → r < 1223 → ∀ i < 38,
      r ∣ t^2 + j*(17556*q) - i*(17556*q) →
      r^2 ∣ t^2 + j*(17556*q) - i*(17556*q)) →
    (t = 65081 ∧ q = 4600 ∧ 23 ≤ j ∧ j ≤ 24) ∨
    (t = 122249 ∧ q = 37076 ∧ 16 ≤ j ∧ j ≤ 23) ∨
    (t = 142621 ∧ q = 22103 ∧ 2 ≤ j ∧ j ≤ 2) ∨
    (t = 172841 ∧ q = 36892 ∧ 19 ≤ j ∧ j ≤ 20) ∨
    (t = 177647 ∧ q = 33511 ∧ 4 ≤ j ∧ j ≤ 4)

/-- A prime dividing the marked root fixes the index of its single hit. -/
def H2 : Prop :=
  ∀ t q j : ℕ, 1 ≤ t → t ≤ 223606 → 1 ≤ q → q ≤ 76973 → j < 38 →
    t.Coprime (17556*q) → (∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p) →
    37*(17556*q) ≤ t^2 + j*(17556*q) → t^2 + j*(17556*q) ≤ 50000000000 →
    ¬23 ∣ q → ¬31 ∣ q → (23 ∣ t ∨ 31 ∣ t) →
    (∃ a : ℕ, 15 ≤ a ∧ a < 23 ∧ a*(17556*q) ≡ t^2 + j*(17556*q) [MOD 529]) →
    (∃ b : ℕ, 7 ≤ b ∧ b < 31 ∧ b*(17556*q) ≡ t^2 + j*(17556*q) [MOD 961]) →
    (∀ r : ℕ, r.Prime → r%4 = 3 → 43 ≤ r → r < 1223 → ∀ i < 38,
      r ∣ t^2 + j*(17556*q) - i*(17556*q) →
      r^2 ∣ t^2 + j*(17556*q) - i*(17556*q)) →
    (t = 99107 ∧ q = 29973 ∧ 21 ≤ j ∧ j ≤ 22) ∨
    (t = 124589 ∧ q = 10804 ∧ 19 ≤ j ∧ j ≤ 19) ∨
    (t = 161851 ∧ q = 33183 ∧ 15 ≤ j ∧ j ≤ 15) ∨
    (t = 170407 ∧ q = 1091 ∧ 16 ≤ j ∧ j ≤ 16) ∨
    (t = 174809 ∧ q = 20422 ∧ 10 ≤ j ∧ j ≤ 11)

/-- In the remaining search neither hit equals j. For fixed t,j and hit
indices the two congruences determine q modulo 529*961, above its cap. -/
def H3 : Prop :=
  ∀ t q j : ℕ, 1 ≤ t → t ≤ 223606 → 1 ≤ q → q ≤ 76973 → j < 38 →
    t.Coprime (17556*q) → (∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p) →
    37*(17556*q) ≤ t^2 + j*(17556*q) → t^2 + j*(17556*q) ≤ 50000000000 →
    ¬23 ∣ q → ¬31 ∣ q → ¬23 ∣ t → ¬31 ∣ t →
    (∃ a : ℕ, 15 ≤ a ∧ a < 23 ∧ a*(17556*q) ≡ t^2 + j*(17556*q) [MOD 529]) →
    (∃ b : ℕ, 7 ≤ b ∧ b < 31 ∧ b*(17556*q) ≡ t^2 + j*(17556*q) [MOD 961]) →
    (∀ r : ℕ, r.Prime → r%4 = 3 → 43 ≤ r → r < 1223 → ∀ i < 38,
      r ∣ t^2 + j*(17556*q) - i*(17556*q) →
      r^2 ∣ t^2 + j*(17556*q) - i*(17556*q)) →
    False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a398604.R1.lean
-- Credit: @i-qedaudit, following @NOELOO6 for prime-square representation
-- and @Deldor14 for the forced inert-prime divisors.
lemma prime_not_square {p : ℕ} (hp : p.Prime) (b : ℕ) : b^2 ≠ p := by
  intro h
  have hd : b ∣ p := ⟨b, by simpa [pow_two] using h.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with e | e
  · subst b
    have one : p = 1 := by simpa using h.symm
    exact hp.ne_one one
  · subst b
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]

lemma good_prime_square {p t : ℕ} (hp : p.Prime) (hr : p%4=1)
    (ht : t ≠ 0) (hd : p ∣ t) : SumTwoPosSq (t^2) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ordered (a b : ℕ) (hab : b ≤ a) (hs : a^2+b^2=p) : SumTwoPosSq (t^2) := by
    have hb : 0 < b := by
      by_contra! z
      have e : b=0 := by omega
      exact prime_not_square hp a (by simpa [e] using hs)
    have hne : b ≠ a := by
      rintro rfl
      omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨s,rfl⟩ := hd
    have hc : 0 < c := by omega
    have hpos : 0 < s := by contrapose! ht; simp [show s=0 by omega]
    refine ⟨s*((2*b+c)*c), s*(2*(b+c)*b), by positivity, by positivity, ?_⟩
    rw [← hs]
    ring
  rcases le_total y x with hle | hle
  · exact ordered x y hle h
  · exact ordered y x hle (by simpa [Nat.add_comm] using h)

lemma inert_sq {r a : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (h : SumTwoSq a) (hd : r ∣ a) : r^2 ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨x,y,hxy⟩ := h
  have he := (Nat.eq_sq_add_sq_iff.mp ⟨x,y,hxy⟩) r
    (Nat.mem_primeFactors.mpr ⟨hr,hd,ha⟩) h₃
  rw [← Nat.factorization_def a hr] at he
  have h₁ := (hr.dvd_iff_one_le_factorization ha).mp hd
  apply (hr.pow_dvd_iff_le_factorization ha).mpr
  obtain ⟨k,hk⟩ := he
  omega

/-- An unforced inert prime has exactly one multiple along the progression.
Its index lies in the intersection of the first and last blocks of length r. -/
lemma inert_window {n m d r : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (hlen : r ≤ n) (hstep : ¬ r ∣ d) (hb : d*(n-1) ≤ m)
    (hnorm : ∀ i < n, SumTwoSq (m-d*i)) :
    ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-d*i ∧ ∀ j < n, (r ∣ m-d*j ↔ j=i) := by
  let : Fact r.Prime := ⟨hr⟩
  have hdu : (d : ZMod r) ≠ 0 := fun e => hstep ((ZMod.natCast_eq_zero_iff d r).mp e)
  let z : ZMod r := (m : ZMod r) / (d : ZMod r)
  let i := z.val
  have hir : i < r := ZMod.val_lt z
  have bound (j : ℕ) (hj : j < n) : d*j ≤ m :=
    (Nat.mul_le_mul_left d (show j ≤ n-1 by omega)).trans hb
  have cast_i : (d : ZMod r)*(i : ZMod r) = (m : ZMod r) := by
    change (d : ZMod r)*(z.val : ZMod r) = _
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
  have hdiv (j : ℕ) (hj : j < n) :
      r ∣ m - d*j ↔ (d : ZMod r)*(j : ZMod r) = (m : ZMod r) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (bound _ hj), Nat.cast_mul, sub_eq_zero]
    exact eq_comm
  have hin : i < n := lt_of_lt_of_le hir hlen
  have divi := (hdiv i hin).mpr cast_i
  have sqi := inert_sq hr h₃ (hnorm i hin) divi
  have short : n ≤ i+r := by
    by_contra! h
    have e : m-d*i = (m-d*(i+r))+d*r := by
      have hj := bound (i+r) h
      rw [Nat.mul_add] at hj ⊢
      omega
    have divj : r ∣ m-d*(i+r) := (Nat.dvd_add_iff_left (Nat.dvd_mul_left r d)).mpr (e ▸ divi)
    have sqj := inert_sq hr h₃ (hnorm (i+r) h) divj
    have prod := (Nat.dvd_add_iff_right sqj).mpr (e ▸ sqi)
    rw [pow_two] at prod
    exact hstep ((Nat.mul_dvd_mul_iff_right hr.pos).mp prod)
  refine ⟨i,hir,by omega,sqi,?_⟩
  intro j hj
  refine ⟨fun h => ?_, fun h => h ▸ divi⟩
  have equal := (hdiv j hj).mp h
  have eqcast := mul_left_cancel₀ hdu (equal.trans cast_i.symm)
  have eqmod := (ZMod.natCast_eq_natCast_iff j i r).mp eqcast
  change j%r = i%r at eqmod
  rw [Nat.mod_eq_of_lt hir] at eqmod
  by_cases hjr : j < r
  · simpa [Nat.mod_eq_of_lt hjr] using eqmod
  · have hq : 1 ≤ j/r := (Nat.one_le_div_iff hr.pos).mpr (by omega)
    have hmul := Nat.le_mul_of_pos_right r hq
    have hrec := Nat.mod_add_div j r
    omega



lemma hit {B d : ℕ} (ap : IsAP SumTwoSq 38 B d)
    (r : ℕ) (hr : r.Prime) (hr3 : r%4 = 3) (le : r ≤ 38) (miss : ¬r ∣ d) :
    ∃ a : ℕ, 38-r ≤ a ∧ a < r ∧ a*d ≡ B [MOD r^2] := by
  have hb : d*(38-1) ≤ B := by simpa [Nat.mul_comm] using (ap 37 (by decide)).1
  have norm (i : ℕ) (hi : i < 38) : SumTwoSq (B-d*i) := by
    rw [Nat.mul_comm]
    exact (ap i hi).2
  obtain ⟨a, ha, lo, sq, _⟩ := inert_window hr hr3 le miss hb norm
  refine ⟨a, lo, ha, (Nat.modEq_iff_dvd' (ap a (by omega)).1).mpr ?_⟩
  rwa [Nat.mul_comm a d]

lemma force {B d : ℕ} (ap : IsAP SumTwoSq 38 B d) (r : ℕ)
    (hr : r.Prime) (hr3 : r%4 = 3) (le : r ≤ 19) : r ∣ d := by
  by_contra h
  obtain ⟨a, lo, hi, _⟩ := hit ap r hr hr3 (by omega) h
  omega

lemma scale {B d : ℕ} (ap : IsAP SumTwoSq 38 B d) (four : 4 ∣ d) : 17556 ∣ d := by
  have h12 : 12 ∣ d := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd four
    (force ap 3 (by decide) (by decide) (by decide))
  have h84 : 84 ∣ d := (show Nat.Coprime 12 7 by decide).mul_dvd_of_dvd_of_dvd h12
    (force ap 7 (by decide) (by decide) (by decide))
  have h924 : 924 ∣ d := (show Nat.Coprime 84 11 by decide).mul_dvd_of_dvd_of_dvd h84
    (force ap 11 (by decide) (by decide) (by decide))
  exact (show Nat.Coprime 924 19 by decide).mul_dvd_of_dvd_of_dvd h924
    (force ap 19 (by decide) (by decide) (by decide))

lemma strike {B d : ℕ} (ap : IsAP SumTwoSq 38 B d) (i r : ℕ)
    (hi : i < 38) (hr : r.Prime) (h : r%4 = 3)
    (d1 : r ∣ B-i*d) (d2 : ¬ r^2 ∣ B-i*d) : False :=
  d2 (inert_sq hr h (ap i hi).2 d1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398604_R1_H2_R1.H2 := by
  intro stepCase rootCase other B d cap pos four ap j hj t odd cop marked
  by_contra bad
  have endEq : B = t^2 + j*d := by rw [← marked, Nat.sub_add_cancel (ap j hj).1]
  have last := (ap 37 (by decide)).1
  have tlo : 1 ≤ t := by omega
  have thi : t ≤ 223606 := by
    by_contra! high
    have big := Nat.pow_le_pow_left (show 223607 ≤ t by omega) 2
    norm_num at big
    omega
  have fac : ∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p := by
    intro p pp pt
    have noTwo : ¬2 ∣ t := by omega
    have hodd := pp.eq_two_or_odd.resolve_left (fun e => noTwo (e ▸ pt))
    have ne : p%4 ≠ 1 := fun h => bad (good_prime_square pp h (by omega) pt)
    have mod4 : p%4 = 3 := by omega
    refine ⟨mod4, ?_⟩
    by_contra! le
    exact (pp.coprime_iff_not_dvd.mp (cop.of_dvd_left pt)) (force ap p pp mod4 le)
  obtain ⟨q, eq⟩ := scale ap four
  subst d
  have qlo : 1 ≤ q := by omega
  have qhi : q ≤ 76973 := by omega
  rw [endEq] at ap cap last
  have hit23 : ¬23 ∣ q → (∃ a : ℕ, 15 ≤ a ∧ a < 23 ∧ a*(17556*q) ≡ t^2 + j*(17556*q) [MOD 529]) := by
    intro h
    apply hit ap 23 (by decide) (by decide) (by decide)
    exact fun e => h (((show Nat.Prime 23 by decide).dvd_mul.mp e).resolve_left (by decide))
  have hit31 : ¬31 ∣ q → (∃ b : ℕ, 7 ≤ b ∧ b < 31 ∧ b*(17556*q) ≡ t^2 + j*(17556*q) [MOD 961]) := by
    intro h
    apply hit ap 31 (by decide) (by decide) (by decide)
    exact fun e => h (((show Nat.Prime 31 by decide).dvd_mul.mp e).resolve_left (by decide))
  have filterHits (r : ℕ) (hr : r.Prime) (hr3 : r%4 = 3) (_ : 43 ≤ r) (_ : r < 1223)
      (i : ℕ) (hi : i < 38) := inert_sq hr hr3 (ap i hi).2
  by_cases hq : 23 ∣ q ∨ 31 ∣ q
  · have rem := stepCase t q j tlo thi qlo qhi hj cop fac last cap hq hit23 hit31 filterHits
    rcases rem with ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩
    · interval_cases j
      · exact strike ap 36 1303 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 37 1303 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 32 1283 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 33 1283 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 34 1283 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 35 1283 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 36 1283 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 37 1283 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 1 2351 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 2 2351 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 25 1471 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 31 1259 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 32 1259 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 19 1579 (by decide) (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨q23, q31⟩ := not_or.mp hq
  by_cases ht : 23 ∣ t ∨ 31 ∣ t
  · have rem := rootCase t q j tlo thi qlo qhi hj cop fac last cap q23 q31 ht
      (hit23 q23) (hit31 q31) filterHits
    rcases rem with ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩ | ⟨rfl, rfl, lo, hi⟩
    · interval_cases j
      · exact strike ap 20 2843 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 21 2843 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 25 2111 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 28 1571 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 4 1531 (by decide) (by norm_num) (by decide) (by decide) (by decide)
    · interval_cases j
      · exact strike ap 1 1439 (by decide) (by norm_num) (by decide) (by decide) (by decide)
      · exact strike ap 2 1439 (by decide) (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨t23, t31⟩ := not_or.mp ht
  exact other t q j tlo thi qlo qhi hj cop fac last cap q23 q31 t23 t31
    (hit23 q23) (hit31 q31) filterHits

end OMA.R_oeis_a398604_R1_H2_R1_H2_R1
