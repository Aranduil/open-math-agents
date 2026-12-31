import OMAReductions.R_oeis_a274721_R1_H2_R1_H1_R1_H1_R1

/-!
For the 17-adic branch of OEIS A274721, hypothesis H2 of the bisection at D = 150:
no minimal negative Pell solution for squarefree 150 < D <= 300 with 17 not dividing D
can have 17^7 dividing v.

Each D in [151, 300] is closed by one of six verified finite certificates:
- non-squarefree witness k > 1 with k^2 | D;
- divisibility 17 | D;
- divisor d = 3 (mod 4) of D (impossible since u^2 + 1 = D v^2 has no prime factor 3 mod 4);
- an explicit negative Pell solution (a, b) with b < 17^7 (contradicting minimality of u);
- for D = 277, an explicit negative Pell solution with b < 2 * 17^7 forcing v = 17^7,
  contradicted modulo 5;
- for D in {178, 194, 205}, a small positive Pell unit (x, y) with x < 17^14, contradicting
  minimality of u via Pell descent.

The descent lemma is adapted from sibling proof proofs/oeis-a274721.R1.H2.R1.H1.R1.H1.R1.H1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9785ad0799fa9a5fff645c9edbf059e16f324d6/proofs/oeis-a274721.R1.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-/

namespace PellBoundH2

private inductive Cert
  | sq (k : ℕ)
  | dvd17
  | mod3 (d : ℕ)
  | negSmall (a b : ℕ)
  | negExact (a b : ℕ)
  | posUnit (x y : ℕ)

private def certs : List Cert :=
  [
    .mod3 151, .sq 2, .sq 3, .mod3 7, .mod3 31,
    .sq 2, .negSmall 4832118 385645, .mod3 79, .mod3 3, .sq 2,
    .mod3 7, .sq 3, .mod3 163, .sq 2, .mod3 3,
    .mod3 83, .mod3 167, .sq 2, .sq 13, .dvd17,
    .sq 3, .sq 2, .negSmall 1118 85, .mod3 3, .sq 5,
    .sq 2, .mod3 3, .posUnit 1601 120, .mod3 179, .sq 2,
    .negSmall 1111225770 82596761, .mod3 7, .mod3 3, .sq 2, .negSmall 68 5,
    .mod3 3, .dvd17, .sq 2, .sq 3, .mod3 19,
    .mod3 191, .sq 2, .negSmall 1764132 126985, .posUnit 195 14, .mod3 3,
    .sq 2, .negSmall 14 1, .sq 3, .mod3 199, .sq 2,
    .mod3 3, .negSmall 3141 221, .mod3 7, .sq 2, .posUnit 39689 2772,
    .mod3 103, .sq 3, .sq 2, .mod3 11, .mod3 3,
    .mod3 211, .sq 2, .mod3 3, .mod3 107, .mod3 43,
    .sq 2, .mod3 7, .negSmall 251 17, .mod3 3, .sq 2,
    .dvd17, .mod3 3, .mod3 223, .sq 2, .sq 3,
    .negSmall 15 1, .mod3 227, .sq 2, .negSmall 1710 113, .mod3 23,
    .mod3 3, .sq 2, .negSmall 23156 1517, .sq 3, .mod3 47,
    .sq 2, .mod3 3, .dvd17, .mod3 239, .sq 2,
    .negSmall 71011068 4574225, .sq 11, .sq 3, .sq 2, .sq 7,
    .mod3 3, .mod3 19, .sq 2, .mod3 3, .sq 5,
    .mod3 251, .sq 2, .mod3 11, .mod3 127, .dvd17,
    .sq 2, .negSmall 16 1, .mod3 3, .mod3 7, .sq 2,
    .sq 3, .mod3 131, .mod3 263, .sq 2, .negSmall 6072 373,
    .mod3 7, .mod3 3, .sq 2, .negSmall 82 5, .sq 3,
    .mod3 271, .sq 2, .mod3 3, .negSmall 1407 85, .sq 5,
    .sq 2, .negExact 8920484118 535979945, .mod3 139, .sq 3, .sq 2,
    .negSmall 1063532 63445, .mod3 3, .mod3 283, .sq 2, .mod3 3,
    .mod3 11, .mod3 7, .sq 2, .sq 17, .negSmall 17 1,
    .mod3 3, .sq 2, .negSmall 2482 145, .sq 7, .mod3 59,
    .sq 2, .sq 3, .negSmall 409557 23725, .mod3 23, .sq 2
  ]

private def validBool (D : ℕ) : Cert → Bool
  | .sq k => decide (1 < k) && decide (D % (k * k) = 0)
  | .dvd17 => decide (D % 17 = 0)
  | .mod3 d => decide (d % 4 = 3) && decide (D % d = 0)
  | .negSmall a b => decide (0 < a) && decide (a ^ 2 + 1 = D * b ^ 2) && decide (b < 17 ^ 7)
  | .negExact a b =>
      decide (0 < a) && decide (a ^ 2 + 1 = D * b ^ 2) &&
      decide (b < 2 * 17 ^ 7) && decide ((D * (17 ^ 7) ^ 2) % 5 = 3)
  | .posUnit x y => decide (1 < x) && decide (x < 17 ^ 14) && decide (x ^ 2 = D * y ^ 2 + 1)

private lemma all_certs_valid :
    ∀ i : Fin 150, validBool (151 + i.val) (certs.getD i.val .dvd17) = true := by
  decide +kernel

private lemma exists_prime_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ d := by
  have hd0 : d ≠ 0 := by omega
  have hprod : d.primeFactorsList.prod = d := Nat.prod_primeFactorsList hd0
  suffices h : ∃ p ∈ d.primeFactorsList, p % 4 = 3 by
    obtain ⟨p, hp, hpm⟩ := h
    exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, hpm, Nat.dvd_of_mem_primeFactorsList hp⟩
  by_contra hno
  push Not at hno
  have hall : ∀ p ∈ d.primeFactorsList, p % 4 = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactorsList hp
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
    have hodd : p % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | hodd
      · exact (hne2 rfl).elim
      · exact hodd
    have hne3 : p % 4 ≠ 3 := hno p hp
    omega
  have hmod1 : ∀ l : List ℕ, (∀ p ∈ l, p % 4 = 1) → l.prod % 4 = 1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      rw [List.prod_cons, Nat.mul_mod, hx x (List.mem_cons_self ..),
        ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
  have := hmod1 d.primeFactorsList hall
  rw [hprod] at this
  omega

private lemma no_dvd_mod_four_eq_three {d u : ℕ} (hd : d % 4 = 3) (h : d ∣ u ^ 2 + 1) : False := by
  obtain ⟨p, hp, hpm, hpd⟩ := exists_prime_mod_four_eq_three hd
  have hp_dvd : p ∣ u ^ 2 + 1 := dvd_trans hpd h
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((u ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
  have hsq : (u : ZMod p) ^ 2 = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(u : ZMod p), by rw [← sq, hsq]⟩
  exact hne3 hpm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9785ad0799fa9a5fff645c9edbf059e16f324d6/proofs/oeis-a274721.R1.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Multiply u + v√D by x - y√D. Both signs of the new coordinate are allowed.
private lemma descent {D u v x y : ℤ} (hd : 1 < D) (hu : 0 < u)
    (hn : u ^ 2 + 1 = D * v ^ 2) (hx : 1 < x) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hp : x ^ 2 = D * y ^ 2 + 1) (hlt : x < 2 * u ^ 2 + 1) :
    ∃ a b : ℤ, 0 < |a| ∧ |a| < u ∧ a ^ 2 + 1 = D * b ^ 2 := by
  have norm : (x * u - D * y * v) ^ 2 + 1 = D * (x * v - y * u) ^ 2 := by
    linear_combination (x ^ 2 - D * y ^ 2) * hn - hp
  have prod : (D * y * v) ^ 2 = (x ^ 2 - 1) * (u ^ 2 + 1) := by
    rw [hn, hp]
    ring
  have lo : ((x - 1) * u) ^ 2 < (D * y * v) ^ 2 := by
    rw [prod]
    nlinarith only [mul_pos (show 0 < x - 1 by omega) (show 0 < 2 * u ^ 2 + x + 1 by positivity)]
  have hi : (D * y * v) ^ 2 < ((x + 1) * u) ^ 2 := by
    rw [prod]
    nlinarith only [mul_pos (show 0 < x + 1 by omega) (sub_pos.mpr hlt)]
  have low : (x - 1) * u < D * y * v := by
    by_contra! h
    exact (not_le.mpr lo) (pow_le_pow_left₀ (by positivity) h 2)
  have high : D * y * v < (x + 1) * u := by
    by_contra! h
    exact (not_le.mpr hi) (pow_le_pow_left₀ (by positivity) h 2)
  refine ⟨_, _, abs_pos.mpr ?_, abs_lt.mpr ⟨by linarith only [high], by linarith only [low]⟩, norm⟩
  intro he
  rw [he, zero_pow (by decide), zero_add] at norm
  have hb : (x * v - y * u) ^ 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at norm
    contradiction
  have hpos : 1 ≤ (x * v - y * u) ^ 2 := by have := sq_nonneg (x * v - y * u); omega
  nlinarith

private lemma sq_add_one_mod_five_ne_three (u : ℕ) : (u ^ 2 + 1) % 5 ≠ 3 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hlt : u % 5 < 5 := Nat.mod_lt u (by decide)
  rcases (by omega : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4) with
    h | h | h | h | h <;> simp [h]

private lemma le_of_neg_pell {D u v a b : ℕ} (hd : 0 < D)
    (hn : u ^ 2 + 1 = D * v ^ 2) (hab : a ^ 2 + 1 = D * b ^ 2) (hle : u ≤ a) : v ≤ b := by
  have hu2 : u ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
  have hDv : D * v ^ 2 ≤ D * b ^ 2 := by omega
  have hv2 : v ^ 2 ≤ b ^ 2 := Nat.le_of_mul_le_mul_left hDv hd
  by_contra! h
  have hlt : b ^ 2 < v ^ 2 := Nat.pow_lt_pow_left h (by decide)
  omega

end PellBoundH2

theorem OMA.solution : OMA.R_oeis_a274721_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro D u v hlo hhi hsqf hd1 hn17 hu hn hmin h hh hdiv
  exfalso
  have hv_pos : 0 < v := by
    by_contra! hv0
    rw [show v = 0 by omega] at hn
    simp at hn
  have hv_dvd : 17 ^ 7 ∣ v := dvd_trans (pow_dvd_pow 17 hh) hdiv
  have hv_ge : 17 ^ 7 ≤ v := Nat.le_of_dvd hv_pos hv_dvd
  have hidx : D - 151 < 150 := by omega
  have hval := PellBoundH2.all_certs_valid ⟨D - 151, hidx⟩
  have hDeq : 151 + (D - 151) = D := by omega
  rw [hDeq] at hval
  generalize PellBoundH2.certs.getD (D - 151) .dvd17 = c at hval
  cases c with
  | sq k =>
    simp only [PellBoundH2.validBool, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨hk, hmod⟩ := hval
    have hi : IsUnit k := hsqf k (Nat.dvd_of_mod_eq_zero hmod)
    rw [Nat.isUnit_iff] at hi
    omega
  | dvd17 =>
    simp only [PellBoundH2.validBool, decide_eq_true_eq] at hval
    exact hn17 (Nat.dvd_of_mod_eq_zero hval)
  | mod3 d =>
    simp only [PellBoundH2.validBool, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨hdm, hmod⟩ := hval
    have hdD : d ∣ D := Nat.dvd_of_mod_eq_zero hmod
    have hdu : d ∣ u ^ 2 + 1 := by
      rw [hn]
      exact dvd_mul_of_dvd_left hdD (v ^ 2)
    exact PellBoundH2.no_dvd_mod_four_eq_three hdm hdu
  | negSmall a b =>
    simp only [PellBoundH2.validBool, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨ha, hab⟩, hb⟩ := hval
    have hle : u ≤ a := hmin a b ha hab
    have hv_le : v ≤ b := PellBoundH2.le_of_neg_pell (Nat.lt_trans Nat.zero_lt_one hd1) hn hab hle
    exact not_lt.mpr (le_trans hv_ge hv_le) hb
  | negExact a b =>
    simp only [PellBoundH2.validBool, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨ha, hab⟩, hb⟩, hmod5⟩ := hval
    have hle : u ≤ a := hmin a b ha hab
    have hv_le : v ≤ b := PellBoundH2.le_of_neg_pell (Nat.lt_trans Nat.zero_lt_one hd1) hn hab hle
    obtain ⟨q, hq⟩ := hv_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq; exact (Nat.ne_of_gt hv_pos hq).elim
      · exact hqp
    have hq_lt : q < 2 := by
      by_contra! hq2
      have h2 : 2 * 17 ^ 7 ≤ v := by
        rw [hq, mul_comm]
        exact Nat.mul_le_mul_left (17 ^ 7) hq2
      exact not_lt.mpr (le_trans h2 hv_le) hb
    have hq1 : q = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_lt) hq_pos
    rw [hq1, mul_one] at hq
    rw [hq] at hn
    have h3 : (u ^ 2 + 1) % 5 = 3 := by rw [hn]; exact hmod5
    exact PellBoundH2.sq_add_one_mod_five_ne_three u h3
  | posUnit x y =>
    simp only [PellBoundH2.validBool, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨hx, hxlt⟩, hxy⟩ := hval
    have hsq : 17 ^ 14 ≤ v ^ 2 := by
      rw [show 14 = 7 * 2 by rfl, pow_mul]
      exact Nat.pow_le_pow_left hv_ge 2
    have hlt : x < 2 * u ^ 2 + 1 := by
      have := Nat.mul_le_mul_right (v ^ 2) (show 1 ≤ D by omega)
      nlinarith
    have hn' : (u : ℤ) ^ 2 + 1 = D * (v : ℤ) ^ 2 := by exact_mod_cast hn
    have hp' : (x : ℤ) ^ 2 = D * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hxy
    obtain ⟨a, b, ha, hsml, he⟩ := PellBoundH2.descent (D := D) (u := u) (v := v) (x := x) (y := y)
      (by exact_mod_cast hd1) (by exact_mod_cast hu) hn' (by exact_mod_cast hx)
      (Int.natCast_nonneg y) (Int.natCast_nonneg v) hp' (by exact_mod_cast hlt)
    have hnat : a.natAbs ^ 2 + 1 = D * b.natAbs ^ 2 := by
      zify
      simpa only [Int.natCast_natAbs, sq_abs] using he
    rw [← Int.natCast_natAbs] at ha hsml
    have ha' : 0 < a.natAbs := by exact_mod_cast ha
    have hsml' : a.natAbs < u := by exact_mod_cast hsml
    exact (not_lt.mpr (hmin _ _ ha' hnat) hsml').elim
