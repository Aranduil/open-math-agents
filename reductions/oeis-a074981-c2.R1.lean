import OMAStatements.S_oeis_a074981_c2

-- Reduction oeis-a074981-c2.R1 of A074981: Conjectured list of positive numbers which are not of the form r^i - s^j, where r,s,i,j are integers with r>0, s>0, i>1, j>1.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a074981_c2_R1

-- The first direction uses witnesses. For the other direction, normalize
-- both exponents to primes and order them by exponent, not by power size.
-- The short-interval and upper-root certificates leave x^p > 10^12.
-- The two larger-exponent cases use Legendre's theorem on approximation.
-- The three hypotheses only concern the remaining large values.

-- H1 is the remaining Mordell case. The endpoint singles out the only
-- possible square root. A shared divisor fixes the sign for each possible gap.
def H1 : Prop :=
  ∀ x : ℕ, 10000 < x → x % 4 = 3 →
    let y := Nat.nthRoot 2 (x^3 + 426)
    y % 2 = 1 →
    (x.Coprime y ∨ (x.gcd y = 3 ∧ (y^2 = x^3 + 90 ∨ y^2 = x^3 + 306 ∨ x^3 = y^2 + 378))) →
    Nat.dist (x^3) (y^2) ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ)

-- H2 concerns convergents of a quadratic irrational. For each x the
-- least odd r with x^r ≥ 10^6 is fixed. A denominator times 1 or 3
-- must be a power of x.
def H2 : Prop :=
  ∀ x r a i g : ℕ, 3 ≤ x → x % 4 = 3 → r % 2 = 1 → r ≤ 13 →
    1000000 ≤ x^r → x^(r-2) < 1000000 → 1 ≤ a → 5 ≤ r + 2*a →
    (r + 2*a).Prime → 1000000000000 < x^(r + 2*a) →
    let c := (Real.sqrt ((x : ℝ)^r)).convergent i
    let y := g * c.num.natAbs
    g * c.den = x^a → y % 2 = 1 →
    (g = 1 ∨ (g = 3 ∧ (y^2 = x^(r + 2*a) + 90 ∨ y^2 = x^(r + 2*a) + 306))) →
    Nat.dist (x^(r + 2*a)) (y^2) ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ)

-- H3 concerns convergents of a q-th root. Here the reduced denominator
-- itself must be a power of x, and the radicand only uses the remainder r.
def H3 : Prop :=
  ∀ x q r a i : ℕ, 3 ≤ x → x % 2 = 1 → q.Prime → 3 ≤ q → 0 < r → r < q →
    1 ≤ a → (r + q*a).Prime → 1000000000000 < x^(r + q*a) →
    let c := (((x : ℝ)^r) ^ (q : ℝ)⁻¹).convergent i
    let y := c.num.natAbs
    c.den = x^a → y % 2 = 1 → x % 4 ≠ y % 4 →
    Nat.dist (x^(r + q*a)) (y^q) ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ)

-- First certify the complementary gaps. For odd n and for multiples of four
-- we use differences of squares (as in Don Reble's comment on A074981),
-- treating 1 and 4 separately to keep both bases positive.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma cover {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 426)
    (h : ∀ r s i j : ℕ, 0 < r → 0 < s → 1 < i → 1 < j → r ^ i ≠ s ^ j + n) :
    n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) := by
  by_cases ho : n % 2 = 1
  · exfalso
    by_cases he : n = 1
    · subst n
      exact h 3 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    apply h (n / 2 + 1) (n / 2) 2 2 (by omega) (by omega) (by decide) (by decide)
    nlinarith [show n = 2 * (n / 2) + 1 by omega]
  by_cases hf : n % 4 = 0
  · exfalso
    by_cases he : n = 4
    · subst n
      exact h 2 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    apply h (n / 4 + 1) (n / 4 - 1) 2 2 (by omega) (by omega) (by decide) (by decide)
    have hq : n / 4 + 1 = n / 4 - 1 + 2 := by omega
    rw [hq]
    nlinarith [show n = 4 * (n / 4 - 1) + 4 by omega]
  -- For each 4k+2 we check membership or a tuple (r,s,i,j).
  let ws : List (ℕ × ℕ × ℕ × ℕ) :=
    [(3, 5, 3, 2), (13, 3, 3, 7), (3, 3, 3, 2), (7, 3, 2, 3),
      (3, 1, 3, 3), (83, 19, 2, 3), (37, 11, 2, 3), (17, 3, 2, 5),
      (9, 3, 2, 3), (3, 13, 5, 2), (11, 3, 2, 3), (5, 3, 3, 3),
      (11, 35, 3, 2), (3, 5, 5, 3), (3, 11, 5, 2), (15, 57, 3, 2),
      (173, 31, 2, 3), (13, 3, 2, 3), (195, 2723, 3, 2), (175, 2315, 3, 2),
      (111, 23, 2, 3), (3, 9, 5, 2), (7, 129, 5, 2), (59, 453, 3, 2),
      (7, 13, 3, 2), (23, 7, 2, 3), (39, 11, 2, 3), (3, 7, 5, 2),
      (15, 3, 2, 3), (49, 3, 2, 7), (3, 5, 5, 2), (7, 11, 3, 2),
      (3, 3, 5, 2), (3, 1, 5, 3), (15, 5, 3, 5), (17, 3, 2, 3),
      (39, 9, 3, 5), (25, 7, 2, 3), (23, 3, 2, 5), (7, 7, 3, 2),
      (19, 81, 3, 2), (7, 5, 3, 2), (7, 3, 3, 2), (3, 43, 7, 2),
      (7, 1, 3, 3), (61, 15, 2, 3), (41, 11, 2, 3), (131, 7, 2, 5),
      (27, 139, 3, 2), (85, 19, 2, 3), (11, 31, 3, 2), (25, 3, 2, 5),
      (27, 7, 2, 3), (1107, 107, 2, 3), (21, 3, 2, 3)]
  have cert : ∀ k ∈ List.range 107, 4 * k + 2 ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) ∨
      ∃ w ∈ ws, 0 < w.1 ∧ 0 < w.2.1 ∧ 1 < w.2.2.1 ∧ 1 < w.2.2.2 ∧
        w.1 ^ w.2.2.1 = w.2.1 ^ w.2.2.2 + (4 * k + 2) := by
    decide +kernel
  specialize cert (n / 4) (List.mem_range.mpr (by omega))
  rw [show 4 * (n / 4) + 2 = n by omega] at cert
  rcases cert with hm | ⟨⟨r,s,i,j⟩, _, hr, hs, hi, hj, eq⟩
  · exact hm
  · exact (h r s i j hr hs hi hj eq).elim

-- Flatten a composite exponent, taking 2 when the base is 1.
lemma prime_rep {x i : ℕ} (hx : 0 < x) (hi : 1 < i) :
    ∃ a p : ℕ, 0 < a ∧ p.Prime ∧ (a = 1 → p = 2) ∧ x ^ i = a ^ p := by
  by_cases hx1 : x = 1
  · exact ⟨1, 2, by decide, Nat.prime_two, fun _ => rfl, by simp [hx1]⟩
  obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (ne_of_gt hi)
  have hk : 0 < k := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hi)
  have h : 1 < x ^ k := one_lt_pow₀ (by omega : 1 < x) hk.ne'
  exact ⟨x ^ k, p, by omega, hp, fun hh => by omega, by rw [mul_comm, pow_mul]⟩

lemma parity_power {x p : ℕ} (hp : 2 ≤ p) :
    (x % 2 = 0 ∧ x ^ p % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ p % 2 = 1) := by
  by_cases h : x % 2 = 0
  · left
    refine ⟨h, Nat.mod_eq_zero_of_dvd ?_⟩
    exact dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero h) 2)
      (Nat.pow_dvd_pow x hp)
  · have ht : x % 2 = 1 := by omega
    exact .inr ⟨ht, by rw [Nat.pow_mod, ht, one_pow]; decide⟩

lemma gap_odd {x y p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : n % 4 = 2)
    (he : x ^ p = y ^ q + n) : x % 2 = 1 ∧ y % 2 = 1 := by
  rcases parity_power (x := x) hp with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases parity_power (x := y) hq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

lemma sq_mod {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  rcases show x % 4 = 1 ∨ x % 4 = 3 by omega with h | h <;> rw [h]

-- At a q-th power of size at least 999574 the next one is over 852 away.
lemma next_power {y q : ℕ} (hq : 2 ≤ q) (hy : 999574 ≤ y ^ q) :
    y ^ q + 852 < (y + 1) ^ q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hy1 : y ≠ 0 := by rintro rfl; simp at hy
  have hyk : y ≤ y ^ k := by simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hy1) hk
  rw [pow_succ] at hy ⊢
  have hlarge : 852 < y ^ k := by
    by_contra! h
    have hbad := Nat.mul_le_mul h (hyk.trans h)
    omega
  rw [pow_succ (y + 1)]
  have hmono := Nat.mul_le_mul_right (y+1) (Nat.pow_le_pow_left (show y ≤ y+1 by omega) k)
  rw [mul_add, mul_one] at hmono
  omega

lemma unique_near {v y q : ℕ} (hq : 2 ≤ q) (hy : 999574 ≤ y ^ q)
    (h₁ : y ^ q ≤ v + 426) (h₂ : v ≤ y ^ q + 426) :
    Nat.nthRoot q (v + 426) = y := by
  exact Nat.nthRoot_eq_of_le_of_lt h₁ (by have := next_power hq hy; omega)

-- Deal directly with the short initial intervals, where more than one
-- candidate for the smaller exponent may occur.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma small_gap {x y p q : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hx3 : 3 ≤ x) (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime) (hle : q ≤ p)
    (h₁ : y ^ q ≤ x ^ p + 426) (h₂ : x ^ p ≤ y ^ q + 426)
    (hsmall : y ^ q < 1000000) : Nat.dist (x ^ p) (y ^ q) ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) := by
  have hp12 : p < 13 := by
    by_contra! h
    have ha := (Nat.pow_le_pow_left hx3 13).trans (Nat.pow_le_pow_right (by omega : 0 < x) h)
    omega
  have hx100 : x ≤ 100 := by
    by_contra! h
    have ha := (Nat.pow_le_pow_left (show 101 ≤ x by omega) 3).trans (Nat.pow_le_pow_right (by omega : 0 < x) hp3)
    omega
  have hpr : ∀ k ∈ List.range 13, Nat.Prime k → k ∈ [2,3,5,7,11] := by decide +kernel
  have hpl : p ∈ [3,5,7,11] := by
    rcases List.mem_cons.mp (hpr p (List.mem_range.mpr hp12) hp) with h | h
    · omega
    · exact h
  have hql := hpr q (List.mem_range.mpr (by omega)) hq
  have hyb : y / 2 < (if q = 2 then 500 else 50) := by
    have := hq.two_le
    split
    · subst q
      by_contra! h
      have ha := Nat.pow_le_pow_left (show 1000 ≤ y by omega) 2
      omega
    · by_contra! h
      have ha := (Nat.pow_le_pow_left (show 100 ≤ y by omega) 3).trans
        (Nat.pow_le_pow_right (by omega : 0 < y) (show 3 ≤ q by omega))
      omega
  have cert : ∀ i ∈ [3,5,7,11], ∀ a ∈ List.range 50,
      (2*a+1)^i ≤ 1000426 →
      ∀ j ∈ [2,3,5,7,11], j ≤ i →
      ∀ b ∈ List.range (if j = 2 then 500 else 50),
        (2*b+1)^j ≤ (2*a+1)^i + 426 → (2*a+1)^i ≤ (2*b+1)^j + 426 →
        Nat.dist ((2*a+1)^i) ((2*b+1)^j) ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) := by
    decide +kernel
  specialize cert p hpl (x/2) (List.mem_range.mpr (by omega))
  rw [show 2*(x/2)+1 = x by omega] at cert
  specialize cert (by omega) q hql hle (y/2) (List.mem_range.mpr hyb)
  rw [show 2*(y/2)+1 = y by omega] at cert
  exact cert h₁ h₂

-- Above the short intervals check only the last q-th power at or below
-- the upper endpoint. The exponent limit follows from 3^26 > 10^12.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma high_gap {x p q : ℕ} (hx : x % 2 = 1) (hx3 : 3 ≤ x) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hq : q.Prime) (hlt : q < p) (hv : 999574 ≤ x ^ p)
    (hsmall : x ^ p ≤ 1000000000000)
    (hb : x ^ p ≤ (Nat.nthRoot q (x ^ p + 426)) ^ q + 426) :
    Nat.dist (x ^ p) ((Nat.nthRoot q (x ^ p + 426)) ^ q) ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) := by
  have hp26 : p < 26 := by
    by_contra! h
    have ha := (Nat.pow_le_pow_left hx3 26).trans (Nat.pow_le_pow_right (by omega : 0 < x) h)
    omega
  have hpr : ∀ k ∈ List.range 26, Nat.Prime k → k ∈ [2,3,5,7,11,13,17,19,23] := by
    decide +kernel
  have hpl : p ∈ [3,5,7,11,13,17,19,23] := by
    rcases List.mem_cons.mp (hpr p (List.mem_range.mpr hp26) hp) with h | h
    · omega
    · exact h
  have hql := hpr q (List.mem_range.mpr (by omega)) hq
  have hxb : x / 2 < (if p = 3 then 5000 else if p = 5 then 126 else 26) := by
    split
    · subst p
      by_contra! h
      have ha := Nat.pow_le_pow_left (show 10001 ≤ x by omega) 3
      omega
    · split
      · subst p
        by_contra! h
        have ha := Nat.pow_le_pow_left (show 253 ≤ x by omega) 5
        omega
      · have hp7 : 7 ≤ p := by
          have cases : ∀ k ∈ [3,5,7,11,13,17,19,23], k ≠ 3 → k ≠ 5 → 7 ≤ k := by decide
          exact cases p hpl (by assumption) (by assumption)
        by_contra! h
        have ha := (Nat.pow_le_pow_left (show 53 ≤ x by omega) 7).trans
          (Nat.pow_le_pow_right (by omega : 0 < x) hp7)
        omega
  have cert : ∀ i ∈ [3,5,7,11,13,17,19,23],
      ∀ a ∈ List.range (if i = 3 then 5000 else if i = 5 then 126 else 26),
      999574 ≤ (2*a+1)^i → (2*a+1)^i ≤ 1000000000000 →
      ∀ j ∈ [2,3,5,7,11,13,17,19,23], j < i →
      let v := (2*a+1)^i
      let z := (Nat.nthRoot j (v + 426)) ^ j
      v ≤ z + 426 → Nat.dist v z ∉ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) := by
    decide +kernel
  specialize cert p hpl (x/2) (List.mem_range.mpr hxb)
  rw [show 2*(x/2)+1 = x by omega] at cert
  exact cert hv hsmall q hql hlt hb

-- A common divisor must contribute its square to the gap. Only four
-- entries have such a divisor, and higher powers restrict them further.
lemma res_three {z e : ℕ} (hz : 3 ∣ z) (he : e.Prime) (he3 : 3 ≤ e) :
    z ^ e % 243 = 0 ∨ (e = 3 ∧ (z ^ e % 243 = 27 ∨ z ^ e % 243 = 216)) := by
  by_cases h : e = 3
  · subst e
    have cert : ∀ a ∈ List.range 243, 3 ∣ a →
        a^3 % 243 = 0 ∨ a^3 % 243 = 27 ∨ a^3 % 243 = 216 := by decide +kernel
    have h0 : z % 3 = 0 := Nat.mod_eq_zero_of_dvd hz
    have ha := cert (z % 243) (List.mem_range.mpr (by omega))
      (Nat.dvd_of_mod_eq_zero (by omega))
    rw [Nat.pow_mod]
    rcases ha with h | h
    · exact .inl h
    · exact .inr ⟨rfl, h⟩
  · have hodd := Nat.odd_iff.mp (he.odd_of_ne_two (by omega))
    have he5 : 5 ≤ e := by omega
    exact .inl (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hz 5).trans
      (Nat.pow_dvd_pow z he5)))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
lemma common_factor {x y p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (hn : 1 ≤ n) (hmax : n ≤ 426) (hm : n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ))
    (he : x ^ p = y ^ q + n ∨ y ^ q = x ^ p + n) :
    x.Coprime y ∨ (x.gcd y = 3 ∧ q = 2 ∧
      (((n = 90 ∨ n = 306) ∧ y ^ q = x ^ p + n) ∨
       (n = 378 ∧ p = 3 ∧ x ^ p = y ^ q + n))) := by
  by_cases hco : x.Coprime y
  · exact .inl hco
  right
  let d := x.gcd y
  have hx : d ∣ x := Nat.gcd_dvd_left x y
  have hy : d ∣ y := Nat.gcd_dvd_right x y
  have hq2 := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hdx : d^2 ∣ x^p := (pow_dvd_pow_of_dvd hx 2).trans (Nat.pow_dvd_pow x hp.two_le)
  have hdy : d^2 ∣ y^q := (pow_dvd_pow_of_dvd hy 2).trans (Nat.pow_dvd_pow y hq2)
  have hd : d^2 ∣ n := by
    rcases he with h | h
    · exact (Nat.dvd_add_iff_right hdy).mpr (h ▸ hdx)
    · exact (Nat.dvd_add_iff_right hdx).mpr (h ▸ hdy)
  have hd₂ : 2 ≤ d := by
    have hne : d ≠ 1 := fun h => hco (Nat.coprime_iff_gcd_eq_one.mpr h)
    have hpos : d ≠ 0 := by
      intro h
      simp [h] at hd
      omega
    omega
  have hd₂₁ : d < 21 := by
    by_contra! h
    have ha := Nat.pow_le_pow_left h 2
    have hb := Nat.le_of_dvd hn hd
    omega
  have cert : ∀ k ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ), ∀ a ∈ List.range 21, 2 ≤ a → a^2 ∣ k →
      (a = 5 ∧ k = 50) ∨ (a = 3 ∧ (k = 90 ∨ k = 306 ∨ k = 378)) := by decide +kernel
  rcases cert n hm d (List.mem_range.mpr hd₂₁) hd₂ hd with ⟨hd5, rfl⟩ | ⟨hd3, hns⟩
  · rw [hd5] at hx hy
    have hx5 : x^p % 125 = 0 := Nat.mod_eq_zero_of_dvd
      ((pow_dvd_pow_of_dvd hx 3).trans (Nat.pow_dvd_pow x hp3))
    have hy5 : y^q % 125 = 0 ∨ y^q % 125 = 25 ∨ y^q % 125 = 100 := by
      by_cases h : q = 2
      · subst q
        have hc : ∀ a ∈ List.range 125, 5 ∣ a →
            a^2 % 125 = 0 ∨ a^2 % 125 = 25 ∨ a^2 % 125 = 100 := by decide +kernel
        rw [Nat.pow_mod]
        have h0 := Nat.mod_eq_zero_of_dvd hy
        exact hc (y % 125) (List.mem_range.mpr (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
      · exact .inl (Nat.mod_eq_zero_of_dvd
          ((pow_dvd_pow_of_dvd hy 3).trans (Nat.pow_dvd_pow y (by omega : 3 ≤ q))))
    omega
  · rw [hd3] at hx hy
    have hxr := res_three hx hp hp3
    refine ⟨hd3, ?_⟩
    by_cases h : q = 2
    · subst q
      have hc : ∀ a ∈ List.range 243, 3 ∣ a →
          a^2 % 27 = 9 ∨ a^2 % 243 = 0 ∨ a^2 % 243 = 81 := by decide +kernel
      have h0 := Nat.mod_eq_zero_of_dvd hy
      have ha := hc (y % 243) (List.mem_range.mpr (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
      rw [← Nat.pow_mod y 2 243] at ha
      have hb : (y % 243)^2 % 27 = y^2 % 27 := by
        rw [Nat.pow_mod _ 2 27, Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 243), ← Nat.pow_mod]
      rw [hb] at ha
      omega
    · have hyr := res_three hy hq (by omega)
      omega

-- Transfer a bound on a difference of q-th powers to a rational
-- approximation. The denominator is chosen so that Legendre applies.
lemma close_root {a b d : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (hbig : 852 * d < b ^ k)
    (h₁ : a ^ (k + 1) ≤ b ^ (k + 1) + 426)
    (h₂ : b ^ (k + 1) ≤ a ^ (k + 1) + 426) : |a - b| * (2 * d) < 1 := by
  simp only [pow_succ] at h₁ h₂
  have hu : |a - b| * b ^ k ≤ 426 := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h k) ha
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h k) ha
      linarith
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ b ^ k by positivity)
  calc
    _ = |a - b| * b ^ k * (2 * d) := by ring
    _ ≤ 426 * (2 * d) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ < _ := by linarith

lemma approx_convergent {u : ℝ} {y d : ℕ} (hd : 0 < d) (hco : y.Coprime d)
    (he : |u * (d : ℝ) - (y : ℝ)| * (2 * (d : ℝ)) < 1) :
    ∃ i : ℕ, (u.convergent i).num = (y : ℤ) ∧ (u.convergent i).den = d := by
  let z : ℚ := ⟨(y : ℤ), d, hd.ne', hco⟩
  have hz : (z : ℝ) = (y : ℝ) / (d : ℝ) := by
    rw [Rat.cast_def]
    change ((y : ℤ) : ℝ) / (d : ℝ) = _
    rw [Int.cast_natCast]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h : |u - (z : ℝ)| < 1 / (2 * (z.den : ℝ) ^ 2) := by
    rw [hz, sub_div' hd'.ne', abs_div, abs_of_pos hd']
    change _ < 1 / (2 * (d : ℝ) ^ 2)
    rw [div_lt_div_iff₀ hd' (by positivity)]
    convert mul_lt_mul_of_pos_right he hd' using 1
    ring
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent h
  exact ⟨i, by rw [← hi], by rw [← hi]⟩

-- For odd q the approximation has denominator exactly x^(p/q),
-- leaving the real q-th root of x^(p mod q) independent of the quotient.
lemma odd_convergent {x y p q : ℕ} (hx : 0 < x) (hy : 0 < y) (hq : 3 ≤ q)
    (hco : x.Coprime y) (hbig : 1000000000000 < x ^ p)
    (h₁ : y ^ q ≤ x ^ p + 426) (h₂ : x ^ p ≤ y ^ q + 426) :
    let u := ((x : ℝ) ^ (p % q)) ^ (q : ℝ)⁻¹
    ∃ i : ℕ, (u.convergent i).num = (y : ℤ) ∧ (u.convergent i).den = x ^ (p / q) := by
  let d := x ^ (p / q)
  let u := ((x : ℝ) ^ (p % q)) ^ (q : ℝ)⁻¹
  have hd : 0 < d := Nat.pow_pos hx
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hde : d ^ q ≤ x ^ p := by
    dsimp [d]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hx (Nat.div_mul_le_self p q)
  have hdy : d ≤ y := by
    by_contra! h
    have ha := Nat.pow_le_pow_left (show y + 1 ≤ d from h) q
    have hb := next_power (show 2 ≤ q by omega) (by omega : 999574 ≤ y ^ q)
    omega
  have hpow : (u * (d : ℝ)) ^ q = (x : ℝ) ^ p := by
    rw [mul_pow]
    dsimp [u,d]
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega), Nat.cast_pow, ← pow_mul,
      ← pow_add, Nat.mul_comm (p / q), Nat.mod_add_div]
  obtain ⟨k,hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hky : 852 < y ^ k := by
    have hl : y ≤ y ^ k := by simpa using Nat.pow_le_pow_right hy (show 1 ≤ k by omega)
    by_contra! h
    have hm := Nat.mul_le_mul h (Nat.pow_le_pow_left (hl.trans h) 2)
    rw [← pow_add, ← hk] at hm
    omega
  have hbk : 852 * d < y ^ (k + 1) := by
    rw [pow_succ]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 852 hdy) (Nat.mul_lt_mul_of_pos_right hky hy)
  apply approx_convergent hd (hco.symm.pow_right (p / q))
  apply close_root (k := k + 1) (by positivity) (by positivity) (by positivity)
  · exact_mod_cast hbk
  · rw [show k + 1 + 1 = q by omega, hpow]
    exact_mod_cast h₂
  · rw [show k + 1 + 1 = q by omega, hpow]
    exact_mod_cast h₁

-- For a square against exponent p ≥ 5, use the least odd r with
-- x^r ≥ 10^6. It is at most 13, and p = r + 2a with a positive.
lemma square_split {x p : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hbig : 1000000000000 < x ^ p) :
    ∃ r a : ℕ, r % 2 = 1 ∧ r ≤ 13 ∧ 1000000 ≤ x ^ r ∧ x ^ (r-2) < 1000000 ∧
       1 ≤ a ∧ p = r + 2*a := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h13 : 1000000 ≤ x ^ (2*6+1) :=
    (by decide : 1000000 ≤ 3 ^ 13).trans (Nat.pow_le_pow_left hx 13)
  have hpx : 1000000 ≤ x ^ (p-2) := by
    by_contra! h
    have h₁ := Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)
    have h₂ := Nat.pow_lt_pow_left hbig (by decide : 3 ≠ 0)
    rw [← pow_mul] at h₁
    rw [← pow_mul x] at h₂
    have h₃ := Nat.pow_le_pow_right (by omega : 0 < x) (show p*3 ≤ (p-2)*5 by omega)
    omega
  have hex : ∃ b : ℕ, 1000000 ≤ x ^ (2*b+1) := ⟨6, h13⟩
  let b := Nat.find hex
  have hb : b ≤ 6 := Nat.find_min' hex h13
  have hbp : b ≤ (p-3)/2 := Nat.find_min' hex (by
    rw [show 2*((p-3)/2)+1 = p-2 by omega]
    exact hpx)
  refine ⟨2*b+1, (p-1)/2 - b, by omega, by omega, Nat.find_spec hex, ?_, by omega, by omega⟩
  by_cases he : b = 0
  · rw [he]
    norm_num
  · rw [show 2*b+1-2 = 2*(b-1)+1 by omega]
    exact lt_of_not_ge (Nat.find_min hex (show b-1 < b by omega))

lemma scaled_convergent {u : ℝ} {y d : ℕ} (hd : 0 < d)
    (he : |u * (d : ℝ) - (y : ℝ)| * (2 * (d : ℝ)) < 1) :
    ∃ i : ℕ, (y.gcd d) * (u.convergent i).num.natAbs = y ∧
      (y.gcd d) * (u.convergent i).den = d := by
  let g := y.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right y hd
  have hdy : g * (y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y d)
  have hdd : g * (d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right y d)
  have hpos : 0 < d/g := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hdd; omega)
  have haux : |u * ((d/g : ℕ) : ℝ) - ((y/g : ℕ) : ℝ)| * (2 * ((d/g : ℕ) : ℝ)) < 1 := by
    have hg1 : 1 ≤ (g : ℝ) := by exact_mod_cast hg
    have hy' : (g : ℝ) * ((y/g : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast hdy
    have hd' : (g : ℝ) * ((d/g : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hdd
    let t := |u * ((d/g : ℕ) : ℝ) - ((y/g : ℕ) : ℝ)| * (2 * ((d/g : ℕ) : ℝ))
    calc
      t ≤ (g : ℝ)^2 * t := le_mul_of_one_le_left (by unfold t; positivity) (by nlinarith)
      _ = |u * (d : ℝ) - (y : ℝ)| * (2 * (d : ℝ)) := by
        rw [← hy', ← hd', show u * ((g : ℝ) * ((d/g : ℕ) : ℝ)) - g * ((y/g : ℕ) : ℝ) =
          (g : ℝ) * (u * ((d/g : ℕ) : ℝ) - ((y/g : ℕ) : ℝ)) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
        unfold t
        ring
      _ < 1 := he
  obtain ⟨i, hnum, hden⟩ := approx_convergent hpos (Nat.coprime_div_gcd_div_gcd hg) haux
  exact ⟨i, by rw [hnum]; exact hdy, by rw [hden]; exact hdd⟩

lemma square_convergent {x y p r a : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hr : 1000000 ≤ x ^ r) (he : p = r + 2*a)
    (h₁ : y ^ 2 ≤ x ^ p + 426) (h₂ : x ^ p ≤ y ^ 2 + 426) :
    let u := Real.sqrt ((x : ℝ) ^ r)
    let g := y.gcd (x ^ a)
    ∃ i : ℕ, g * (u.convergent i).num.natAbs = y ∧ g * (u.convergent i).den = x ^ a := by
  let d := x ^ a
  let u := Real.sqrt ((x : ℝ) ^ r)
  have hd : 0 < d := Nat.pow_pos hx
  have hid : x^p = x^r * d^2 := by rw [he, pow_add, Nat.mul_comm 2, pow_mul]
  have hdy : 852*d < y := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    rw [mul_pow] at hle
    have hbot := Nat.mul_le_mul_right (d^2) hr
    have hpos : 0 < d^2 := Nat.pow_pos hd
    omega
  have hpow : (u * (d : ℝ)) ^ 2 = (x : ℝ) ^ p := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast hid.symm
  apply scaled_convergent hd
  apply close_root (k := 1) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (by positivity) (by positivity)
  · rw [pow_one]
    exact_mod_cast hdy
  · rw [show 1 + 1 = 2 by decide, hpow]
    exact_mod_cast h₂
  · rw [show 1 + 1 = 2 by decide, hpow]
    exact_mod_cast h₁

lemma odd_mod_four {x p : ℕ} (hx : x % 2 = 1) (hp : p.Prime) (hp3 : 3 ≤ p) :
    x ^ p % 4 = x % 4 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq_mod hx, one_pow]
  simp

lemma scale_bound {x y p r a n : ℕ} (hp : 5 ≤ p) (he : p = r + 2*a)
    (h : x.Coprime y ∨ (((n = 90 ∨ n = 306) ∧ y ^ 2 = x ^ p + n) ∨
        (n = 378 ∧ p = 3 ∧ x ^ p = y ^ 2 + n))) :
    y.gcd (x^a) = 1 ∨
      (y.gcd (x^a) = 3 ∧ (n = 90 ∨ n = 306) ∧ y ^ 2 = x ^ p + n) := by
  rcases h with hc | ⟨hn, ht⟩ | ⟨_, hf, _⟩
  · exact .inl (hc.symm.pow_right a)
  · let g := y.gcd (x^a)
    have hdy : g^2 ∣ y^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left y (x^a)) 2
    have hdx : g^2 ∣ x^p := by
      rw [he, pow_add, Nat.mul_comm 2, pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right y (x^a)) 2) _
    have hd := (Nat.dvd_add_iff_right hdx).mpr (ht ▸ hdy : g^2 ∣ x^p + n)
    have hl : g < 18 := by
      by_contra! h
      have ha := Nat.pow_le_pow_left h 2
      have hb := Nat.le_of_dvd (by omega : 0 < n) hd
      omega
    have c : ∀ k ∈ List.range 18, (k^2 ∣ 90 ∨ k^2 ∣ 306) → k = 1 ∨ k = 3 := by decide
    rcases c g (List.mem_range.mpr hl) (by rcases hn with rfl | rfl <;> tauto) with h1 | h3
    · exact .inl h1
    · exact .inr ⟨h3, hn, ht⟩
  · omega

set_option maxHeartbeats 800000 in
lemma far_case (h1 : H1) (h2 : H2) (h3 : H3) {x y p q n : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hx3 : 3 ≤ x)
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (hn : 1 ≤ n) (hmax : n ≤ 426) (hnr : n % 4 = 2)
    (hm : n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ))
    (he : x ^ p = y ^ q + n ∨ y ^ q = x ^ p + n)
    (hd : Nat.dist (x ^ p) (y ^ q) = n)
    (hyroot : Nat.nthRoot q (x ^ p + 426) = y) (hbig : 1000000000000 < x ^ p) : False := by
  have hco := common_factor hp hq hlt hn hmax hm he
  have h₁ : y ^ q ≤ x ^ p + 426 := by omega
  have h₂ : x ^ p ≤ y ^ q + 426 := by omega
  have hq2 := hq.two_le
  have xp4 := odd_mod_four hx hp (by omega)
  by_cases hsq : q = 2
  · subst q
    have hx4 : x % 4 = 3 := by have := sq_mod hy; omega
    by_cases hcube : p = 3
    · subst p
      have hxlarge : 10000 < x := by
        by_contra! h
        have := Nat.pow_le_pow_left h 3
        omega
      specialize h1 x hxlarge hx4
      rw [hyroot] at h1
      apply h1 hy
      · rcases hco with hc | ⟨hg, _, h⟩
        · exact .inl hc
        · exact .inr ⟨hg, by omega⟩
      rwa [hd]
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hp5 : 5 ≤ p := by omega
    obtain ⟨r, a, hr₁, hr₂, hr₃, hr₄, ha, hpa⟩ := square_split hx3 hp hp5 hbig
    have hs := scale_bound hp5 hpa (n := n) (y := y) (x := x)
      (hco.imp_right fun h => h.2.2)
    obtain ⟨i, hnum, hden⟩ := square_convergent (by omega : 0 < x) (by omega : 0 < y)
      hr₃ hpa h₁ h₂
    subst p
    specialize h2 x r a i (y.gcd (x^a)) hx3 hx4 hr₁ hr₂ hr₃ hr₄ ha hp5 hp hbig
    dsimp only at h2
    rw [hnum] at h2
    apply h2 hden hy (by omega)
    rwa [hd]
  · have hq3 : 3 ≤ q := by omega
    have hc : x.Coprime y := hco.resolve_right fun h => hsq h.2.1
    have hne : x % 4 ≠ y % 4 := by have := odd_mod_four hy hq hq3; omega
    have hr : 0 < p % q := by
      by_contra! h
      have hh := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    have ha : 1 ≤ p / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    obtain ⟨i, hnum, hden⟩ := odd_convergent (by omega : 0 < x) (by omega : 0 < y)
      hq3 hc hbig h₁ h₂
    specialize h3 x q (p % q) (p / q) i hx3 hx hq hq3 hr (Nat.mod_lt _ (by omega)) ha
    rw [Nat.mod_add_div] at h3
    specialize h3 hp hbig
    dsimp only at h3
    rw [hnum, Int.natAbs_natCast] at h3
    apply h3 hden hy hne
    rwa [hd]

-- Put the larger prime exponent first, regardless of the sign of
-- the difference. Equal exponents are handled by spacing.
set_option maxHeartbeats 900000 in
lemma ordered_gap (h1 : H1) (h2 : H2) (h3 : H3) {x y p q n : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hx1 : x = 1 → p = 2)
    (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
    (hn : 1 ≤ n) (hmax : n ≤ 426) (hnr : n % 4 = 2) (hm : n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ))
    (he : x ^ p = y ^ q + n ∨ y ^ q = x ^ p + n) : False := by
  have hq2 := hq.two_le
  have hp3 : 3 ≤ p := by
    by_contra! h
    have hp2 : p = 2 := by omega
    have heq : q = 2 := by omega
    subst p q
    have hx4 := sq_mod hx
    have hy4 := sq_mod hy
    omega
  have hx3 : 3 ≤ x := by
    have hne : x ≠ 1 := fun h => (by omega : p ≠ 2) (hx1 h)
    omega
  have hd : Nat.dist (x ^ p) (y ^ q) = n := by
    rcases he with h | h
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
      omega
    · rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
  have hm' : Nat.dist (x ^ p) (y ^ q) ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ) := hd.symm ▸ hm
  have h₁ : y ^ q ≤ x ^ p + 426 := by omega
  have h₂ : x ^ p ≤ y ^ q + 426 := by omega
  by_cases hsmall : y ^ q < 1000000
  · exact small_gap hx hy hx3 hp hp3 hq hle h₁ h₂ hsmall hm'
  have hv : 999574 ≤ x ^ p := by omega
  have hr := unique_near hq2 (by omega : 999574 ≤ y ^ q) h₁ h₂
  have hlt : q < p := by
    by_contra! h
    have heqp : p = q := by omega
    subst p
    have hr' := unique_near (v := x ^ q) hq2 hv (by omega) (by omega)
    have hxy := hr'.symm.trans hr
    rw [← hxy] at he
    omega
  by_cases hlow : x ^ p ≤ 1000000000000
  · have hbad := high_gap hx hx3 hp hp3 hq hlt hv hlow
    rw [hr] at hbad
    exact hbad h₂ hm'
  exact far_case h1 h2 h3 hx hy hx3 hp hq hlt hn hmax hnr hm he hd hr (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a074981_c2.main := by
  intro h1 h2 h3 n hn hmax
  constructor
  · exact cover hn hmax
  intro hm r s i j hr hs hi hj he
  have cert : ∀ k ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90,
      102, 110, 114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230,
      238, 246, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322,
      326, 330, 358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ), k % 4 = 2 := by decide +kernel
  have hnr := cert n hm
  obtain ⟨x, p, _, hp, hx1, hx⟩ := prime_rep hr hi
  obtain ⟨y, q, _, hq, hy1, hy⟩ := prime_rep hs hj
  rw [hx, hy] at he
  obtain ⟨hxo, hyo⟩ := gap_odd hp.two_le hq.two_le hnr he
  rcases le_total q p with h | h
  · exact ordered_gap h1 h2 h3 hxo hyo hx1 hp hq h hn hmax hnr hm (.inl he)
  · exact ordered_gap h1 h2 h3 hyo hxo hy1 hq hp h hn hmax hnr hm (.inr he)

end OMA.R_oeis_a074981_c2_R1
