import OMAReductions.R_oeis_a333512_R1_H1_R1

/- The five-digit exclusion is due to Matej Veselovac, On Consecutive Palindromes,
section 2.4 (reference in the reduction and on the desk via @ilpoli).
This proof adapts @pmaster, PR #170216, reductions/mo-268590.R2.H1.R1.lean
(blob cfcf44d0bc6a4270e5d41d2ff9bdcf0ba23ccdc1, Apache-2.0).
The Euclidean and adjacent carry lemmas below are copied. The last argument
adapts no_five to the supplied polynomial data by Horner evaluation.
Statement by Sudharsan Rajendiran, reductions by @perturbedmuffin and @mrcoven94.
The result does not require primality or the two extra size hypotheses. -/

/-- Quotient and remainder are unique. -/
private lemma euclid_unique {B q r q' r' : ℕ} (h : r + B * q = r' + B * q')
    (hr : r < B) (hr' : r' < B) : r = r' ∧ q = q' := by
  have hq : q = q' := by
    rcases Nat.lt_trichotomy q q' with hlt | heq | hgt
    · have h1 : B * (q + 1) ≤ B * q' := Nat.mul_le_mul_left B hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · exact heq
    · have h1 : B * (q' + 1) ≤ B * q := Nat.mul_le_mul_left B hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  subst hq
  exact ⟨by omega, rfl⟩

set_option maxHeartbeats 8000000 in
/-- Two five-digit palindromes of the same number in the bases `B` and `B + 1`. In powers of `B`
the second one has the coefficients `2a'+2c'+m'`, `4a'+4c'+2m'`, `6a'+3c'+m'`, `4a'+c'`, `a'`.
Comparing with the digits `a, c, m, c, a` gives four carries `t1, t2, t3, t4`, and only twelve
carry patterns are possible. -/
private lemma trans5 {B a c m a' c' m' : ℕ} (ha0 : 1 ≤ a) (ha : a < B) (hc : c < B) (hm : m < B)
    (ha'0 : 1 ≤ a') (ha' : a' < B + 1) (hc' : c' < B + 1) (hm' : m' < B + 1)
    (h : a + B * (c + B * (m + B * (c + B * a))) =
      a' + (B + 1) * (c' + (B + 1) * (m' + (B + 1) * (c' + (B + 1) * a')))) :
    ∃ t1 t2 t3 t4 : ℕ,
      ((t1 = 1 ∧ t2 = 2 ∧ t3 = 3 ∧ t4 = 1) ∨ (t1 = 1 ∧ t2 = 3 ∧ t3 = 3 ∧ t4 = 2) ∨ (t1 = 1 ∧ t2 = 3 ∧ t3 = 4 ∧ t4 = 2) ∨
        (t1 = 2 ∧ t2 = 4 ∧ t3 = 3 ∧ t4 = 1) ∨ (t1 = 2 ∧ t2 = 4 ∧ t3 = 4 ∧ t4 = 1) ∨ (t1 = 2 ∧ t2 = 5 ∧ t3 = 4 ∧ t4 = 2) ∨
        (t1 = 2 ∧ t2 = 5 ∧ t3 = 5 ∧ t4 = 2) ∨ (t1 = 2 ∧ t2 = 5 ∧ t3 = 6 ∧ t4 = 3) ∨ (t1 = 2 ∧ t2 = 6 ∧ t3 = 6 ∧ t4 = 4) ∨
        (t1 = 3 ∧ t2 = 7 ∧ t3 = 6 ∧ t4 = 3) ∨ (t1 = 3 ∧ t2 = 7 ∧ t3 = 7 ∧ t4 = 3) ∨ (t1 = 3 ∧ t2 = 8 ∧ t3 = 8 ∧ t4 = 4)) ∧
      2 * a' + 2 * c' + m' = a + B * t1 ∧
      t1 + (4 * a' + 4 * c' + 2 * m') = c + B * t2 ∧
      t2 + (6 * a' + 3 * c' + m') = m + B * t3 ∧
      t3 + (4 * a' + c') = c + B * t4 ∧
      a = t4 + a' := by
  have hexp : a' + (B + 1) * (c' + (B + 1) * (m' + (B + 1) * (c' + (B + 1) * a'))) =
      (2 * a' + 2 * c' + m') + B * ((4 * a' + 4 * c' + 2 * m') +
        B * ((6 * a' + 3 * c' + m') + B * ((4 * a' + c') + B * a'))) := by ring
  obtain ⟨t1, r1, hr1, he1⟩ : ∃ t r : ℕ, r < B ∧ 2 * a' + 2 * c' + m' = r + B * t :=
    ⟨(2 * a' + 2 * c' + m') / B, (2 * a' + 2 * c' + m') % B, Nat.mod_lt _ (by omega),
      (Nat.mod_add_div _ _).symm⟩
  have h1 : a + B * (c + B * (m + B * (c + B * a))) =
      r1 + B * (t1 + (4 * a' + 4 * c' + 2 * m') +
        B * ((6 * a' + 3 * c' + m') + B * ((4 * a' + c') + B * a'))) := by
    rw [h, hexp, he1]
    ring
  obtain ⟨hq1, h2⟩ := euclid_unique h1 ha hr1
  obtain ⟨t2, r2, hr2, he2⟩ : ∃ t r : ℕ, r < B ∧ t1 + (4 * a' + 4 * c' + 2 * m') = r + B * t :=
    ⟨(t1 + (4 * a' + 4 * c' + 2 * m')) / B, (t1 + (4 * a' + 4 * c' + 2 * m')) % B,
      Nat.mod_lt _ (by omega), (Nat.mod_add_div _ _).symm⟩
  have h3 : c + B * (m + B * (c + B * a)) =
      r2 + B * (t2 + (6 * a' + 3 * c' + m') + B * ((4 * a' + c') + B * a')) := by
    rw [h2, he2]
    ring
  obtain ⟨hq2, h4⟩ := euclid_unique h3 hc hr2
  obtain ⟨t3, r3, hr3, he3⟩ : ∃ t r : ℕ, r < B ∧ t2 + (6 * a' + 3 * c' + m') = r + B * t :=
    ⟨(t2 + (6 * a' + 3 * c' + m')) / B, (t2 + (6 * a' + 3 * c' + m')) % B,
      Nat.mod_lt _ (by omega), (Nat.mod_add_div _ _).symm⟩
  have h5 : m + B * (c + B * a) = r3 + B * (t3 + (4 * a' + c') + B * a') := by
    rw [h4, he3]
    ring
  obtain ⟨hq3, h6⟩ := euclid_unique h5 hm hr3
  obtain ⟨t4, r4, hr4, he4⟩ : ∃ t r : ℕ, r < B ∧ t3 + (4 * a' + c') = r + B * t :=
    ⟨(t3 + (4 * a' + c')) / B, (t3 + (4 * a' + c')) % B,
      Nat.mod_lt _ (by omega), (Nat.mod_add_div _ _).symm⟩
  have h7 : c + B * a = r4 + B * (t4 + a') := by
    rw [h6, he4]
    ring
  obtain ⟨hq4, h9⟩ := euclid_unique h7 hc hr4
  subst hq1
  subst hq2
  subst hq3
  rw [← hq4] at he4
  have ht1 : t1 ≤ 5 := by
    by_contra hcon
    have hmul : B * 6 ≤ B * t1 := Nat.mul_le_mul_left B (by omega)
    omega
  have ht2 : t2 ≤ 12 := by
    by_contra hcon
    have hmul : B * 13 ≤ B * t2 := Nat.mul_le_mul_left B (by omega)
    omega
  have ht3 : t3 ≤ 16 := by
    by_contra hcon
    have hmul : B * 17 ≤ B * t3 := Nat.mul_le_mul_left B (by omega)
    omega
  have ht4 : t4 ≤ 13 := by
    by_contra hcon
    have hmul : B * 14 ≤ B * t4 := Nat.mul_le_mul_left B (by omega)
    omega
  clear hr4 hq4 h1 h2 h3 h4 h5 h6 h7 hexp h
  interval_cases t1 <;> interval_cases t2 <;>
    first
    | (exfalso; clear he3 he4 h9 ht3 ht4 hm; omega)
    | (interval_cases t3 <;>
        first
        | (exfalso; clear he4 h9 ht4; omega)
        | (interval_cases t4 <;>
            first
            | (exfalso; omega)
            | exact ⟨_, _, _, _, by decide, he1, he2, he3, he4, h9⟩))

set_option maxHeartbeats 8000000 in
/-- No number is a five-digit palindrome in four consecutive bases. Of the 144 pairs of carry
patterns for the first two steps only one is consistent, and no third step follows it. -/
theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1.H1 := by
  intro N b _ hb _ _ reps
  have row (i : ℕ) (hi : i < 4) :
      ∃ a c m : ℕ, 1 ≤ a ∧ a < b+i ∧ c < b+i ∧ m < b+i ∧
        N = a + (b+i) * (c + (b+i) * (m + (b+i) * (c + (b+i) * a))) := by
    obtain ⟨a,c,m,ha,ha',hc,hm,h⟩ := reps i hi
    refine ⟨a,c,m,ha,ha',hc,hm,?_⟩
    rw [h]
    ring
  clear reps
  obtain ⟨a0, c0, m0, ha0, hab0, hc0, hm0, e0⟩ := row 0 (by decide)
  obtain ⟨a1, c1, m1, ha1, hab1, hc1, hm1, e1⟩ := row 1 (by decide)
  obtain ⟨a2, c2, m2, ha2, hab2, hc2, hm2, e2⟩ := row 2 (by decide)
  obtain ⟨a3, c3, m3, ha3, hab3, hc3, hm3, e3⟩ := row 3 (by decide)
  clear row
  obtain ⟨s1, s2, s3, s4, hs, f1, f2, f3, f4, f5⟩ :=
    trans5 (B := b) ha0 hab0 hc0 hm0 ha1 hab1 hc1 hm1 (e0.symm.trans e1)
  obtain ⟨u1, u2, u3, u4, hu, g1, g2, g3, g4, g5⟩ :=
    trans5 (B := b + 1) ha1 hab1 hc1 hm1 ha2 (by omega) (by omega) (by omega)
      (show a1 + (b + 1) * (c1 + (b + 1) * (m1 + (b + 1) * (c1 + (b + 1) * a1))) =
        a2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * (m2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * a2))) from e1.symm.trans e2)
  obtain ⟨v1, v2, v3, v4, hv, k1, k2, k3, k4, k5⟩ :=
    trans5 (B := b + 2) ha2 hab2 hc2 hm2 ha3 (by omega) (by omega) (by omega)
      (show a2 + (b + 2) * (c2 + (b + 2) * (m2 + (b + 2) * (c2 + (b + 2) * a2))) =
        a3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * (m3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * a3))) from e2.symm.trans e3)
  clear e0 e1 e2 e3
  rcases hs with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hu with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    first
    | omega
    | (rcases hv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      omega)
