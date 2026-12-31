import OMAReductions.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a329073.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER

/-!
# Transfer from the trinomial sum to the A179524 sum

We prove the congruence for every prime in (600, 2400]. To avoid building
a full triangle of binomial coefficients, we first prove a fourth-order
recurrence for W(n), valid for *all* n. This part is independent of the
primes and of the modulus. The polynomial identity cert is a certificate
of creative telescoping. Both boundary terms vanish.

Next we carry a window of four values of W, their running partial sum and
the Horner evaluation of the trinomial sum in one pass. T_rec3 is due to
@MK-Henry in the ancestor reduction. Multiplication by (-50)^p clears the
rational denominators and is reversible at all primes in our interval.
-/

namespace OMA.SumTransfer

open Finset OMA.S_oeis_a329073 OMA.R_oeis_a329073_R1

private def term (n k : ℕ) : ℤ :=
  (-4 : ℤ)^k * (n.choose k : ℤ)^2 * ((n-k).choose k : ℤ)^2

private def W (n : ℕ) : ℤ := ∑ k ∈ range (n+1), term n k

private lemma term_eq_zero_of_lt_double {n k : ℕ} (h : n < 2 * k) :
    term n k = 0 := by
  have hk : n - k < k := by omega
  simp [term, Nat.choose_eq_zero_of_lt hk]

private lemma vert (n k : ℕ) :
    ((n : ℤ)+1-2*k)^2 * term (n+1) k = ((n : ℤ)+1)^2 * term n k := by
  by_cases h : 2 * k ≤ n + 1
  · have hfirst := Nat.choose_mul_succ_eq n k
    have hsecond := Nat.choose_mul_succ_eq (n - k) k
    rw [show n - k + 1 = n + 1 - k by omega,
      show n + 1 - k - k = n + 1 - 2 * k by omega] at hsecond
    have hproduct : (n + 1 - 2 * k) * ((n + 1).choose k * (n + 1 - k).choose k) =
        (n + 1) * (n.choose k * (n - k).choose k) := by
      calc
        _ = (n + 1).choose k * ((n + 1 - k).choose k * (n + 1 - 2 * k)) := by ac_rfl
        _ = (n + 1).choose k * ((n - k).choose k * (n + 1 - k)) := by rw [← hsecond]
        _ = ((n + 1).choose k * (n + 1 - k)) * (n - k).choose k := by ac_rfl
        _ = (n.choose k * (n + 1)) * (n - k).choose k := by rw [← hfirst]
        _ = _ := by ac_rfl
    have hprodZ : ((n : ℤ) + 1 - 2 * k) *
          (((n + 1).choose k : ℤ) * ((n + 1 - k).choose k : ℤ)) =
        ((n : ℤ) + 1) * ((n.choose k : ℤ) * ((n - k).choose k : ℤ)) := by
      have hz := congrArg (fun a : ℕ => (a : ℤ)) hproduct
      push_cast [Nat.cast_sub h] at hz
      exact hz
    calc
      _ = (-4 : ℤ)^k * (((n : ℤ) + 1 - 2 * k) *
          (((n + 1).choose k : ℤ) * ((n + 1 - k).choose k : ℤ)))^2 := by
        unfold term
        ring
      _ = (-4 : ℤ)^k * (((n : ℤ) + 1) * ((n.choose k : ℤ) * ((n - k).choose k : ℤ)))^2 := by
        rw [hprodZ]
      _ = _ := by unfold term; ring
  · rw [term_eq_zero_of_lt_double (show n + 1 < 2 * k by omega),
      term_eq_zero_of_lt_double (show n < 2 * k by omega)]
    simp

private lemma horiz (n k : ℕ) :
    ((k : ℤ)+1)^4 * term n (k+1) =
      -4 * ((n : ℤ)-2*k)^2 * ((n : ℤ)-2*k-1)^2 * term n k := by
  by_cases h : 2 * (k + 1) ≤ n
  · have hfirst := Nat.choose_succ_right_eq n k
    have hsecond := Nat.choose_succ_right_eq (n - (k + 1)) k
    rw [show n - (k + 1) - k = n - 2 * k - 1 by omega] at hsecond
    have hc := Nat.choose_mul_succ_eq (n - (k + 1)) k
    rw [show n - (k + 1) + 1 = n - k by omega, show n - k - k = n - 2 * k by omega] at hc
    have hproduct : (k + 1)^2 * (n.choose (k + 1) * (n - (k + 1)).choose (k + 1)) =
        (n - 2 * k) * (n - 2 * k - 1) * (n.choose k * (n - k).choose k) := by
      calc
        _ = (n.choose (k + 1) * (k + 1)) * ((n - (k + 1)).choose (k + 1) * (k + 1)) := by ring
        _ = (n.choose k * (n - k)) * ((n - (k + 1)).choose k * (n - 2 * k - 1)) := by
          rw [hfirst, hsecond]
        _ = n.choose k * ((n - (k + 1)).choose k * (n - k)) * (n - 2 * k - 1) := by ac_rfl
        _ = n.choose k * ((n - k).choose k * (n - 2 * k)) * (n - 2 * k - 1) := by rw [hc]
        _ = _ := by ac_rfl
    have hsub : 2 * k ≤ n := by omega
    have hpos : 1 ≤ n - 2 * k := by omega
    have hprodZ : ((k : ℤ) + 1)^2 *
          ((n.choose (k + 1) : ℤ) * ((n - (k + 1)).choose (k + 1) : ℤ)) =
        ((n : ℤ) - 2 * k) * ((n : ℤ) - 2 * k - 1) *
          ((n.choose k : ℤ) * ((n - k).choose k : ℤ)) := by
      have hz := congrArg (fun a : ℕ => (a : ℤ)) hproduct
      push_cast [Nat.cast_sub hsub, Nat.cast_sub hpos] at hz
      exact hz
    calc
      _ = -4 * (-4 : ℤ)^k * (((k : ℤ) + 1)^2 *
          ((n.choose (k + 1) : ℤ) * ((n - (k + 1)).choose (k + 1) : ℤ)))^2 := by
        unfold term
        rw [pow_succ (-4 : ℤ) k]
        ring
      _ = -4 * (-4 : ℤ)^k * (((n : ℤ) - 2 * k) * ((n : ℤ) - 2 * k - 1) *
          ((n.choose k : ℤ) * ((n - k).choose k : ℤ)))^2 := by rw [hprodZ]
      _ = _ := by unfold term; ring
  · rw [term_eq_zero_of_lt_double (show n < 2 * (k + 1) by omega), mul_zero]
    by_cases hk : n < 2 * k
    · simp [term_eq_zero_of_lt_double hk]
    · have hboundary : (n : ℤ) - 2 * k = 0 ∨ (n : ℤ) - 2 * k - 1 = 0 := by omega
      rcases hboundary with hzero | hzero <;> simp [hzero]

/- Put n = t+4 and x = n-2k. The j-th vertical shift contributes
   fall j x on the summand side and fall j n on the recurrence side.
   At fixed t, five such polynomials (0 ≤ j ≤ 4) and five differences
   from k^i (0 ≤ i ≤ 4) all have degree ≤ 8 in k. A dependence gives
   c0,...,c4 and the coefficients of R. We check it over ℤ below. -/

private def fall : ℕ → ℤ → ℤ
  | 0, _ => 1
  | j+1, x => x^2 * fall j (x-1)

private def c0 (t : ℤ) : ℤ :=
  (53277696 + t *
    (199584000 + t * (336813696 + t * (338034976 + t * (224219012 + t *
    (103229269 + t * (33669070 + t * (7781624 + t * (1249294 + t *
    (132723 + t * (8400 + t * (240))))))))))))

private def c1 (t : ℤ) : ℤ :=
  (-8924688 + t *
    (-29898342 + t * (-44226414 + t * (-37900666 + t * (-20734014 + t *
    (-7509276 + t * (-1800748 + t * (-275772 + t * (-24480 + t *
    (-960))))))))))

private def c2 (t : ℤ) : ℤ :=
  (20896096 + t *
    (59124538 + t * (71241574 + t * (47379288 + t * (18781592 + t *
    (4438002 + t * (578880 + t * (32160))))))))

private def c3 (t : ℤ) : ℤ :=
  (15396770 + t *
    (32723416 + t * (27402572 + t * (11294532 + t * (2292000 + t *
    (183360))))))

private def c4 (t : ℤ) : ℤ :=
  (27420250 + t *
    (27390675 + t * (9126000 + t * (1014000))))

private def r0 (t : ℤ) : ℤ :=
  (-1052119616 + t *
    (-2312185232 + t * (-2175191488 + t * (-1135389024 + t * (-355081280 + t *
    (-66524160 + t * (-6912000 + t * (-307200))))))))

private def r1 (t : ℤ) : ℤ :=
  (2357990528 + t *
    (4441857664 + t * (3481987200 + t * (1453802880 + t * (340942848 + t *
    (42577920 + t * (2211840)))))))

private def r2 (t : ℤ) : ℤ :=
  (-2006702464 + t *
    (-3173350272 + t * (-2004883968 + t * (-632495616 + t * (-99624960 + t *
    (-6266880))))))

private def r3 (t : ℤ) : ℤ :=
  (760939520 + t *
    (979428864 + t * (472329216 + t * (101130240 + t * (8110080)))))

private def r4 (t : ℤ) : ℤ :=
  (-107993600 + t *
    (-107877120 + t * (-35942400 + t * (-3993600))))

private def R (t k : ℤ) : ℤ :=
  r0 t + k * (r1 t + k * (r2 t + k * (r3 t + k * r4 t)))

set_option maxHeartbeats 9000000 in
private lemma cert (t k : ℤ) :
    let x := t + 4 - 2*k
    c0 t + c1 t * fall 1 x + c2 t * fall 2 x + c3 t * fall 3 x + c4 t * fall 4 x =
      R t (k+1) * (-4*x^2*(x-1)^2) - R t k * k^4 := by
  simp only [c0, c1, c2, c3, c4, R, r0, r1, r2, r3, r4, fall]
  ring

private def b1 (t : ℤ) : ℤ := c1 t * fall 1 (t+4)
private def b2 (t : ℤ) : ℤ := c2 t * fall 2 (t+4)
private def b3 (t : ℤ) : ℤ := c3 t * fall 3 (t+4)
private def b4 (t : ℤ) : ℤ := c4 t * fall 4 (t+4)

private def recur (t : ℕ) (w₀ w₁ w₂ w₃ : ℤ) : ℤ :=
  -(b1 t * w₃ + b2 t * w₂ + b3 t * w₁ + b4 t * w₀) / c0 t

-- The j-step vertical move needs no cancellation. In particular the
-- formula is valid even if we cross a zero in the falling factorial.
private lemma fterm (n j k : ℕ) :
    fall j (((n+j : ℕ) : ℤ) - 2*k) * term (n+j) k =
      fall j ((n+j : ℕ) : ℤ) * term n k := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    have h := vert (n+j) k
    have e : (((n+j+1 : ℕ) : ℤ)) = ((n+j : ℕ) : ℤ)+1 := by omega
    have f : ((n+j : ℕ) : ℤ)+1-2*k-1 = ((n+j : ℕ) : ℤ)-2*k := by ring
    change fall (j+1) (((n+j+1 : ℕ) : ℤ) - 2*k) * term (n+j+1) k =
      fall (j+1) ((n+j+1 : ℕ) : ℤ) * term n k
    rw [e]
    simp only [fall, f, add_sub_cancel_right]
    linear_combination fall j (((n+j : ℕ) : ℤ)-2*k) * h +
      (((n+j : ℕ) : ℤ)+1)^2 * ih

private def G (t k : ℕ) : ℤ :=
  R t k * (k : ℤ)^4 * term (t+4) k

private lemma pointwise (t k : ℕ) :
    c0 t * term (t+4) k + b1 t * term (t+3) k + b2 t * term (t+2) k +
      b3 t * term (t+1) k + b4 t * term t k = G t (k+1) - G t k := by
  have he : ((t+4 : ℕ) : ℤ) = (t : ℤ)+4 := by omega
  have h1 : fall 1 (((t+4 : ℕ) : ℤ)-2*k) * term (t+4) k =
      fall 1 ((t+4 : ℕ) : ℤ) * term (t+3) k :=
    fterm (t+3) 1 k
  have h2 : fall 2 (((t+4 : ℕ) : ℤ)-2*k) * term (t+4) k =
      fall 2 ((t+4 : ℕ) : ℤ) * term (t+2) k :=
    fterm (t+2) 2 k
  have h3 : fall 3 (((t+4 : ℕ) : ℤ)-2*k) * term (t+4) k =
      fall 3 ((t+4 : ℕ) : ℤ) * term (t+1) k :=
    fterm (t+1) 3 k
  have h4 : fall 4 (((t+4 : ℕ) : ℤ)-2*k) * term (t+4) k =
      fall 4 ((t+4 : ℕ) : ℤ) * term t k :=
    fterm t 4 k
  rw [he] at h1 h2 h3 h4
  let x := (t : ℤ)+4-2*k
  calc
    _ = (c0 t + c1 t * fall 1 x + c2 t * fall 2 x + c3 t * fall 3 x +
          c4 t * fall 4 x) * term (t+4) k := by
      simp only [x, b1, b2, b3, b4, add_mul, mul_assoc, h1, h2, h3, h4]
    _ = _ := by
      have hh := horiz (t+4) k
      rw [he] at hh
      dsimp only [x]
      rw [cert]
      unfold G
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination -(R t ((k : ℤ)+1)) * hh

private lemma pad (n m : ℕ) (h : n < m) : W n = ∑ k ∈ range m, term n k := by
  apply sum_subset (range_mono h)
  intro k _ hk
  simp only [mem_range] at hk
  simp [term, Nat.choose_eq_zero_of_lt (show n < k by omega)]

private lemma relation (t : ℕ) :
    c0 t * W (t+4) + b1 t * W (t+3) + b2 t * W (t+2) +
      b3 t * W (t+1) + b4 t * W t = 0 := by
  rw [pad (t+4) (t+5) (by omega), pad (t+3) (t+5) (by omega),
      pad (t+2) (t+5) (by omega), pad (t+1) (t+5) (by omega), pad t (t+5) (by omega)]
  simp only [mul_sum, ← sum_add_distrib, pointwise, sum_range_sub]
  simp [G, term]

private lemma recur_eq (t : ℕ) :
    recur t (W t) (W (t+1)) (W (t+2)) (W (t+3)) = W (t+4) := by
  have hn : 0 < c0 t := by unfold c0; positivity
  have h : -(b1 t * W (t+3) + b2 t * W (t+2) + b3 t * W (t+1) + b4 t * W t) =
      c0 t * W (t+4) := by linear_combination -relation t
  unfold recur
  rw [h, Int.mul_ediv_cancel_left _ (ne_of_gt hn)]

-- At index k, total stops just before W(k). The numerator a carries
-- (-50)^k * S0(-50,k), so the two sides of delta have the same scale.

private structure State where
  v : ℤ
  v' : ℤ
  t : ℤ
  t' : ℤ
  a : ℤ
  w₀ : ℤ
  w₁ : ℤ
  w₂ : ℤ
  w₃ : ℤ
  total : ℤ
  pow : ℤ

private def start : State := ⟨1, 4, 1, 1, 0, 1, 1, -15, -143, 0, 1⟩

private def step (k : ℕ) (s : State) : State :=
  let z : ℤ := k
  let u := s.v * (s.t * s.t)
  ⟨s.v', ((2*z+3)*4*s.v' - (z+1)*12*s.v) / (z+2),
   s.t', ((2*z+3)*s.t' - (z+1)*5*s.t) / (z+2),
   -50 * (s.a + u), s.w₁, s.w₂, s.w₃, recur k s.w₀ s.w₁ s.w₂ s.w₃,
   s.total + s.w₀, -50 * s.pow⟩

private def delta (s : State) : ℤ :=
  s.a - s.pow * s.total

private def test (p : ℕ) (s : State) : Bool :=
  if 600 < p ∧ Nat.gcd p (Nat.factorial 49) = 1 then delta s % ((p : ℤ)^2) == 0 else true

private def sweep : ℕ → ℕ → State → Bool
  | 0, _, _ => true
  | r+1, k, s =>
    let t := step k s
    test (k+1) t && sweep r (k+1) t

private def Valid (k : ℕ) (s : State) : Prop :=
  s.v = T k 4 1 ∧ s.v' = T (k+1) 4 1 ∧
  s.t = T k 1 (-1) ∧ s.t' = T (k+1) 1 (-1) ∧
  (s.a : ℚ) = (-50 : ℚ)^k * S0 (-50) k ∧
  s.w₀ = W k ∧ s.w₁ = W (k+1) ∧ s.w₂ = W (k+2) ∧ s.w₃ = W (k+3) ∧
  s.total = (∑ i ∈ range k, W i) ∧ s.pow = (-50)^k

private lemma initial : Valid 0 start := by
  have h : W 0 = 1 ∧ W 1 = 1 ∧ W 2 = -15 ∧ W 3 = -143 := by decide +kernel
  simp [Valid, start, T_zero, T_one, S0, h.1, h.2.1, h.2.2.1, h.2.2.2]

-- T_rec3 proves exactness of the integer division, even for negative T.
private lemma nextT (b c : ℤ) (k : ℕ) :
    ((2*(k : ℤ)+3)*b*T (k+1) b c - ((k : ℤ)+1)*(b^2-4*c)*T k b c) /
      ((k : ℤ)+2) = T (k+2) b c := by
  rw [T_rec3 b c k, sub_sub_cancel, Int.mul_ediv_cancel_left _ (by omega)]

private lemma horner (q : ℚ) (hq : q ≠ 0) (k : ℕ) :
    q * (q^k * S0 q k + (U k : ℚ)) = q^(k+1) * S0 q (k+1) := by
  rw [S0, S0, Finset.sum_range_succ, pow_succ, mul_add, mul_add]
  congr 1
  · ring
  · field_simp

private lemma advance {k : ℕ} {s : State} (hs : Valid k s) :
    Valid (k+1) (step k s) := by
  obtain ⟨hv, hv', ht, ht', ha, h₀, h₁, h₂, h₃, htot, hpow⟩ := hs
  unfold Valid
  dsimp only [step]
  refine ⟨hv', ?_, ht', ?_, ?_, h₁, h₂, h₃, ?_, ?_, ?_⟩
  · rw [hv', hv]
    simpa only [show (4 : ℤ)^2-4*1 = 12 by norm_num] using nextT 4 1 k
  · rw [ht', ht]
    simpa only [show (1 : ℤ)^2-4*(-1) = 5 by norm_num, mul_one] using nextT 1 (-1) k
  · rw [hv, ht, ← sq, show T k 4 1 * T k 1 (-1)^2 = U k from rfl]
    push_cast
    rw [ha]
    exact horner (-50) (by norm_num) k
  · rw [h₀, h₁, h₂, h₃]
    exact recur_eq k
  · rw [htot, h₀, sum_range_succ]
  · rw [hpow, pow_succ, mul_comm]

-- Clear the denominator once on both sides at the same index p.
private lemma scale {p : ℕ} {s : State} (hs : Valid p s) :
    (delta s : ℚ) =
      (-50 : ℚ)^p * (S0 (-50) p - ((∑ n ∈ range p, W n : ℤ) : ℚ)) := by
  obtain ⟨_, _, _, _, ha, _, _, _, _, htot, hpow⟩ := hs
  unfold delta
  rw [htot, hpow, Int.cast_sub, Int.cast_mul, Int.cast_pow, ha, mul_sub]
  norm_num

private lemma small {p m : ℕ} (hp : p.Prime) (hlo : 600 < p)
    (hm : 0 < m) (hm' : m ≤ 600) : Nat.Coprime p m := by
  exact hp.coprime_iff_not_dvd.mpr fun hd => (not_lt.mpr (Nat.le_of_dvd hm hd)) (by omega)

-- Every composite up to 2400 has a factor at most 49. For soundness
-- we need only the converse check that the sieve keeps every target prime.
private lemma passes {p : ℕ} (hp : p.Prime) (hlo : 600 < p) :
    Nat.gcd p (Nat.factorial 49) = 1 :=
  hp.coprime_factorial_of_lt (by omega)

private lemma test_sound {p : ℕ} {s : State} (hp : p.Prime) (hlo : 600 < p)
    (hs : Valid p s) (ht : test p s = true) :
    CongSq (S0 (-50) p) ((∑ n ∈ range p, W n : ℤ) : ℚ) p := by
  unfold test at ht
  rw [if_pos ⟨hlo, passes hp hlo⟩, beq_iff_eq] at ht
  obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero ht
  have h := scale hs
  rw [hz] at h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
  refine ⟨(z : ℚ) / ((-50 : ℚ)^p), ?_, ?_⟩
  · rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (by norm_num : (-50 : ℚ) ≠ 0)), mul_comm]
    exact h.symm
  · -- Reduction of z / (-50)^p can only remove factors from the denominator.
    have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z ((-50 : ℤ)^p))
    have hd' : ((z : ℚ) / ((-50 : ℚ)^p)).den ∣ 50^p := by
      simpa [Rat.divInt_eq_div, Int.natAbs_pow] using hd
    exact Nat.Coprime.coprime_dvd_left hd' ((small hp hlo (by decide : 0 < 50)
      (by decide)).symm.pow_left p)

private lemma sweep_sound {p : ℕ} (hp : p.Prime) (hlo : 600 < p)
    (r k : ℕ) (s : State) (hs : Valid k s) (hl : k < p) (hu : p ≤ k+r)
    (hc : sweep r k s = true) :
    CongSq (S0 (-50) p) ((∑ n ∈ range p, W n : ℤ) : ℚ) p := by
  induction r generalizing k s with
  | zero => omega
  | succ r ih =>
    rw [sweep, Bool.and_eq_true] at hc
    by_cases he : p = k+1
    · subst p
      exact test_sound hp hlo (advance hs) hc.1
    · exact ih (k+1) (step k s) (advance hs) (by omega) (by omega) hc.2

private lemma certificate : sweep 2400 0 start = true := by decide +kernel

/-- The transfer congruence, including the next 161 primes above 1200. -/
theorem extended_band (p : ℕ) (hlo : 600 < p) (hhi : p ≤ 2400) (hp : p.Prime) :
    CongSq (S0 (-50) p)
      ((∑ n ∈ range p, ∑ k ∈ range (n+1),
        (-4 : ℤ)^k * (n.choose k : ℤ)^2 * ((n-k).choose k : ℤ)^2 : ℤ) : ℚ) p :=
  sweep_sound hp hlo 2400 0 start initial (by omega) (by omega) certificate

end OMA.SumTransfer

theorem OMA.solution : OMA.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun p hlo hhi hp _ => OMA.SumTransfer.extended_band p hlo (by omega) hp
