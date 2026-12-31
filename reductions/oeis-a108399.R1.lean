import OMAStatements.S_oeis_a108399

-- Reduction oeis-a108399.R1 of A108399: Least positive k such that n^2 + k is a golden semiprime (A108540).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a108399_R1

open Finset ArithmeticFunction Real OMA.S_oeis_a108399

/- Let M = 2^m and X = M^2. For primes X < p ≤ 16X take the unique odd
   integer within one of p times the golden ratio. Compare the resulting
   set S with all odd integers Q in the corresponding interval, rounding
   its endpoints using A. Both bounds are on differences of averages
   with the denominators cleared. -/

-- Small divisors. Only divisibility and a logarithmic weight occur.
def H1 : Prop :=
  ∀ m : ℕ, 12 ≤ m →
    let M : ℕ := 2 ^ m
    let X := M ^ 2
    let A := ⌊(X : ℝ) * Real.goldenRatio / 2⌋₊
    let S := ((Ioc X (16*X)).filter Nat.Prime).image
      (fun p : ℕ => 2 * ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊ + 1)
    let Q := (Ioc (2*A) (32*A)).filter (fun t => t % 2 = 1)
    let R := fun d t : ℕ => (if d ∣ t then Real.log (t / d : ℕ) else 0)
    (∑ d ∈ Icc 1 (4*M), |(Q.card : ℝ) * (∑ t ∈ S, R d t) -
      (S.card : ℝ) * (∑ t ∈ Q, R d t)|) ≤ S.card * (Q.card : ℝ) / 2

-- Large divisors. Group by the complementary factor k, so each inner
-- sum tests cancellation of the Möbius function on proper multiples.
def H2 : Prop :=
  ∀ m : ℕ, 12 ≤ m →
    let M : ℕ := 2 ^ m
    let X := M ^ 2
    let A := ⌊(X : ℝ) * Real.goldenRatio / 2⌋₊
    let S := ((Ioc X (16*X)).filter Nat.Prime).image
      (fun p : ℕ => 2 * ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊ + 1)
    let Q := (Ioc (2*A) (32*A)).filter (fun t => t % 2 = 1)
    let C := fun k t : ℕ => (if k ∣ t ∧ 4*M < t / k then (moebius (t / k) : ℝ) * Real.log k else 0)
    (∑ k ∈ Icc 2 (8*M), |(Q.card : ℝ) * (∑ t ∈ S, C k t) -
      (S.card : ℝ) * (∑ t ∈ Q, C k t)|) ≤ S.card * (Q.card : ℝ) / 2

-- A product works on a whole interval if it passes the two endpoints.
lemma golden_from_window {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hphi : |(p : ℝ) * Real.goldenRatio - q| < 1)
    (ha : n ^ 2 < p * q) (hb : p * q < n ^ 2 + n ^ 3) :
    ∃ k : ℕ, 0 < k ∧ k < n ^ 3 ∧ IsGoldenSemiprime (n ^ 2 + k) := by
  exact ⟨p * q - n ^ 2, by omega, by omega, p, q, hp, hq, by omega, hphi⟩

lemma golden_block {n : ℕ} (a b p q : ℕ)
    (ha : a ≤ n) (hb : n ≤ b) (hp : p.Prime) (hq : q.Prime)
    (cert : b ^ 2 < p * q ∧ p * q < a ^ 2 + a ^ 3 ∧ p + 2 ≤ 2 * q ∧
      (2 * q - (p + 2)) ^ 2 < 5 * p ^ 2 ∧ 5 * p ^ 2 < (2 * q + 2 - p) ^ 2) :
    ∃ k : ℕ, 0 < k ∧ k < n ^ 3 ∧ IsGoldenSemiprime (n ^ 2 + k) := by
  obtain ⟨hl, hu, he, hs, ht⟩ := cert
  apply golden_from_window hp hq _ (lt_of_le_of_lt (Nat.pow_le_pow_left hb 2) hl)
    (hu.trans_le (Nat.add_le_add (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left ha 3)))
  have h₁ : (↑(2 * q - (p + 2)) : ℝ) ^ 2 < 5 * (p : ℝ) ^ 2 := by exact_mod_cast hs
  have h₂ : 5 * (p : ℝ) ^ 2 < (↑(2 * q + 2 - p) : ℝ) ^ 2 := by exact_mod_cast ht
  rw [Nat.cast_sub he] at h₁
  rw [Nat.cast_sub (show p ≤ 2 * q + 2 by omega)] at h₂
  push_cast at h₁ h₂
  have he' : (p : ℝ) + 2 ≤ 2 * q := by exact_mod_cast he
  have hsq : ((p : ℝ) * Real.sqrt 5) ^ 2 = 5 * p ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [← hsq] at h₁ h₂
  have h₃ := (sq_lt_sq₀ (by linarith) (by positivity)).mp h₁
  have h₄ := (sq_lt_sq₀ (by positivity) (by linarith)).mp h₂
  unfold Real.goldenRatio
  rw [abs_lt]
  constructor <;> linarith

-- Eight products cover every integer n from 2 through 10670447.
set_option maxHeartbeats 1200000 in
lemma golden_initial {n : ℕ} (hn : 1 < n) (hle : n ≤ 10670447) :
    ∃ k : ℕ, 0 < k ∧ k < n ^ 3 ∧ IsGoldenSemiprime (n ^ 2 + k) := by
  by_cases h0 : n ≤ 2
  · exact golden_block 2 2 2 3 (by omega) h0 (by norm_num) (by norm_num) (by decide)
  by_cases h1 : n ≤ 3
  · exact golden_block 3 3 3 5 (by omega) h1 (by norm_num) (by norm_num) (by decide)
  by_cases h2 : n ≤ 8
  · exact golden_block 4 8 7 11 (by omega) h2 (by norm_num) (by norm_num) (by decide)
  by_cases h3 : n ≤ 24
  · exact golden_block 9 24 19 31 (by omega) h3 (by norm_num) (by norm_num) (by decide)
  by_cases h4 : n ≤ 123
  · exact golden_block 25 123 97 157 (by omega) h4 (by norm_num) (by norm_num) (by decide)
  by_cases h5 : n ≤ 1382
  · exact golden_block 124 1382 1087 1759 (by omega) h5 (by norm_num) (by norm_num) (by decide)
  by_cases h6 : n ≤ 51424
  · exact golden_block 1383 51424 40427 65413 (by omega) h6 (by norm_num) (by norm_num) (by decide)
  exact golden_block 51425 10670447 8388587 13573019 (by omega) hle (by norm_num) (by norm_num) (by decide)

lemma golden_round {p : ℕ} (hp : 2 ≤ p) :
    let q := 2 * ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊ + 1
    |(p : ℝ) * Real.goldenRatio - q| < 1 ∧ p < q ∧ q ≤ 2 * p ∧ q % 2 = 1 := by
  let j := ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊
  have hf : (j : ℝ) ≤ (p : ℝ) * Real.goldenRatio / 2 :=
    Nat.floor_le (by have := Real.goldenRatio_pos; positivity)
  have hg : (p : ℝ) * Real.goldenRatio / 2 < (j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hi := (Real.goldenRatio_irrational.natCast_mul (show p ≠ 0 by omega)).ne_nat (2 * j)
  push_cast at hi
  have hstrict : 2 * (j : ℝ) < (p : ℝ) * Real.goldenRatio := lt_of_le_of_ne (by linarith) (Ne.symm hi)
  have h : |(p : ℝ) * Real.goldenRatio - ↑(2 * j + 1 : ℕ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨h, ?_, ?_, by omega⟩
  · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hφ : (3 : ℝ) / 2 < Real.goldenRatio := by
      unfold Real.goldenRatio
      have : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have h' : (p : ℝ) < (↑(2 * j + 1 : ℕ) : ℝ) := by
      nlinarith [(abs_lt.mp h).2]
    exact_mod_cast h'
  · have h' : (↑(2 * j + 1 : ℕ) : ℝ) < 2 * (p : ℝ) + 1 := by
      nlinarith [(abs_lt.mp h).1, Real.goldenRatio_lt_two,
        show (0 : ℝ) < p by exact_mod_cast (show 0 < p by omega)]
    have : 2 * j + 1 < 2 * p + 1 := by exact_mod_cast h'
    exact Nat.le_of_lt_succ this

lemma golden_inj {X : ℕ} (hX : 2 ≤ X) (q : ℕ → ℕ)
    (h : ∀ p ∈ (Ioc X (16*X)).filter Nat.Prime,
      |(p : ℝ) * Real.goldenRatio - q p| < 1) :
    Set.InjOn q ↑((Ioc X (16*X)).filter Nat.Prime) := by
  intro p hp r hr e
  have hp' := mem_filter.mp hp
  have hr' := mem_filter.mp hr
  have hpo := hp'.2.eq_two_or_odd
  have hro := hr'.2.eq_two_or_odd
  have hpx := (mem_Ioc.mp hp'.1).1
  have hrx := (mem_Ioc.mp hr'.1).1
  have u := h p hp
  rw [e, abs_lt] at u
  have v := abs_lt.mp (h r hr)
  rcases lt_trichotomy p r with hpr | hpr | hpr
  · have : (p : ℝ) + 2 ≤ r := by exact_mod_cast (show p + 2 ≤ r by omega)
    nlinarith [Real.one_lt_goldenRatio]
  · exact hpr
  · have : (r : ℝ) + 2 ≤ p := by exact_mod_cast (show r + 2 ≤ p by omega)
    nlinarith [Real.one_lt_goldenRatio]

-- Split the convolution of the Möbius function and the logarithm.
-- When d > 4M the complementary factor is at most 8M. At k = 1 the
-- logarithmic weight is zero, so this term can be dropped entirely.
lemma golden_hyperbola {M t : ℕ} (hM : 0 < M) (ht : 0 < t) (hu : t ≤ 32 * M ^ 2) :
    Λ t =
      (∑ d ∈ Icc 1 (4*M), (moebius d : ℝ) *
        (if d ∣ t then Real.log (t / d : ℕ) else 0)) +
      ∑ k ∈ Icc 2 (8*M), if k ∣ t ∧ 4*M < t / k
        then (moebius (t / k) : ℝ) * Real.log k else 0 := by
  have hr : (t.divisors.filter fun d => d ≤ 4*M) =
      ((Icc 1 (4*M)).filter fun d => d ∣ t) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    have := fun h : d ∣ t => Nat.pos_of_dvd_of_pos h ht
    omega
  have hc : (t.divisors.filter fun k => 2 ≤ k ∧ 4*M < t / k) =
      ((Icc 2 (8*M)).filter fun k => k ∣ t ∧ 4*M < t / k) := by
    ext k
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    have hk (hd : k ∣ t) (hd' : 4*M < t / k) : k ≤ 8*M := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*M by omega)
      calc
        4*M*k ≤ t / k * k := Nat.mul_le_mul_right _ hd'.le
        _ = t := Nat.div_mul_cancel hd
        _ ≤ 32 * M ^ 2 := hu
        _ = 4*M*(8*M) := by ring
    by_cases hd : k ∣ t
    · by_cases hk' : 4*M < t / k
      · have := hk hd hk'
        omega
      · simp [hk']
    · simp [hd]
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
  calc
    _ = (∑ a ∈ t.divisorsAntidiagonal, if a.1 ≤ 4*M then
          (moebius a.1 : ℝ) * Real.log a.2 else 0) +
        ∑ a ∈ t.divisorsAntidiagonal, if 2 ≤ a.2 ∧ 4*M < a.1 then
          (moebius a.1 : ℝ) * Real.log a.2 else 0 := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun a ha => ?_
            by_cases h : a.1 ≤ 4*M
            · simp [h, not_lt.mpr h]
            · by_cases hk : 2 ≤ a.2
              · simp [h, hk, lt_of_not_ge h]
              · have hv : a.2 = 0 ∨ a.2 = 1 := by omega
                rcases hv with hv | hv <;> simp [hv]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun d k => if d ≤ 4*M then
            (moebius d : ℝ) * Real.log k else 0),
          Nat.sum_divisorsAntidiagonal' (fun d k => if 2 ≤ k ∧ 4*M < d then
            (moebius d : ℝ) * Real.log k else 0)]
      simp only [← sum_filter, hr, hc, mul_ite, mul_zero]

-- Sum the identity in the two different orders.
lemma golden_expand {M : ℕ} (hM : 0 < M) {S : Finset ℕ}
    (ht : ∀ t ∈ S, 0 < t ∧ t ≤ 32 * M ^ 2) :
    let R := fun d t : ℕ => (if d ∣ t then Real.log (t / d : ℕ) else 0)
    let C := fun k t : ℕ => (if k ∣ t ∧ 4*M < t / k then (moebius (t / k) : ℝ) * Real.log k else 0)
    ∑ t ∈ S, Λ t =
      (∑ d ∈ Icc 1 (4*M), (moebius d : ℝ) * ∑ t ∈ S, R d t) +
      ∑ k ∈ Icc 2 (8*M), ∑ t ∈ S, C k t := by
  intro R C
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 (4*M)), sum_comm (s := Icc 2 (8*M)), ← sum_add_distrib]
  exact sum_congr rfl fun t ht' => golden_hyperbola hM (ht t ht').1 (ht t ht').2

lemma golden_deviation {M : ℕ} (hM : 0 < M) {S Q : Finset ℕ}
    (hs : ∀ t ∈ S, 0 < t ∧ t ≤ 32 * M ^ 2)
    (hq : ∀ t ∈ Q, 0 < t ∧ t ≤ 32 * M ^ 2) :
    let R := fun d t : ℕ => (if d ∣ t then Real.log (t / d : ℕ) else 0)
    let C := fun k t : ℕ => (if k ∣ t ∧ 4*M < t / k then (moebius (t / k) : ℝ) * Real.log k else 0)
    (∑ d ∈ Icc 1 (4*M), |(Q.card : ℝ) * (∑ t ∈ S, R d t) -
      (S.card : ℝ) * (∑ t ∈ Q, R d t)|) ≤ S.card * (Q.card : ℝ) / 2 →
    (∑ k ∈ Icc 2 (8*M), |(Q.card : ℝ) * (∑ t ∈ S, C k t) -
      (S.card : ℝ) * (∑ t ∈ Q, C k t)|) ≤ S.card * (Q.card : ℝ) / 2 →
    |(Q.card : ℝ) * (∑ t ∈ S, Λ t) - (S.card : ℝ) * (∑ t ∈ Q, Λ t)| ≤
      S.card * (Q.card : ℝ) := by
  intro R C hr hc
  rw [golden_expand hM hs, golden_expand hM hq]

  rw [mul_add, mul_add, add_sub_add_comm, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans ?_
  rw [← add_halves ((S.card : ℝ) * Q.card)]
  refine add_le_add (le_trans (sum_le_sum fun d _ => ?_) hr) hc
  rw [mul_left_comm, mul_left_comm (S.card : ℝ), ← mul_sub, abs_mul]
  have hm : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  exact mul_le_of_le_one_left (abs_nonneg _) hm

-- Explicit estimates to dominate the contribution from higher prime powers.
lemma golden_growth {m : ℕ} (hm : 12 ≤ m) :
    27 * m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

lemma golden_scale {m : ℕ} (hm : 12 ≤ m) :
    let M : ℕ := 2 ^ m
    let L := Real.log (32 * (M : ℝ) ^ 2)
    0 < L ∧ 39 * L ≤ M ∧ 20 * L ^ 2 ≤ 3 * M := by
  intro M L
  have hg : 27 * (m : ℝ) ^ 2 ≤ M := by exact_mod_cast golden_growth hm
  have hm' : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : L = ((5 : ℝ) + 2 * m) * Real.log 2 := by
    dsimp [L,M]
    push_cast
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hp : 0 < L := by rw [hl]; exact mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hu : L ≤ 7 / 4 * m := by nlinarith [Real.log_two_lt_d9]
  refine ⟨hp, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_le_sq₀ hp.le (show (0:ℝ) ≤ 7 / 4 * m by positivity) |>.mpr hu]

-- There is enough logarithmic prime mass in each interval (t,16t].
lemma golden_theta {m : ℕ} (hm : 12 ≤ m) (t : ℕ) (ht : (2 ^ m) ^ 2 ≤ t)
    (ht' : t ≤ 2 * (2 ^ m) ^ 2) :
    9 * (t : ℝ) < ∑ p ∈ (Ioc t (16*t)).filter Nat.Prime, Real.log p := by
  let M : ℕ := 2 ^ m
  let L := Real.log (32 * (M : ℝ) ^ 2)
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by exact Nat.succ_le_of_lt (by unfold M; positivity))
  have h₁ : (M : ℝ) ^ 2 ≤ t := by exact_mod_cast ht
  have h₂ : (t : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by exact_mod_cast ht'
  have ht0 : (1 : ℝ) ≤ t := by nlinarith
  obtain ⟨hL,hL',_⟩ := golden_scale hm
  change 0 < L at hL
  change 39 * L ≤ M at hL'
  have he : (Ioc t (16*t)).filter Nat.Prime = (16*t).primesLE \ t.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    grind
  rw [he, sum_sdiff_eq_sub (Nat.primesLE_mono (show t ≤ 16*t by omega)),
      ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
  have hlo := Chebyshev.theta_ge (16*t)
  have hhi := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (t : ℝ) by positivity)
  push_cast at hlo ⊢
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hhi
  push_cast at hhi
  have hlog : Real.log (16 * (t : ℝ)) ≤ L :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog' : Real.log (16 * (t : ℝ) + 1) ≤ 2 * L := by
    rw [show 2 * L = Real.log ((32 * (M : ℝ)^2)^2) by rw [Real.log_pow]; norm_num [L]]
    apply Real.log_le_log (by positivity)
    nlinarith [show (1 : ℝ) ≤ (M : ℝ)^2 by nlinarith,
      sq_nonneg ((M : ℝ)^2 - 1)]
  have hs : Real.sqrt (16 * (t : ℝ)) ≤ 6 * M :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hprod : 2 * Real.sqrt (16 * (t : ℝ)) * Real.log (16 * t) ≤
      2 * (6 * M : ℝ) * L :=
    mul_le_mul (by linarith) hlog (Real.log_nonneg (by linarith)) (by positivity)
  have herr : 2 * L + 2 * (6 * M : ℝ) * L ≤ (t : ℝ) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hL' (show 0 ≤ (M : ℝ) by positivity)]
  nlinarith [mul_lt_mul_of_pos_right Real.log_two_gt_d9 (show 0 < (t : ℝ) by linarith)]

lemma golden_mass {m : ℕ} (hm : 12 ≤ m) :
    let M : ℕ := 2 ^ m
    let X := M ^ 2
    2 * Real.sqrt (32 * (M : ℝ) ^ 2) * Real.log (32 * (M : ℝ) ^ 2) <
      (((Ioc X (16*X)).filter Nat.Prime).card : ℝ) / 5 := by
  intro M X
  let L := Real.log (32 * (M : ℝ) ^ 2)
  let P := (Ioc X (16*X)).filter Nat.Prime
  have hM : (0 : ℝ) < M := by unfold M; positivity
  obtain ⟨hL,_,hL'⟩ := golden_scale hm
  change 0 < L at hL
  change 20 * L ^ 2 ≤ 3 * M at hL'
  have h : 9 * (M : ℝ) ^ 2 < P.card * L := by
    have ht := golden_theta hm X (le_refl _) (show X ≤ 2 * X by omega)
    have ht' : 9 * (M : ℝ) ^ 2 < ∑ p ∈ P, Real.log p := by simpa [P,X] using ht
    apply ht'.trans_le
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => Real.log_le_log ?_ ?_
    · exact_mod_cast (mem_filter.mp hp).2.pos
    · exact_mod_cast (show p ≤ 32 * M ^ 2 from
        ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans (show 16 * X ≤ 32 * X by omega)))
  have hs : Real.sqrt (32 * (M : ℝ)^2) ≤ 6 * M :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  apply lt_of_mul_lt_mul_right _ hL.le
  change 2 * _ * L * L < ((P.card : ℝ) / 5) * L
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg L),
    mul_le_mul_of_nonneg_left hL' hM.le]

-- The reference set has at most 15A entries. Its primes alone give
-- an average von Mangoldt weight greater than 6/5.
lemma golden_reference {m A : ℕ} (hm : 12 ≤ m)
    (ha : (2 ^ m) ^ 2 ≤ 2*A) (hb : A ≤ (2 ^ m) ^ 2) :
    let Q := (Ioc (2*A) (32*A)).filter (fun t => t % 2 = 1)
    6 * (Q.card : ℝ) / 5 < ∑ t ∈ Q, Λ t := by
  intro Q
  have hA : 1 ≤ A := by
    have : 0 < (2 ^ m : ℕ) ^ 2 := by positivity
    omega
  have ht := golden_theta hm (2*A) ha (by omega)
  rw [show 16 * (2*A) = 32*A by ring] at ht
  have sub : (Ioc (2*A) (32*A)).filter Nat.Prime ⊆ Q := by
    intro t h
    obtain ⟨hl,hp⟩ := mem_filter.mp h
    have := (mem_Ioc.mp hl).1
    exact mem_filter.mpr ⟨hl,hp.eq_two_or_odd.resolve_left (by omega)⟩
  have hc : Q.card ≤ 15*A := by
    have hm' : Q.card ≤ (Ioc A (16*A)).card := by
      apply card_le_card_of_injOn (fun t => t/2 + 1)
      · intro t h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
        change t / 2 + 1 ∈ Ioc A (16*A)
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro t ht u hu he
        have ho := (mem_filter.mp ht).2
        have ho' := (mem_filter.mp hu).2
        dsimp at he
        omega
    rw [Nat.card_Ioc] at hm'
    omega
  calc
    _ ≤ 9 * (↑(2*A) : ℝ) := by
      have : (Q.card : ℝ) ≤ 15*A := by exact_mod_cast hc
      push_cast
      linarith
    _ < _ := ht
    _ = ∑ t ∈ (Ioc (2*A) (32*A)).filter Nat.Prime, Λ t := by
      exact sum_congr rfl fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)

lemma golden_transfer {a b x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hy : 6 * b / 5 < y) (he : |b * x - a * y| ≤ a * b) :
    a / 5 < x := by
  have e := (abs_le.mp he).1
  have h : b * (a / 5) < b * x := by nlinarith [mul_lt_mul_of_pos_left hy ha]
  exact lt_of_mul_lt_mul_left h hb

lemma golden_A {X : ℕ} (h : 4 ≤ X) :
    let A := ⌊(X : ℝ) * Real.goldenRatio / 2⌋₊
    X ≤ 2*A ∧ A ≤ X := by
  intro A
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast h
  have hg : (3 : ℝ) / 2 < Real.goldenRatio := by
    unfold Real.goldenRatio
    have : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hf : (A : ℝ) ≤ (X : ℝ) * Real.goldenRatio / 2 :=
    Nat.floor_le (by have := Real.goldenRatio_pos; positivity)
  have hu : (X : ℝ) * Real.goldenRatio / 2 < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have : (X : ℝ) ≤ 2 * A := by nlinarith
    exact_mod_cast this
  · have : (A : ℝ) ≤ X := by nlinarith [Real.goldenRatio_lt_two]
    exact_mod_cast this

lemma golden_detect {M : ℕ} (hM : 0 < M) {S : Finset ℕ}
    (hs : ∀ y ∈ S, 0 < y ∧ y ≤ 32 * M ^ 2)
    (hl : 2 * Real.sqrt (32 * (M : ℝ) ^ 2) * Real.log (32 * (M : ℝ) ^ 2) <
        ∑ y ∈ S, Λ y) :
    ∃ y ∈ S, y.Prime := by
  by_contra! bad
  have ht : S ⊆ (Ioc 0 ⌊32 * (M : ℝ)^2⌋₊).filter (fun y => ¬y.Prime) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs y hy).1,
      Nat.le_floor (by exact_mod_cast (hs y hy).2)⟩, bad y hy⟩
  have hx : 1 ≤ 32 * (M : ℝ)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < 32 * M ^ 2 by positivity)
  apply (not_lt_of_ge _ hl)
  calc
    _ ≤ Chebyshev.psi (32 * (M : ℝ)^2) - Chebyshev.theta (32 * (M : ℝ)^2) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)

-- The two errors together cost at most 1 in the average. The remaining
-- 1/5 exceeds the total possible contribution of higher prime powers.
lemma golden_pair (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : 12 ≤ m) :
    let X : ℕ := (2 ^ m) ^ 2
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ X < p ∧ p ≤ 16*X ∧ p < q ∧ q ≤ 2*p ∧
      |(p : ℝ) * Real.goldenRatio - q| < 1 := by
  intro X
  let M : ℕ := 2 ^ m
  let A := ⌊(X : ℝ) * Real.goldenRatio / 2⌋₊
  let P := (Ioc X (16*X)).filter Nat.Prime
  let q := fun p : ℕ => 2 * ⌊(p : ℝ) * Real.goldenRatio / 2⌋₊ + 1
  let S := P.image q
  let Q := (Ioc (2*A) (32*A)).filter (fun t => t % 2 = 1)
  have hM : 0 < M := by unfold M; positivity
  have hX : 4 ≤ X := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    exact le_trans (by decide : 4 ≤ ((2 : ℕ)^12)^2) (Nat.pow_le_pow_left this 2)
  obtain ⟨hA,hA'⟩ := golden_A hX
  have hq : ∀ p ∈ P, |(p : ℝ) * Real.goldenRatio - q p| < 1 ∧
      p < q p ∧ q p ≤ 2*p ∧ q p % 2 = 1 :=
    fun _ hp => golden_round (mem_filter.mp hp).2.two_le
  have hinj := golden_inj (X := X) (by omega) q (fun p hp => (hq p hp).1)
  have hs : ∀ t ∈ S, 0 < t ∧ t ≤ 32 * M ^ 2 := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    obtain ⟨_,ht',ht'',_⟩ := hq p hp
    change 0 < q p ∧ q p ≤ 32 * X
    omega
  have hQ : ∀ t ∈ Q, 0 < t ∧ t ≤ 32 * M ^ 2 := by
    intro t ht
    have hu := mem_Ioc.mp (mem_filter.mp ht).1
    change 0 < t ∧ t ≤ 32 * X
    change A ≤ X at hA'
    omega
  have he := golden_deviation hM hs hQ (h₁ m hm) (h₂ m hm)
  have hr := golden_reference (A := A) hm hA hA'
  have hmass := golden_mass hm
  change _ < (P.card : ℝ) / 5 at hmass
  rw [← card_image_of_injOn hinj] at hmass
  have hp0 : 0 < (S.card : ℝ) := by
    have hL := (golden_scale hm).1
    have hv : 0 ≤ 2 * Real.sqrt (32 * (M : ℝ)^2) * Real.log (32 * (M : ℝ)^2) :=
      mul_nonneg (by positivity) hL.le
    change 2 * Real.sqrt (32 * (M : ℝ)^2) * Real.log (32 * (M : ℝ)^2) < (S.card : ℝ)/5 at hmass
    linarith
  have hl := golden_transfer hp0 (show 0 ≤ (Q.card : ℝ) by positivity) hr he
  obtain ⟨t,ht,hprime⟩ := golden_detect hM hs (hmass.trans hl)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  exact ⟨p,q p,hp'',hprime,(mem_Ioc.mp hp').1,(mem_Ioc.mp hp').2,
    (hq p hp).2.1,(hq p hp).2.2.1,(hq p hp).1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108399.main := by
  intro h₁ h₂ n hn
  by_cases h : n ≤ 10670447
  · exact golden_initial hn h
  let m := Nat.log 4 n + 1
  have hm : 12 ≤ m := by
    have ht : 4^11 ≤ n := by norm_num; omega
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) ht)
  have hid : (2^m : ℕ)^2 = 4^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlow : n < (2^m : ℕ)^2 := by
    rw [hid]
    exact Nat.lt_pow_succ_log_self (by decide) n
  have hhigh : (2^m : ℕ)^2 ≤ 4*n := by
    rw [hid, show m = Nat.log 4 n + 1 from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 4 (by omega))
  obtain ⟨p,q,hp,hq,hx,hp',hl,hu,ha⟩ := golden_pair h₁ h₂ hm
  apply golden_from_window hp hq ha
  · rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (hlow.trans hx) ((hlow.trans hx).trans hl)
  · have hc : p * q ≤ 64*n * (128*n) := Nat.mul_le_mul (by omega) (by omega)
    calc
      _ ≤ _ := hc
      _ = 8192 * n^2 := by ring
      _ ≤ n * n^2 := Nat.mul_le_mul_right _ (by omega)
      _ < n^2 + n^3 := by nlinarith

end OMA.R_oeis_a108399_R1
