import OMAReductions.R_oeis_a387231_c2_R3

-- Credit: @ordinarybob

/-!
# Proof of oeis-a387231-c2.R3.H3

We prove the two-prime shifted linear sieve bound using Selberg's upper bound sieve
combined with Chebyshev's elementary prime-counting bound:

1. From `Nat.choose (2 * M) M ≤ 4 ^ M`, we obtain `(Nat.log 2 X + 1) * π(X) ≤ 20 * X`
   for all `X : ℕ`, giving `#{r prime ≤ A * T} ≤ 20 * A * T / (log_2 T + 1)`.
2. For fixed `1 ≤ u, v, j ≤ A` and sign `s = ±j`, every prime pair `(p, q)` with
   `u * p + s = v * q` and `p > A * z + A` avoids divisibility of `p * (u * p + s)`
   by every prime `ℓ ≤ z` not dividing `M = 2 * u * v * j`.
3. By Selberg's upper bound sieve over squarefree `d ≤ z` coprime to `M` with
   `ω(d) = 2^{ω_p(d)}`, `h(d) = ω(d) / d`, `g(d) = ∏_{p ∣ d} 2 / (p - 2)`, we construct
   weights `λ_d` with `λ_1 = 1`, `|λ_d| ≤ 1`, and quadratic form `Q(λ) = 1 / G(z)`.
4. Counting roots of `n * (u * n + s) ≡ 0 (mod d)` via the Chinese Remainder Theorem
   yields `S(X, z) ≤ X / G(z) + z^4`.
5. Comparing `g(p) = 2 / (p - 2) ≥ ∑_{k ≥ 1} (k + 1) / p^k` gives
   `G(z) ≥ (∑_{a ≤ Y, gcd(a, M) = 1} 1 / a)^2 ≥ c_M * (log_2 T)^2` via a dyadic
   harmonic lower bound. Multiplying by `π(A * T)` gives `E.card = O_A(T^2 / (log_2 T)^3)`,
   which beats `T^2 / (C * (log_2 T + 1)^2)` for `T > B(A, C)`.
-/

namespace OMA.P_oeis_a387231_c2_R3_H3

open Finset

-- ### Part 1: Elementary Chebyshev Upper Bound

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {N : ℕ}
    (hP : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hP a (Finset.mem_insert_self a s)
    have haD : a ∣ N := hD a (Finset.mem_insert_self a s)
    have hsD : (∏ p ∈ s, p) ∣ N :=
      ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
         (fun p hp => hD p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := hP p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (haP.coprime_iff_not_dvd).mpr
        (fun hd => hne ((hpP.eq_one_or_self_of_dvd a hd).resolve_left haP.ne_one))
    exact hcop.mul_dvd_of_dvd_of_dvd haD hsD

private lemma prime_dvd_central_binom {M p : ℕ} (hp : p.Prime) (hlo : M < p) (hhi : p ≤ 2 * M) :
    p ∣ (2 * M).choose M := by
  have hmul : (2 * M).choose M * M.factorial * M.factorial = (2 * M).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
    simpa [show 2 * M - M = M by omega] using h
  have hdvd : p ∣ (2 * M).factorial := hp.dvd_factorial.mpr hhi
  have hndvd : ¬ p ∣ M.factorial := mt hp.dvd_factorial.mp (not_le.mpr hlo)
  rw [← hmul] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hndvd
  · exact absurd h2 hndvd

private lemma dyadic_primes_bound (j : ℕ) :
    j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  set M : ℕ := 2 ^ j
  set P : Finset ℕ := (Finset.Ioc M (2 * M)).filter Nat.Prime
  have h2M : 2 * M = 2 ^ (j + 1) := by
    dsimp [M]
    rw [pow_succ, mul_comm]
  have hPeq : ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) = P := by
    simp [P, M, h2M]
  rw [hPeq]
  have hchoose_pos : 0 < (2 * M).choose M := Nat.choose_pos (by omega)
  have hchoose_le : (2 * M).choose M ≤ 2 ^ (2 * M) := by
    have hsum : ∑ i ∈ Finset.range (2 * M + 1), (2 * M).choose i = 2 ^ (2 * M) :=
      Nat.sum_range_choose (2 * M)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * M).choose M := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => ?_)
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    exact prime_dvd_central_binom hmem.2 hIoc.1 hIoc.2
  have hprod_le : (∏ p ∈ P, p) ≤ 2 ^ (2 * M) :=
    (Nat.le_of_dvd hchoose_pos hprod_dvd).trans hchoose_le
  have hpow_le : M ^ P.card ≤ ∏ p ∈ P, p := by
    calc
      M ^ P.card = ∏ _p ∈ P, M := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp =>
        le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have h2pow : 2 ^ (j * P.card) ≤ 2 ^ (2 * M) := by
    calc
      2 ^ (j * P.card) = M ^ P.card := by dsimp [M]; rw [pow_mul]
      _ ≤ 2 ^ (2 * M) := hpow_le.trans hprod_le
  have hle : j * P.card ≤ 2 * M := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  simpa [h2M] using hle

private lemma sum_two_pow_succ_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), 2 ^ (j + 1) ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have : 4 * 2 ^ (k + 1) = 8 * 2 ^ k := by ring
    omega

private lemma chebyshev_upper (X : ℕ) :
    (Nat.log 2 X + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card ≤ 20 * X := by
  by_cases hX4 : X < 4
  · interval_cases X <;> decide
  have hX : 4 ≤ X := by omega
  set k : ℕ := Nat.log 2 X
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ X)
  have h2k_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hX_lt : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  set h : ℕ := k / 2
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆
      Finset.Icc 1 (2 ^ h) ∪
        (Finset.Icc h k).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ 2 ^ h
    · left
      exact Finset.mem_Icc.mpr ⟨hIcc.1, hsmall⟩
    · right
      have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
        · have hlt : Nat.log 2 (p - 1) < k + 1 :=
            Nat.log_lt_of_lt_pow (by omega) (by omega : p - 1 < 2 ^ (k + 1))
          omega
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hmem.2⟩
        · have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
          omega
        · have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
          omega
  have hcard_le : ((Finset.Icc 1 X).filter Nat.Prime).card ≤
      2 ^ h + ∑ j ∈ Finset.Icc h k, ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
    calc
      ((Finset.Icc 1 X).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (2 ^ h) ∪
              (Finset.Icc h k).biUnion
                (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (2 ^ h)).card +
            ((Finset.Icc h k).biUnion
              (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 ^ h + ∑ j ∈ Finset.Icc h k,
            ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        have hc1 : (Finset.Icc 1 (2 ^ h)).card = 2 ^ h := by simp
        rw [hc1]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hfirst : h * 2 ^ h ≤ X := by
    have h1 : h ≤ 2 ^ h := le_of_lt Nat.lt_two_pow_self
    calc
      h * 2 ^ h ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (h + h) := (pow_add 2 h h).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ X := h2k_le
  have hsecond : h * ∑ j ∈ Finset.Icc h k,
      ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 4 * X := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.Icc h k, h * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
          ≤ ∑ j ∈ Finset.Icc h k, j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).1
      _ ≤ ∑ j ∈ Finset.Icc h k, 2 ^ (j + 1) := by
        refine Finset.sum_le_sum fun j _ => dyadic_primes_bound j
      _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ (j + 1) := by
        refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
        rw [Finset.mem_range]
        have := (Finset.mem_Icc.mp hj).2
        omega
      _ ≤ 4 * 2 ^ k := sum_two_pow_succ_le k
      _ ≤ 4 * X := Nat.mul_le_mul_left 4 h2k_le
  have hmul_h : h * ((Finset.Icc 1 X).filter Nat.Prime).card ≤ 5 * X := by
    calc
      h * ((Finset.Icc 1 X).filter Nat.Prime).card
          ≤ h * (2 ^ h + ∑ j ∈ Finset.Icc h k,
              ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left h hcard_le
      _ = h * 2 ^ h + h * ∑ j ∈ Finset.Icc h k,
              ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := Nat.mul_add _ _ _
      _ ≤ X + 4 * X := Nat.add_le_add hfirst hsecond
      _ = 5 * X := by ring
  have hk_le_4h : k + 1 ≤ 4 * h := by omega
  calc
    (k + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card
        ≤ (4 * h) * ((Finset.Icc 1 X).filter Nat.Prime).card := Nat.mul_le_mul_right _ hk_le_4h
    _ = 4 * (h * ((Finset.Icc 1 X).filter Nat.Prime).card) := by ring
    _ ≤ 4 * (5 * X) := Nat.mul_le_mul_left 4 hmul_h
    _ = 20 * X := by ring

-- ### Part 2: Multiplicative Arithmetic Functions on Squarefree Odd Integers

open Classical

private def wf (d : ℕ) : ℕ := 2 ^ d.primeFactors.card
private def hf (d : ℕ) : ℚ := (wf d : ℚ) / (d : ℚ)
private def gf (d : ℕ) : ℚ := ∏ p ∈ d.primeFactors, (2 : ℚ) / ((p : ℚ) - 2)
private def muf (d : ℕ) : ℚ := (-1 : ℚ) ^ d.primeFactors.card

private lemma prime_ge_three_of_coprime_two {d p : ℕ} (h2 : d.Coprime 2)
    (hp : p ∈ d.primeFactors) : 3 ≤ p := by
  have hinfo := Nat.mem_primeFactors.mp hp
  have hge2 : 2 ≤ p := hinfo.1.two_le
  have hne2 : p ≠ 2 := by
    intro h
    subst h
    have hd : 2 ∣ Nat.gcd d 2 := Nat.dvd_gcd hinfo.2.1 dvd_rfl
    rw [h2] at hd
    omega
  omega

private lemma wf_pos (d : ℕ) : 0 < wf d := Nat.two_pow_pos _

private lemma wf_le_self {d : ℕ} (hd : 0 < d) : wf d ≤ d := by
  unfold wf
  calc
    2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod' fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

private lemma hf_pos {d : ℕ} (hd : 0 < d) : 0 < hf d := by
  unfold hf
  have h1 : (0 : ℚ) < (wf d : ℚ) := by exact_mod_cast wf_pos d
  have h2 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  exact div_pos h1 h2

private lemma gf_pos {d : ℕ} (h2 : d.Coprime 2) : 0 < gf d := by
  unfold gf
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : 3 ≤ p := prime_ge_three_of_coprime_two h2 hp
  have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  exact div_pos (by norm_num) this

private lemma muf_sq (d : ℕ) : muf d * muf d = 1 := by
  unfold muf
  rw [← mul_pow]
  norm_num

private lemma abs_muf (d : ℕ) : |muf d| = 1 := by
  unfold muf
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ t, p) ≠ 0 :=
      (Finset.prod_pos fun p hp => (ht p hp).pos).ne'
    rw [Finset.prod_insert hat, Nat.primeFactors_mul ha.ne_zero hprod_ne,
        ha.primeFactors, ih ht]
    ext x
    simp

private lemma sum_divisors_eq_sum_powerset {d : ℕ} (hd : Squarefree d) (f : ℕ → ℚ) :
    ∑ a ∈ d.divisors, f a = ∑ s ∈ d.primeFactors.powerset, f (∏ p ∈ s, p) := by
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  refine Finset.sum_bij (fun a _ => a.primeFactors) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hd_ne
  · intro a₁ ha₁ a₂ ha₂ heq
    have hsq1 : Squarefree a₁ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha₁)
    have hsq2 : Squarefree a₂ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha₂)
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro s hs
    have hs_sub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs_sub hp)).1
    refine ⟨∏ p ∈ s, p, ?_, primeFactors_prod_of_primes hs_pr⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, hd_ne⟩
    rw [← hd_prod]
    exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs_sub
  · intro a ha
    have hsq : Squarefree a := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    rw [Nat.prod_primeFactors_of_squarefree hsq]

private lemma prod_one_add (F : Finset ℕ) (f : ℕ → ℚ) :
    ∏ p ∈ F, (1 + f p) = ∑ s ∈ F.powerset, ∏ p ∈ s, f p := by
  have h1 : ∏ p ∈ F, (1 + f p) = ∏ p ∈ F, (f p + 1) :=
    Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => by simp

private lemma sqfree_coprime_of_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  have hg_ge2 : 2 ≤ Nat.gcd a b := by omega
  let p := (Nat.gcd a b).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b)
  exact hp.not_isUnit (h p (mul_dvd_mul hpa hpb))

private lemma sum_divisors_muf {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, muf a = if d = 1 then 1 else 0 := by
  rw [sum_divisors_eq_sum_powerset hd muf]
  have h1 : ∀ s ∈ d.primeFactors.powerset, muf (∏ p ∈ s, p) = ∏ _p ∈ s, (-1 : ℚ) := by
    intro s hs
    have hs_pr : ∀ p ∈ s, p.Prime :=
      fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1
    unfold muf
    rw [primeFactors_prod_of_primes hs_pr, Finset.prod_const]
  rw [Finset.sum_congr rfl h1]
  have hprod : ∏ _p ∈ d.primeFactors, (1 + (-1 : ℚ)) =
      ∑ s ∈ d.primeFactors.powerset, ∏ _p ∈ s, (-1 : ℚ) :=
    prod_one_add d.primeFactors (fun _ => (-1 : ℚ))
  rw [← hprod]
  by_cases hd1 : d = 1
  · subst hd1
    simp
  · rw [if_neg hd1]
    have hne : d.primeFactors.Nonempty := by
      have hge2 : 2 ≤ d := by
        have := hd.ne_zero
        omega
      exact ⟨d.minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, hd.ne_zero⟩⟩
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by norm_num)

private lemma inv_hf_eq_sum_divisors_inv_gf {d : ℕ} (hd : Squarefree d) (h2 : d.Coprime 2) :
    (hf d)⁻¹ = ∑ r ∈ d.divisors, (gf r)⁻¹ := by
  rw [sum_divisors_eq_sum_powerset hd (fun r => (gf r)⁻¹)]
  have hterm : ∀ s ∈ d.primeFactors.powerset,
      (gf (∏ p ∈ s, p))⁻¹ = ∏ p ∈ s, (((p : ℚ) - 2) / 2) := by
    intro s hs
    have hs_pr : ∀ p ∈ s, p.Prime :=
      fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1
    unfold gf
    rw [primeFactors_prod_of_primes hs_pr, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [inv_div]
  rw [Finset.sum_congr rfl hterm]
  have hprod : ∏ p ∈ d.primeFactors, (1 + ((p : ℚ) - 2) / 2) =
      ∑ s ∈ d.primeFactors.powerset, ∏ p ∈ s, (((p : ℚ) - 2) / 2) :=
    prod_one_add d.primeFactors (fun p => ((p : ℚ) - 2) / 2)
  rw [← hprod]
  have hd_prod : (d : ℚ) = ∏ p ∈ d.primeFactors, (p : ℚ) := by
    have := Nat.prod_primeFactors_of_squarefree hd
    conv_lhs => rw [← this]
    push_cast
    rfl
  unfold hf wf
  rw [inv_div, hd_prod]
  have hpow : ((2 ^ d.primeFactors.card : ℕ) : ℚ) = ∏ _p ∈ d.primeFactors, (2 : ℚ) := by
    push_cast
    rw [Finset.prod_const]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have _ := prime_ge_three_of_coprime_two h2 hp
  ring

private lemma gf_div_hf_eq_sum_divisors_gf {d : ℕ} (hd : Squarefree d) (h2 : d.Coprime 2) :
    gf d / hf d = ∑ a ∈ d.divisors, gf a := by
  rw [sum_divisors_eq_sum_powerset hd gf]
  have hterm : ∀ s ∈ d.primeFactors.powerset,
      gf (∏ p ∈ s, p) = ∏ p ∈ s, ((2 : ℚ) / ((p : ℚ) - 2)) := by
    intro s hs
    have hs_pr : ∀ p ∈ s, p.Prime :=
      fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1
    unfold gf
    rw [primeFactors_prod_of_primes hs_pr]
  rw [Finset.sum_congr rfl hterm]
  have hprod : ∏ p ∈ d.primeFactors, (1 + (2 : ℚ) / ((p : ℚ) - 2)) =
      ∑ s ∈ d.primeFactors.powerset, ∏ p ∈ s, ((2 : ℚ) / ((p : ℚ) - 2)) :=
    prod_one_add d.primeFactors (fun p => (2 : ℚ) / ((p : ℚ) - 2))
  rw [← hprod]
  have hd_prod : (d : ℚ) = ∏ p ∈ d.primeFactors, (p : ℚ) := by
    have := Nat.prod_primeFactors_of_squarefree hd
    conv_lhs => rw [← this]
    push_cast
    rfl
  unfold gf hf wf
  rw [div_div_eq_mul_div, hd_prod]
  have hpow : ((2 ^ d.primeFactors.card : ℕ) : ℚ) = ∏ _p ∈ d.primeFactors, (2 : ℚ) := by
    push_cast
    rw [Finset.prod_const]
  rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp3 : 3 ≤ p := prime_ge_three_of_coprime_two h2 hp
  have hpq : (p : ℚ) - 2 ≠ 0 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  field_simp [hpq]
  ring

private lemma primeFactors_lcm_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  constructor
  · ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors, ne_eq, Nat.lcm_eq_zero_iff, ha, hb,
      or_self, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hmul : p ∣ a * b := hdvd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
      rcases hp.dvd_mul.mp hmul with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩
  · ext p
    have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
    simp only [Finset.mem_inter, Nat.mem_primeFactors, ne_eq, ha, hb, hg,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      exact ⟨⟨hp, hdvd.trans (Nat.gcd_dvd_left a b)⟩, ⟨hp, hdvd.trans (Nat.gcd_dvd_right a b)⟩⟩
    · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hp, Nat.dvd_gcd h1 h2⟩

private lemma hf_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hf (Nat.lcm a b) = hf a * hf b * (hf (Nat.gcd a b))⁻¹ := by
  obtain ⟨hl, hg⟩ := primeFactors_lcm_gcd ha hb
  have hwf : wf (Nat.lcm a b) * wf (Nat.gcd a b) = wf a * wf b := by
    unfold wf
    rw [hl, hg, ← pow_add, ← pow_add, Finset.card_union_add_card_inter]
  have hlg : Nat.lcm a b * Nat.gcd a b = a * b := Nat.lcm_mul_gcd a b
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hhg_ne : hf (Nat.gcd a b) ≠ 0 := (hf_pos hg_pos).ne'
  have hwf_q : (wf (Nat.lcm a b) : ℚ) * (wf (Nat.gcd a b) : ℚ) = (wf a : ℚ) * (wf b : ℚ) := by
    exact_mod_cast hwf
  have hlg_q : (Nat.lcm a b : ℚ) * (Nat.gcd a b : ℚ) = (a : ℚ) * (b : ℚ) := by
    exact_mod_cast hlg
  have hmul : hf (Nat.lcm a b) * hf (Nat.gcd a b) = hf a * hf b := by
    unfold hf
    rw [div_mul_div_comm, div_mul_div_comm, hwf_q, hlg_q]
  calc
    hf (Nat.lcm a b) = (hf (Nat.lcm a b) * hf (Nat.gcd a b)) * (hf (Nat.gcd a b))⁻¹ := by
      rw [mul_inv_cancel_right₀ hhg_ne]
    _ = hf a * hf b * (hf (Nat.gcd a b))⁻¹ := by rw [hmul]

private lemma gf_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    gf (a * b) = gf a * gf b := by
  unfold gf
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 := Nat.mem_primeFactors.mp hpa
  have h2 := Nat.mem_primeFactors.mp hpb
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd h1.2.1 h2.2.1
  rw [hcop] at hd
  exact h1.1.not_dvd_one hd

private lemma muf_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    muf (a * b) = muf a * muf b := by
  unfold muf
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint, pow_add]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 := Nat.mem_primeFactors.mp hpa
  have h2 := Nat.mem_primeFactors.mp hpb
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd h1.2.1 h2.2.1
  rw [hcop] at hd
  exact h1.1.not_dvd_one hd

private lemma wf_lcm_le_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    wf (Nat.lcm a b) ≤ wf a * wf b := by
  obtain ⟨hl, _⟩ := primeFactors_lcm_gcd ha hb
  unfold wf
  rw [hl, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Finset.card_union_le _ _)

-- ### Part 3: Selberg's Upper Bound Sieve

private lemma selberg_weights (M z : ℕ) (hM2 : 2 ∣ M) (hz : 1 ≤ z) :
    let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M)
    let G := ∑ r ∈ D, gf r
    0 < G ∧ ∃ lam : ℕ → ℚ,
      lam 1 = 1 ∧
      (∀ d ∈ D, |lam d| ≤ 1) ∧
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂) = 1 / G := by
  intro D G
  have h1D : 1 ∈ D := by
    dsimp [D]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left M⟩
  have hD_info : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ d.Coprime M ∧ d.Coprime 2 := by
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    have hIcc := Finset.mem_Icc.mp hmem.1
    exact ⟨hIcc.1, hIcc.2, hmem.2.1, hmem.2.2, hmem.2.2.coprime_dvd_right hM2⟩
  have hD_dvd : ∀ m ∈ D, ∀ d, d ∣ m → d ∈ D := by
    intro m hm d hdm
    obtain ⟨hm1, hmz, hmsq, hmM, _⟩ := hD_info m hm
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
    dsimp [D]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd_pos, hd_le.trans hmz⟩, hmsq.squarefree_of_dvd hdm, hmM.coprime_dvd_left hdm⟩
  have hG_pos : 0 < G := by
    dsimp [G]
    exact Finset.sum_pos (fun r hr => gf_pos (hD_info r hr).2.2.2.2) ⟨1, h1D⟩
  let y : ℕ → ℚ := fun r => muf r * gf r / G
  let lam : ℕ → ℚ := fun d =>
    (hf d)⁻¹ * ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m
  refine ⟨hG_pos, lam, ?_, ?_, ?_⟩
  · -- lam 1 = 1
    dsimp [lam, y]
    have hhf1 : hf 1 = 1 := by
      unfold hf wf
      simp
    have hf1 : D.filter (fun m => 1 ∣ m) = D := by
      ext m
      simp
    rw [hhf1, inv_one, one_mul, hf1]
    have hterm : ∀ m ∈ D, muf (m / 1) * (muf m * gf m / G) = gf m / G := by
      intro m _
      rw [Nat.div_one, mul_div_assoc', ← mul_assoc, muf_sq, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hG_pos.ne'
  · -- ∀ d ∈ D, |lam d| ≤ 1
    intro d hd
    obtain ⟨hd1, _, hdsq, hdM, hd2⟩ := hD_info d hd
    have hd_pos : 0 < d := hd1
    let Fm : Finset ℕ := D.filter (fun m => d ∣ m)
    have hlam_eq : lam d = (muf d / G) * ((gf d / hf d) * ∑ m ∈ Fm, gf (m / d)) := by
      dsimp [lam, y, Fm]
      have hterm : ∀ m ∈ D.filter (fun m => d ∣ m),
          muf (m / d) * (muf m * gf m / G) = muf d * gf d / G * gf (m / d) := by
        intro m hm
        have hmD := (Finset.mem_filter.mp hm).1
        have hdm := (Finset.mem_filter.mp hm).2
        obtain ⟨hm1, _, hmsq, _, _⟩ := hD_info m hmD
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hq_pos : 0 < m / d := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [h0, mul_zero] at hmul
          omega
        have hcop : d.Coprime (m / d) :=
          sqfree_coprime_of_mul (hmul.symm ▸ hmsq)
        have hmu_m : muf m = muf d * muf (m / d) := by
          conv_lhs => rw [← hmul]
          exact muf_mul_of_coprime hd_pos.ne' hq_pos.ne' hcop
        have hgf_m : gf m = gf d * gf (m / d) := by
          conv_lhs => rw [← hmul]
          exact gf_mul_of_coprime hd_pos.ne' hq_pos.ne' hcop
        rw [hmu_m, hgf_m]
        have hsq1 : muf (m / d) * muf (m / d) = 1 := muf_sq (m / d)
        calc
          muf (m / d) * (muf d * muf (m / d) * (gf d * gf (m / d)) / G)
              = (muf (m / d) * muf (m / d)) * (muf d * gf d / G * gf (m / d)) := by ring
          _ = muf d * gf d / G * gf (m / d) := by rw [hsq1, one_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      ring
    rw [hlam_eq, gf_div_hf_eq_sum_divisors_gf hdsq hd2]
    have hsum_le : (∑ a ∈ d.divisors, gf a) * (∑ m ∈ Fm, gf (m / d)) ≤ G := by
      rw [Finset.sum_mul_sum]
      have hterm2 : ∀ x ∈ d.divisors ×ˢ Fm, gf x.1 * gf (x.2 / d) = gf (x.1 * (x.2 / d)) := by
        intro x hx
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        have ha_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hxa
        have ha_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos ha_dvd hd_pos
        have hmD := (Finset.mem_filter.mp hxm).1
        have hdm := (Finset.mem_filter.mp hxm).2
        obtain ⟨hm1, _, hmsq, _, _⟩ := hD_info x.2 hmD
        have hmul : d * (x.2 / d) = x.2 := Nat.mul_div_cancel' hdm
        have hq_pos : 0 < x.2 / d := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [h0, mul_zero] at hmul
          omega
        have hcop_dm : d.Coprime (x.2 / d) := sqfree_coprime_of_mul (hmul.symm ▸ hmsq)
        have hcop_am : x.1.Coprime (x.2 / d) := hcop_dm.coprime_dvd_left ha_dvd
        exact (gf_mul_of_coprime ha_pos.ne' hq_pos.ne' hcop_am).symm
      rw [← Finset.sum_product']
      rw [Finset.sum_congr rfl hterm2]
      let φ : ℕ × ℕ → ℕ := fun x => x.1 * (x.2 / d)
      have hmaps : ∀ x ∈ d.divisors ×ˢ Fm, φ x ∈ D := by
        intro x hx
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        have ha_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hxa
        have hmD := (Finset.mem_filter.mp hxm).1
        have hdm := (Finset.mem_filter.mp hxm).2
        have hdvd_m : φ x ∣ x.2 := by
          dsimp [φ]
          conv_rhs => rw [← Nat.mul_div_cancel' hdm]
          exact mul_dvd_mul_right ha_dvd (x.2 / d)
        exact hD_dvd x.2 hmD (φ x) hdvd_m
      have hinj : Set.InjOn φ ↑(d.divisors ×ˢ Fm) := by
        intro x hx y hy hxy
        obtain ⟨hxa, hxm⟩ := Finset.mem_product.mp hx
        obtain ⟨hya, hym⟩ := Finset.mem_product.mp hy
        have ha_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hxa
        have hb_dvd : y.1 ∣ d := Nat.dvd_of_mem_divisors hya
        have hmD := (Finset.mem_filter.mp hxm).1
        have hdm := (Finset.mem_filter.mp hxm).2
        have hmD' := (Finset.mem_filter.mp hym).1
        have hdm' := (Finset.mem_filter.mp hym).2
        have hcop_x : d.Coprime (x.2 / d) :=
          sqfree_coprime_of_mul ((Nat.mul_div_cancel' hdm).symm ▸ (hD_info x.2 hmD).2.2.1)
        have hcop_y : d.Coprime (y.2 / d) :=
          sqfree_coprime_of_mul ((Nat.mul_div_cancel' hdm').symm ▸ (hD_info y.2 hmD').2.2.1)
        have hgcd_x : Nat.gcd (φ x) d = x.1 := by
          dsimp [φ]
          have h1 : Nat.gcd (x.1 * (x.2 / d)) d = Nat.gcd x.1 d :=
            Nat.Coprime.gcd_mul_right_cancel x.1 hcop_x.symm
          rw [h1, Nat.gcd_eq_left ha_dvd]
        have hgcd_y : Nat.gcd (φ y) d = y.1 := by
          dsimp [φ]
          have h1 : Nat.gcd (y.1 * (y.2 / d)) d = Nat.gcd y.1 d :=
            Nat.Coprime.gcd_mul_right_cancel y.1 hcop_y.symm
          rw [h1, Nat.gcd_eq_left hb_dvd]
        have h1eq : x.1 = y.1 := by rw [← hgcd_x, hxy, hgcd_y]
        have ha_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos ha_dvd hd_pos
        have hqeq : x.2 / d = y.2 / d := by
          dsimp [φ] at hxy
          rw [h1eq] at hxy
          exact Nat.eq_of_mul_eq_mul_left (h1eq ▸ ha_pos) hxy
        have h2eq : x.2 = y.2 := by
          rw [← Nat.mul_div_cancel' hdm, ← Nat.mul_div_cancel' hdm', hqeq]
        exact Prod.ext h1eq h2eq
      calc
        ∑ x ∈ d.divisors ×ˢ Fm, gf (φ x)
            = ∑ r ∈ (d.divisors ×ˢ Fm).image φ, gf r :=
          (Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm
        _ ≤ ∑ r ∈ D, gf r := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => le_of_lt (gf_pos (hD_info r hr).2.2.2.2))
          intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          exact hmaps x hx
    have hnonneg : 0 ≤ (∑ a ∈ d.divisors, gf a) * (∑ m ∈ Fm, gf (m / d)) := by
      refine mul_nonneg ?_ ?_
      · exact Finset.sum_nonneg fun a ha =>
          le_of_lt (gf_pos (hd2.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)))
      · refine Finset.sum_nonneg fun m hm => ?_
        have hmD := (Finset.mem_filter.mp hm).1
        have hdm := (Finset.mem_filter.mp hm).2
        have hq_dvd : m / d ∣ m := ⟨d, by rw [mul_comm, Nat.mul_div_cancel' hdm]⟩
        exact le_of_lt (gf_pos ((hD_info m hmD).2.2.2.2.coprime_dvd_left hq_dvd))
    rw [abs_mul, abs_div, abs_muf, abs_of_pos hG_pos, abs_of_nonneg hnonneg, one_div_mul_eq_div]
    exact (div_le_one hG_pos).mpr hsum_le
  · -- Quadratic form Q(lam) = 1 / G
    have hlin : ∀ r ∈ D, ∑ d ∈ D.filter (fun d => r ∣ d), lam d * hf d = y r := by
      intro r hr
      have hterm_d : ∀ d ∈ D.filter (fun d => r ∣ d),
          lam d * hf d = ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m := by
        intro d hd
        have hdD := (Finset.mem_filter.mp hd).1
        have hne : hf d ≠ 0 := (hf_pos (hD_info d hdD).1).ne'
        dsimp [lam]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [Finset.sum_congr rfl hterm_d]
      -- Swap sum over d (r ∣ d) and m (d ∣ m)
      have hswap :
          ∑ d ∈ D.filter (fun d => r ∣ d), ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m =
          ∑ m ∈ D.filter (fun m => r ∣ m), (∑ a ∈ (m / r).divisors, muf a) * y m := by
        -- Rewrite via sigma/product on D ×ˢ D with indicator
        have hL :
            ∑ d ∈ D.filter (fun d => r ∣ d), ∑ m ∈ D.filter (fun m => d ∣ m), muf (m / d) * y m =
            ∑ d ∈ D, ∑ m ∈ D, if r ∣ d ∧ d ∣ m then muf (m / d) * y m else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hrd : r ∣ d
          · rw [if_pos hrd, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => by simp [hrd]
          · rw [if_neg hrd]
            symm
            exact Finset.sum_eq_zero fun m _ => by simp [hrd]
        have hR :
            ∑ m ∈ D.filter (fun m => r ∣ m), (∑ a ∈ (m / r).divisors, muf a) * y m =
            ∑ m ∈ D, ∑ d ∈ D, if r ∣ d ∧ d ∣ m then muf (m / d) * y m else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => ?_
          by_cases hrm : r ∣ m
          · rw [if_pos hrm, Finset.sum_mul]
            rw [← Finset.sum_filter]
            obtain ⟨hm1, _, _, _, _⟩ := hD_info m hm
            obtain ⟨hr1, _, _, _, _⟩ := hD_info r hr
            have hq_ne : m / r ≠ 0 := by
              have hmul := Nat.mul_div_cancel' hrm
              intro h0; rw [h0, mul_zero] at hmul; omega
            refine Finset.sum_bij (fun a _ => m / a) ?_ ?_ ?_ ?_
            · intro a ha
              have ha_dvd : a ∣ m / r := Nat.dvd_of_mem_divisors ha
              have ha_dvd_m : a ∣ m := dvd_trans ha_dvd ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              have hd_dvd_m : m / a ∣ m := Nat.div_dvd_of_dvd ha_dvd_m
              have hr_dvd_d : r ∣ m / a := by
                obtain ⟨c, hc⟩ := ha_dvd
                refine ⟨c, ?_⟩
                have h1 : a * (r * c) = m := by
                  calc
                    a * (r * c) = r * (a * c) := by ring
                    _ = r * (m / r) := by rw [← hc]
                    _ = m := Nat.mul_div_cancel' hrm
                have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_m hm1
                exact Nat.div_eq_of_eq_mul_right ha_pos h1.symm
              exact Finset.mem_filter.mpr ⟨hD_dvd m hm (m / a) hd_dvd_m, hr_dvd_d, hd_dvd_m⟩
            · intro a₁ ha₁ a₂ ha₂ heq
              have h1 : a₁ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors ha₁)
                ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              have h2 : a₂ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors ha₂)
                ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              have hd_pos : 0 < m / a₁ := by
                have hmul := Nat.mul_div_cancel' h1
                refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hmul; omega
              have hmul1 : a₁ * (m / a₁) = m := Nat.mul_div_cancel' h1
              have hmul2 : a₂ * (m / a₂) = m := Nat.mul_div_cancel' h2
              rw [heq] at hmul1
              have : a₁ * (m / a₂) = a₂ * (m / a₂) := hmul1.trans hmul2.symm
              exact Nat.eq_of_mul_eq_mul_right (heq ▸ hd_pos) this
            · intro d hd
              have hmem := Finset.mem_filter.mp hd
              have hrd := hmem.2.1
              have hdm := hmem.2.2
              refine ⟨m / d, ?_, ?_⟩
              · rw [Nat.mem_divisors]
                refine ⟨?_, hq_ne⟩
                obtain ⟨c, hc⟩ := hrd
                refine ⟨c, ?_⟩
                have hd_pos : 0 < d := (hD_info d hmem.1).1
                have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
                have h1 : r * ((m / d) * c) = m := by
                  calc
                    r * ((m / d) * c) = (r * c) * (m / d) := by ring
                    _ = d * (m / d) := by rw [← hc]
                    _ = m := hmul
                exact Nat.div_eq_of_eq_mul_right hr1 h1.symm
              · exact Nat.div_div_self hdm (by omega)
            · intro a ha
              have ha_dvd : a ∣ m := dvd_trans (Nat.dvd_of_mem_divisors ha)
                ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
              rw [Nat.div_div_self ha_dvd (by omega)]
          · rw [if_neg hrm]
            symm
            exact Finset.sum_eq_zero fun d _ => by
              rw [if_neg]
              rintro ⟨hrd, hdm⟩
              exact hrm (dvd_trans hrd hdm)
        rw [hL, Finset.sum_comm, ← hR]
      rw [hswap]
      have hterm_m : ∀ m ∈ D.filter (fun m => r ∣ m),
          (∑ a ∈ (m / r).divisors, muf a) * y m = if m = r then y r else 0 := by
        intro m hm
        have hmD := (Finset.mem_filter.mp hm).1
        have hrm := (Finset.mem_filter.mp hm).2
        have hq_dvd : m / r ∣ m := ⟨r, by rw [mul_comm, Nat.mul_div_cancel' hrm]⟩
        have hq_sq : Squarefree (m / r) := (hD_info m hmD).2.2.1.squarefree_of_dvd hq_dvd
        rw [sum_divisors_muf hq_sq]
        have hiff : m / r = 1 ↔ m = r := by
          constructor
          · intro h1
            have := Nat.mul_div_cancel' hrm
            rw [h1, mul_one] at this
            exact this.symm
          · intro h1
            subst h1
            exact Nat.div_self (hD_info m hmD).1
        by_cases hmr : m = r
        · rw [if_pos (hiff.mpr hmr), if_pos hmr, one_mul, hmr]
        · rw [if_neg (mt hiff.mp hmr), if_neg hmr, zero_mul]
      rw [Finset.sum_congr rfl hterm_m, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩)]
    -- Expand Q(lam)
    have hexpand :
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂) =
        ∑ r ∈ D, (gf r)⁻¹ * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hf d) ^ 2 := by
      have hstep1 :
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂) =
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then (gf r)⁻¹ * (lam d₁ * hf d₁) * (lam d₂ * hf d₂) else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
        obtain ⟨h1p, _, h1sq, _, h12⟩ := hD_info d₁ hd₁
        obtain ⟨h2p, _, _, _, _⟩ := hD_info d₂ hd₂
        rw [hf_lcm (by omega) (by omega)]
        have hgsq : Squarefree (Nat.gcd d₁ d₂) := h1sq.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
        have hg2 : (Nat.gcd d₁ d₂).Coprime 2 := h12.coprime_dvd_left (Nat.gcd_dvd_left d₁ d₂)
        rw [inv_hf_eq_sum_divisors_inv_gf hgsq hg2, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
        rw [← Finset.sum_filter]
        have hfilt : D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
          ext r
          rw [Finset.mem_filter, Nat.mem_divisors]
          have hg_ne : Nat.gcd d₁ d₂ ≠ 0 := Nat.gcd_ne_zero_left (by omega)
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨Nat.dvd_gcd h1 h2, hg_ne⟩
          · rintro ⟨hrg, _⟩
            have h1 : r ∣ d₁ := hrg.trans (Nat.gcd_dvd_left d₁ d₂)
            have h2 : r ∣ d₂ := hrg.trans (Nat.gcd_dvd_right d₁ d₂)
            exact ⟨hD_dvd d₁ hd₁ r h1, h1, h2⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hstep1]
      trans ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if r ∣ d₁ ∧ r ∣ d₂ then (gf r)⁻¹ * (lam d₁ * hf d₁) * (lam d₂ * hf d₂) else 0
      · trans ∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then (gf r)⁻¹ * (lam d₁ * hf d₁) * (lam d₂ * hf d₂) else 0
        · exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases hr1 : r ∣ d₁
        · rw [if_pos hr1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases hr2 : r ∣ d₂
          · rw [if_pos hr2, if_pos ⟨hr1, hr2⟩]; ring
          · rw [if_neg hr2, if_neg (by tauto), mul_zero]
        · rw [if_neg hr1, Finset.sum_eq_zero (fun _ _ => by simp [hr1])]
    rw [hexpand]
    have hfin : ∀ r ∈ D,
        (gf r)⁻¹ * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hf d) ^ 2 = gf r / G ^ 2 := by
      intro r hr
      rw [hlin r hr]
      dsimp [y]
      have hgf_ne : gf r ≠ 0 := (gf_pos (hD_info r hr).2.2.2.2).ne'
      have hmu2 : muf r ^ 2 = 1 := by rw [sq, muf_sq]
      rw [div_pow, mul_pow, hmu2, one_mul]
      field_simp [hgf_ne, hG_pos.ne']
    rw [Finset.sum_congr rfl hfin, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']

-- ### Part 4: Counting Roots of `n * (u * n + s) ≡ 0 (mod d)` via CRT

private def linPoly (u : ℕ) (s : ℤ) (n : ℕ) : ℤ :=
  (n : ℤ) * ((u : ℤ) * (n : ℤ) + s)

private lemma zmod_root_count_prime {p u : ℕ} {s : ℤ} [NeZero p] (hp : p.Prime)
    (hpu : ¬ p ∣ u) (hps : ¬ (p : ℤ) ∣ s) :
    (Finset.univ.filter fun x : ZMod p => x * ((u : ZMod p) * x + (s : ZMod p)) = 0).card = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h
    exact hpu ((ZMod.natCast_eq_zero_iff u p).mp h)
  have hs0 : (s : ZMod p) ≠ 0 := by
    intro h
    exact hps ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  let r : ZMod p := -((s : ZMod p) * (u : ZMod p)⁻¹)
  have hr0 : r ≠ 0 := by
    dsimp [r]
    simp [hs0, hu0]
  have hset : (Finset.univ.filter fun x : ZMod p =>
      x * ((u : ZMod p) * x + (s : ZMod p)) = 0) = {0, r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        have h1 : (u : ZMod p) * x = -(s : ZMod p) := eq_neg_of_add_eq_zero_left h
        have h2 := congrArg (fun t => (u : ZMod p)⁻¹ * t) h1
        simp only [inv_mul_cancel_left₀ hu0] at h2
        dsimp [r]
        rw [h2]
        ring
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        dsimp [r]
        rw [mul_neg, mul_comm (u : ZMod p), mul_assoc, inv_mul_cancel₀ hu0, mul_one, neg_add_cancel]
  rw [hset, Finset.card_pair hr0.symm]

private lemma zmod_filter_card_congr {a b u : ℕ} {s : ℤ} [NeZero a] [NeZero b] (h : a = b) :
    (Finset.univ.filter fun x : ZMod a => x * ((u : ZMod a) * x + (s : ZMod a)) = 0).card =
    (Finset.univ.filter fun x : ZMod b => x * ((u : ZMod b) * x + (s : ZMod b)) = 0).card := by
  subst h
  rfl

private lemma zmod_root_count_sqfree {d u : ℕ} {s : ℤ} [hd0 : NeZero d] (hd : Squarefree d)
    (hdu : d.Coprime u) (hds : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ s) :
    (Finset.univ.filter fun x : ZMod d => x * ((u : ZMod d) * x + (s : ZMod d)) = 0).card = wf d := by
  induction hn : d.primeFactors.card generalizing d hd0 with
  | zero =>
    have hd_ne : d ≠ 0 := hd.ne_zero
    have hd1 : d = 1 := by
      by_contra hne
      have hge2 : 2 ≤ d := by omega
      have hm : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, hd_ne⟩
      have hpos : 0 < d.primeFactors.card := Finset.card_pos.mpr ⟨_, hm⟩
      omega
    subst hd1
    unfold wf
    have hfilt : (Finset.univ.filter fun x : ZMod 1 =>
        x * ((u : ZMod 1) * x + (s : ZMod 1)) = 0) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro x _
      rw [Subsingleton.elim x 0, zero_mul]
    rw [hfilt, Finset.card_univ, ZMod.card]
    simp
  | succ k ih =>
    have hnonempty : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hnonempty
    have hp_info := Nat.mem_primeFactors.mp hp_mem
    have hp : p.Prime := hp_info.1
    have hpd : p ∣ d := hp_info.2.1
    let d' : ℕ := d / p
    have hmul : p * d' = d := Nat.mul_div_cancel' hpd
    have hsq' : Squarefree d' := hd.squarefree_of_dvd ⟨p, by rw [mul_comm, hmul]⟩
    have hd'_ne : d' ≠ 0 := hsq'.ne_zero
    have hcop : p.Coprime d' := sqfree_coprime_of_mul (hmul.symm ▸ hd)
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hp.ne_zero hd'_ne, hp.primeFactors]
      ext q; simp
    have hp_not_d' : p ∉ d'.primeFactors := by
      intro hmem
      have hpd' : p ∣ d' := (Nat.mem_primeFactors.mp hmem).2.1
      have h1 : p ∣ Nat.gcd p d' := Nat.dvd_gcd dvd_rfl hpd'
      rw [hcop] at h1
      exact hp.not_dvd_one h1
    have hk' : d'.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d'] at hn
      omega
    have hpu : ¬ p ∣ u := by
      intro hdiv
      have := Nat.dvd_gcd hpd hdiv
      rw [hdu] at this
      exact hp.not_dvd_one this
    have hps : ¬ (p : ℤ) ∣ s := hds p hp hpd
    have hd'u : d'.Coprime u := hdu.coprime_dvd_left ⟨p, by rw [mul_comm, hmul]⟩
    have hd's : ∀ q : ℕ, q.Prime → q ∣ d' → ¬ (q : ℤ) ∣ s :=
      fun q hq hqd' => hds q hq (dvd_trans hqd' ⟨p, by rw [mul_comm, hmul]⟩)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero d' := ⟨hd'_ne⟩
    have : NeZero (p * d') := ⟨mul_ne_zero hp.ne_zero hd'_ne⟩
    have ih_d' := ih hsq' hd'u hd's hk'
    have hprime_p := zmod_root_count_prime hp hpu hps
    have hcrt_card :
        (Finset.univ.filter fun x : ZMod (p * d') =>
          x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d'))) = 0).card =
        (Finset.univ.filter fun x : ZMod p =>
          x * ((u : ZMod p) * x + (s : ZMod p)) = 0).card *
        (Finset.univ.filter fun x : ZMod d' =>
          x * ((u : ZMod d') * x + (s : ZMod d')) = 0).card := by
      let e := ZMod.chineseRemainder hcop
      have hbij :
          (Finset.univ.filter fun x : ZMod (p * d') =>
            x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d'))) = 0).card =
          ((Finset.univ.filter fun x : ZMod p =>
            x * ((u : ZMod p) * x + (s : ZMod p)) = 0) ×ˢ
           (Finset.univ.filter fun x : ZMod d' =>
            x * ((u : ZMod d') * x + (s : ZMod d')) = 0)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          have hx0 : x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d'))) = 0 :=
            (Finset.mem_filter.mp hx).2
          have he0 : e (x * ((u : ZMod (p * d')) * x + (s : ZMod (p * d')))) = (0, 0) := by
            rw [hx0, map_zero]; rfl
          have he1 : (e x).1 * ((u : ZMod p) * (e x).1 + (s : ZMod p)) = 0 := by
            have := congrArg Prod.fst he0
            simpa only [map_mul, map_add, map_natCast, map_intCast, Prod.fst_mul, Prod.fst_add,
              Prod.fst_natCast, Prod.fst_intCast] using this
          have he2 : (e x).2 * ((u : ZMod d') * (e x).2 + (s : ZMod d')) = 0 := by
            have := congrArg Prod.snd he0
            simpa only [map_mul, map_add, map_natCast, map_intCast, Prod.snd_mul, Prod.snd_add,
              Prod.snd_natCast, Prod.snd_intCast] using this
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, he1⟩, ⟨Finset.mem_univ _, he2⟩⟩
        · intro x _ y _ hxy
          exact e.injective hxy
        · intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply e.injective
          simp only [map_mul, map_add, map_natCast, map_intCast, map_zero, e.apply_symm_apply]
          exact Prod.ext (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      rw [hbij, Finset.card_product]
    have hwf_eq : wf d = 2 * wf d' := by
      unfold wf
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d', pow_succ, mul_comm]
    have hcard_eq := zmod_filter_card_congr (u := u) (s := s) hmul.symm
    rw [hcard_eq, hcrt_card, hprime_p, ih_d', hwf_eq]

private lemma range_root_count_sqfree {d u : ℕ} {s : ℤ} (hd : Squarefree d)
    (hdu : d.Coprime u) (hds : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ s) :
    ((Finset.range d).filter fun n => (d : ℤ) ∣ linPoly u s n).card = wf d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have : NeZero d := ⟨hd.ne_zero⟩
  rw [← zmod_root_count_sqfree hd hdu hds]
  refine Finset.card_bij (fun n _ => (n : ZMod d)) ?_ ?_ ?_
  · intro n hn
    have hmem := Finset.mem_filter.mp hn
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : ((linPoly u s n : ℤ) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hmem.2
    simpa [linPoly] using h0
  · intro a ha b hb hab
    have ha_lt : a < d := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < d := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at h1
    exact h1
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx0 := (Finset.mem_filter.mp hx).2
    simpa [linPoly, ZMod.natCast_zmod_val] using hx0

private lemma linPoly_dvd_mod_iff (d u : ℕ) (s : ℤ) (n : ℕ) :
    ((d : ℤ) ∣ linPoly u s n) ↔ ((d : ℤ) ∣ linPoly u s (n % d)) := by
  by_cases hd : d = 0
  · subst hd; simp
  have hmod : ((n % d : ℕ) : ZMod d) = (n : ZMod d) := ZMod.natCast_mod n d
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [linPoly, Int.cast_mul, Int.cast_add, Int.cast_natCast, hmod]

private lemma interval_root_count_err {d u X : ℕ} {s : ℤ} (hd : Squarefree d)
    (hdu : d.Coprime u) (hds : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ s) :
    |(((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ) -
      (X : ℚ) * hf d| ≤ (wf d : ℚ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  let q : ℕ := X / d
  let r : ℕ := X % d
  have hX : q * d + r = X := by
    have := Nat.div_add_mod X d
    dsimp [q, r]
    linarith
  have hr_lt : r < d := Nat.mod_lt X hd_pos
  -- Each block Icc (k*d + 1) ((k+1)*d) has exact count wf d
  have hblock : ∀ k : ℕ,
      ((Finset.Icc (k * d + 1) ((k + 1) * d)).filter fun n => (d : ℤ) ∣ linPoly u s n).card =
        wf d := by
    intro k
    rw [← range_root_count_sqfree hd hdu hds]
    refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
    · intro n hn
      have hmem := Finset.mem_filter.mp hn
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt n hd_pos, (linPoly_dvd_mod_iff d u s n).mp hmem.2⟩
    · intro a ha b hb hab
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have ha_div : a / d = if a = (k + 1) * d then k + 1 else k := by
        by_cases h : a = (k + 1) * d
        · rw [if_pos h, h, Nat.mul_div_cancel _ hd_pos]
        · rw [if_neg h]
          have h1 : k * d ≤ a := by omega
          have h2 : a < (k + 1) * d := by omega
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr h2))
            ((Nat.le_div_iff_mul_le hd_pos).mpr h1)
      have hb_div : b / d = if b = (k + 1) * d then k + 1 else k := by
        by_cases h : b = (k + 1) * d
        · rw [if_pos h, h, Nat.mul_div_cancel _ hd_pos]
        · rw [if_neg h]
          have h1 : k * d ≤ b := by omega
          have h2 : b < (k + 1) * d := by omega
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr h2))
            ((Nat.le_div_iff_mul_le hd_pos).mpr h1)
      have ha_eq : a = (k + 1) * d ↔ a % d = 0 := by
        constructor
        · intro h; rw [h, Nat.mul_mod_left]
        · intro h
          have hda := Nat.div_add_mod a d
          rw [h, add_zero] at hda
          by_cases hne : a = (k + 1) * d
          · exact hne
          · rw [if_neg hne] at ha_div
            rw [ha_div, mul_comm] at hda
            omega
      have hb_eq : b = (k + 1) * d ↔ b % d = 0 := by
        constructor
        · intro h; rw [h, Nat.mul_mod_left]
        · intro h
          have hdb := Nat.div_add_mod b d
          rw [h, add_zero] at hdb
          by_cases hne : b = (k + 1) * d
          · exact hne
          · rw [if_neg hne] at hb_div
            rw [hb_div, mul_comm] at hdb
            omega
      have hdiv_eq : a / d = b / d := by
        rw [ha_div, hb_div]
        by_cases h0 : a % d = 0
        · rw [if_pos (ha_eq.mpr h0), if_pos (hb_eq.mpr (hab ▸ h0))]
        · rw [if_neg (mt ha_eq.mp h0), if_neg (mt hb_eq.mp (hab ▸ h0))]
      have ha' := Nat.div_add_mod a d
      have hb' := Nat.div_add_mod b d
      have hmul_eq : d * (a / d) = d * (b / d) := congrArg (d * ·) hdiv_eq
      omega
    · intro x hx
      have hmem := Finset.mem_filter.mp hx
      have hx_lt : x < d := Finset.mem_range.mp hmem.1
      let n : ℕ := if x = 0 then (k + 1) * d else k * d + x
      have hn_mod : n % d = x := by
        dsimp [n]
        split_ifs with h0
        · rw [h0, Nat.mul_mod_left]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx_lt]
      refine ⟨n, ?_, hn_mod⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨?_, (linPoly_dvd_mod_iff d u s n).mpr (hn_mod.symm ▸ hmem.2)⟩
      dsimp [n]
      split_ifs with h0
      · constructor <;> nlinarith
      · constructor
        · omega
        · nlinarith
  -- Tail block has count ≤ wf d
  have htail :
      ((Finset.Icc (q * d + 1) X).filter fun n => (d : ℤ) ∣ linPoly u s n).card ≤ wf d := by
    rw [← range_root_count_sqfree hd hdu hds]
    refine Finset.card_le_card_of_injOn (fun n => n % d) ?_ ?_
    · intro n hn
      have hmem := Finset.mem_filter.mp hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt n hd_pos, (linPoly_dvd_mod_iff d u s n).mp hmem.2⟩
    · intro a ha b hb hab
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have ha_lt : a < (q + 1) * d := by nlinarith
      have hb_lt : b < (q + 1) * d := by nlinarith
      have ha_div : a / d = q :=
        le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr ha_lt))
          ((Nat.le_div_iff_mul_le hd_pos).mpr (by omega))
      have hb_div : b / d = q :=
        le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr hb_lt))
          ((Nat.le_div_iff_mul_le hd_pos).mpr (by omega))
      have ha' := Nat.div_add_mod a d
      have hb' := Nat.div_add_mod b d
      have hmul_eq : d * (a / d) = d * (b / d) := by rw [ha_div, hb_div]
      dsimp only at hab
      rw [← ha', ← hb', hmul_eq, hab]
  -- Sum over q blocks + tail
  have hblocks_eq :
      ((Finset.Icc 1 (q * d)).filter fun n => (d : ℤ) ∣ linPoly u s n).card = q * wf d := by
    induction q with
    | zero => simp
    | succ q' ih =>
      have hsplit : Finset.Icc 1 ((q' + 1) * d) =
          Finset.Icc 1 (q' * d) ∪ Finset.Icc (q' * d + 1) ((q' + 1) * d) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : n ≤ q' * d
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans (Nat.mul_le_mul_right d (Nat.le_succ q'))⟩
          · exact ⟨by omega, h2⟩
      have hdisj : Disjoint (Finset.Icc 1 (q' * d)) (Finset.Icc (q' * d + 1) ((q' + 1) * d)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock q']
      ring
  have hfull_split : Finset.Icc 1 X = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) X := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : n ≤ q * d
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  have hdisj_full : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2
    have := (Finset.mem_Icc.mp h2).1
    omega
  have hcard_eq :
      ((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card =
      q * wf d + ((Finset.Icc (q * d + 1) X).filter fun n => (d : ℤ) ∣ linPoly u s n).card := by
    rw [hfull_split, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj_full.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hblocks_eq]
  have hlo : q * wf d ≤ ((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card := by
    omega
  have hhi : ((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card ≤ (q + 1) * wf d := by
    rw [hcard_eq]
    nlinarith
  have hlo_q : (q : ℚ) * (wf d : ℚ) ≤
      (((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ) := by
    exact_mod_cast hlo
  have hhi_q : (((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ) ≤
      ((q : ℚ) + 1) * (wf d : ℚ) := by
    exact_mod_cast hhi
  have hX_lo : (q : ℚ) * (d : ℚ) ≤ (X : ℚ) := by exact_mod_cast (show q * d ≤ X by omega)
  have hX_hi : (X : ℚ) ≤ ((q : ℚ) + 1) * (d : ℚ) := by
    have : X ≤ (q + 1) * d := by nlinarith
    exact_mod_cast this
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  have hXh_lo : (q : ℚ) * (wf d : ℚ) ≤ (X : ℚ) * hf d := by
    unfold hf
    rw [mul_div_assoc', le_div_iff₀ hd_q]
    have hwf0 : (0 : ℚ) ≤ (wf d : ℚ) := by positivity
    nlinarith
  have hXh_hi : (X : ℚ) * hf d ≤ ((q : ℚ) + 1) * (wf d : ℚ) := by
    unfold hf
    rw [mul_div_assoc', div_le_iff₀ hd_q]
    have hwf0 : (0 : ℚ) ≤ (wf d : ℚ) := by positivity
    nlinarith
  rw [abs_le]
  constructor <;> linarith

-- ### Part 5: Lower Bound on `G(z)` via Dyadic Harmonic Sum

private lemma harmonic_dyadic_lower (r : ℕ) :
    (r : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (m : ℚ) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (r + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ r) ∪ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc]
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r)) (Finset.Icc (2 ^ r + 1) (2 ^ (r + 1))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := (Finset.mem_Icc.mp h1).2
      have := (Finset.mem_Icc.mp h2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℚ) / (m : ℚ) := by
      have hcard : (Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1))).card = 2 ^ r := by
        rw [Nat.card_Icc]
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        omega
      calc
        (1 : ℚ) / 2 = ((2 ^ r : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (r + 1) : ℕ) : ℚ)) := by
          push_cast; rw [pow_succ]; field_simp
        _ = ∑ _m ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)),
              (1 : ℚ) / ((2 ^ (r + 1) : ℕ) : ℚ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℚ) / (m : ℚ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hI := Finset.mem_Icc.mp hm
          have hm_pos : (0 : ℚ) < (m : ℚ) := by
            have : 0 < m := by omega
            exact_mod_cast this
          have hm_le : (m : ℚ) ≤ ((2 ^ (r + 1) : ℕ) : ℚ) := by exact_mod_cast hI.2
          exact one_div_le_one_div_of_le hm_pos hm_le
    push_cast
    linarith

private lemma coprime_harmonic_lower {M Y r : ℕ} (hM : 1 ≤ M) (hMY : M * 2 ^ r ≤ Y) :
    (r : ℚ) / (2 * (M : ℚ)) ≤
      ∑ a ∈ (Finset.Icc (1 : ℕ) Y).filter (fun a => a.Coprime M), (1 : ℚ) / (a : ℚ) := by
  let H := (Finset.Icc (1 : ℕ) Y).filter (fun a => a.Coprime M)
  let φ : ℕ → ℕ := fun m => M * (m - 1) + 1
  have hmaps : ∀ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), φ m ∈ H := by
    intro m hm
    have hI := Finset.mem_Icc.mp hm
    dsimp [H, φ]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : M * (m - 1) + 1 ≤ M * m := by
        have : M * m = M * (m - 1) + M := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          ring
        omega
      exact h1.trans ((Nat.mul_le_mul_left M hI.2).trans hMY)
    · rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (M * (m - 1) + 1) M ∣ M * (m - 1) + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (M * (m - 1) + 1) M ∣ M * (m - 1) :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hinj : Set.InjOn φ ↑(Finset.Icc (1 : ℕ) (2 ^ r)) := by
    intro a ha b hb hab
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    dsimp [φ] at hab
    have h1 : M * (a - 1) = M * (b - 1) := by omega
    have h2 : a - 1 = b - 1 := Nat.eq_of_mul_eq_mul_left hM h1
    omega
  have hsum_img :
      (1 / (M : ℚ)) * ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (m : ℚ) ≤
        ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ r)).image φ, (1 : ℚ) / (a : ℚ) := by
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab), Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hI := Finset.mem_Icc.mp hm
    have hle : φ m ≤ M * m := by
      dsimp [φ]
      have : M * m = M * (m - 1) + M := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        ring
      omega
    have hpos : (0 : ℚ) < (φ m : ℚ) := by
      dsimp [φ]; positivity
    have hle_q : (φ m : ℚ) ≤ (M : ℚ) * (m : ℚ) := by exact_mod_cast hle
    calc
      (1 / (M : ℚ)) * ((1 : ℚ) / (m : ℚ)) = (1 : ℚ) / ((M : ℚ) * (m : ℚ)) := by ring
      _ ≤ (1 : ℚ) / (φ m : ℚ) := one_div_le_one_div_of_le hpos hle_q
  have hsub : (Finset.Icc (1 : ℕ) (2 ^ r)).image φ ⊆ H := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    exact hmaps m hm
  have hle_H :
      ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ r)).image φ, (1 : ℚ) / (a : ℚ) ≤
        ∑ a ∈ H, (1 : ℚ) / (a : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  calc
    (r : ℚ) / (2 * (M : ℚ)) = (1 / (M : ℚ)) * ((r : ℚ) / 2) := by ring
    _ ≤ (1 / (M : ℚ)) * ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (m : ℚ) :=
      mul_le_mul_of_nonneg_left (harmonic_dyadic_lower r) (by positivity)
    _ ≤ ∑ a ∈ H, (1 : ℚ) / (a : ℚ) := hsum_img.trans hle_H

private lemma weighted_geom_prime_le {p : ℕ} (hp : 3 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k ≤ 2 / ((p : ℚ) - 2) := by
  let r : ℚ := (p : ℚ)⁻¹
  have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]
    exact (inv_lt_one₀ (by linarith)).mpr (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  have hid : ∀ N : ℕ, (1 - r) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℚ) * r ^ k =
      1 - ((N + 2 : ℕ) : ℚ) * r ^ (N + 1) + ((N + 1 : ℕ) : ℚ) * r ^ (N + 2) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, Nat.cast_one,
        Nat.cast_ofNat, pow_one]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have : r ^ (N + 1 + 2) = r ^ (N + 2) * r := pow_succ _ _
      have : r ^ (N + 1 + 1) = r ^ (N + 1) * r := pow_succ _ _
      push_cast
      ring
  have hsum0 : ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℚ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1mr), mul_comm]
    rw [hid K]
    have htail : ((K + 1 : ℕ) : ℚ) * r ^ (K + 2) ≤ ((K + 2 : ℕ) : ℚ) * r ^ (K + 1) := by
      have h1 : r ^ (K + 2) = r ^ (K + 1) * r := pow_succ r (K + 1)
      rw [h1]
      have hrp : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le _
      have hK : ((K + 1 : ℕ) : ℚ) ≤ ((K + 2 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ (K + 1)
      have hmul : ((K + 1 : ℕ) : ℚ) * (r ^ (K + 1) * r) ≤ ((K + 1 : ℕ) : ℚ) * r ^ (K + 1) := by
        have : r ^ (K + 1) * r ≤ r ^ (K + 1) * 1 := mul_le_mul_of_nonneg_left hr_lt1.le hrp
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_left this (by positivity)
      exact hmul.trans (mul_le_mul_of_nonneg_right hK hrp)
    linarith
  have hsplit : ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℚ) * r ^ k =
      1 + ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    have hIcc : (Finset.range K).image (· + 1) = Finset.Icc 1 K := by
      ext k
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [r]
    rw [div_eq_mul_inv, inv_pow]
  have hbound : 1 / (1 - r) ^ 2 - 1 ≤ 2 / ((p : ℚ) - 2) := by
    dsimp [r]
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have hpm2 : (p : ℚ) - 2 ≠ 0 := by linarith
    have h1mr_eq : 1 - (p : ℚ)⁻¹ = ((p : ℚ) - 1) / (p : ℚ) := by field_simp [hp0]
    rw [h1mr_eq]
    have hdiff : 2 / ((p : ℚ) - 2) - (1 / (((p : ℚ) - 1) / (p : ℚ)) ^ 2 - 1) =
        (p : ℚ) / (((p : ℚ) - 2) * ((p : ℚ) - 1) ^ 2) := by
      field_simp [hp0, hpm1, hpm2]
      ring
    have hpos : 0 ≤ (p : ℚ) / (((p : ℚ) - 2) * ((p : ℚ) - 1) ^ 2) := by
      have h1 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 := by positivity
      exact div_nonneg (by linarith) (mul_pos h1 h2).le
    linarith
  linarith

private lemma sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ u.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ u.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ u.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma pairs_fiber_sum_le (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ 3 ≤ p) :
    ∀ (P : Finset (ℕ × ℕ)),
      (∀ x ∈ P, 0 < x.1 ∧ 0 < x.2 ∧ (x.1 * x.2).primeFactors = F) →
      ∑ x ∈ P, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) ≤
        ∏ p ∈ F, (2 : ℚ) / ((p : ℚ) - 2) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro P hP
    have hsub : P ⊆ {(1, 1)} := by
      intro x hx
      obtain ⟨h1, h2, hpf⟩ := hP x hx
      rw [Finset.mem_singleton]
      have hmul1 : x.1 * x.2 = 1 := by
        by_contra hne
        have hpos : 0 < x.1 * x.2 := Nat.mul_pos h1 h2
        have hge2 : 2 ≤ x.1 * x.2 := by omega
        have hm : (x.1 * x.2).minFac ∈ (x.1 * x.2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
        rw [hpf] at hm
        exact Finset.notMem_empty _ hm
      have hx1 : x.1 = 1 := by nlinarith
      have hx2 : x.2 = 1 := by nlinarith
      exact Prod.ext hx1 hx2
    calc
      ∑ x ∈ P, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ)
          ≤ ∑ x ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (2 : ℚ) / ((p : ℚ) - 2) := by simp
  | @insert p s hps ih =>
    intro P hP
    have hp : p.Prime := (hF p (Finset.mem_insert_self p s)).1
    have hp3 : 3 ≤ p := (hF p (Finset.mem_insert_self p s)).2
    have hsF : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    set K : ℕ := P.sup (fun x => (x.1 * x.2).factorization p)
    let splitX : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      ((x.1.factorization p, x.2.factorization p),
       (x.1 / p ^ (x.1.factorization p), x.2 / p ^ (x.2.factorization p)))
    let P' : Finset (ℕ × ℕ) := P.image (fun x => (splitX x).2)
    let Eset : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 K).biUnion fun k => (Finset.range (k + 1)).image fun e₁ => (e₁, k - e₁)
    have hP' : ∀ y ∈ P', 0 < y.1 ∧ 0 < y.2 ∧ (y.1 * y.2).primeFactors = s := by
      intro y hy
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2, hpf⟩ := hP x hxP
      dsimp [splitX]
      have hm1 : p ^ (x.1.factorization p) * (x.1 / p ^ (x.1.factorization p)) = x.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)
      have hm2 : p ^ (x.2.factorization p) * (x.2 / p ^ (x.2.factorization p)) = x.2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)
      have hy1 : 0 < x.1 / p ^ (x.1.factorization p) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hm1; omega
      have hy2 : 0 < x.2 / p ^ (x.2.factorization p) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hm2; omega
      have hnd1 : ¬ p ∣ x.1 / p ^ (x.1.factorization p) := by
        intro hdiv
        have hpow : p ^ (x.1.factorization p + 1) ∣ x.1 := by
          rw [pow_succ]
          conv_rhs => rw [← hm1]
          exact mul_dvd_mul_left _ hdiv
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have hnd2 : ¬ p ∣ x.2 / p ^ (x.2.factorization p) := by
        intro hdiv
        have hpow : p ^ (x.2.factorization p + 1) ∣ x.2 := by
          rw [pow_succ]
          conv_rhs => rw [← hm2]
          exact mul_dvd_mul_left _ hdiv
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      refine ⟨hy1, hy2, ?_⟩
      have hprod_eq : p ^ (x.1.factorization p + x.2.factorization p) *
          ((x.1 / p ^ (x.1.factorization p)) * (x.2 / p ^ (x.2.factorization p))) = x.1 * x.2 := by
        rw [pow_add]
        calc
          p ^ x.1.factorization p * p ^ x.2.factorization p *
              (x.1 / p ^ x.1.factorization p * (x.2 / p ^ x.2.factorization p))
              = (p ^ x.1.factorization p * (x.1 / p ^ x.1.factorization p)) *
                (p ^ x.2.factorization p * (x.2 / p ^ x.2.factorization p)) := by ring
          _ = x.1 * x.2 := by rw [hm1, hm2]
      ext q
      constructor
      · intro hq
        have hqi := Nat.mem_primeFactors.mp hq
        have hqdvd : q ∣ x.1 * x.2 :=
          dvd_trans hqi.2.1 ⟨p ^ (x.1.factorization p + x.2.factorization p),
            hprod_eq.symm.trans (mul_comm _ _)⟩
        have hqins : q ∈ insert p s :=
          hpf ▸ Nat.mem_primeFactors.mpr ⟨hqi.1, hqdvd, by positivity⟩
        rcases Finset.mem_insert.mp hqins with rfl | hqs
        · rcases hp.dvd_mul.mp hqi.2.1 with h | h
          · exact absurd h hnd1
          · exact absurd h hnd2
        · exact hqs
      · intro hqs
        have hqins : q ∈ (x.1 * x.2).primeFactors := by
          rw [hpf]; exact Finset.mem_insert_of_mem hqs
        have hqi := Nat.mem_primeFactors.mp hqins
        have hqne : q ≠ p := fun h => hps (h ▸ hqs)
        have hq_ndvd_pow : ¬ q ∣ p ^ (x.1.factorization p + x.2.factorization p) := by
          intro hdiv
          have hqp : q ∣ p := hqi.1.dvd_of_dvd_pow hdiv
          exact hqne ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hqi.1.ne_one)
        rw [← hprod_eq] at hqi
        have hq_dvd_y : q ∣ (x.1 / p ^ x.1.factorization p) * (x.2 / p ^ x.2.factorization p) :=
          (hqi.1.dvd_mul.mp hqi.2.1).resolve_left hq_ndvd_pow
        exact Nat.mem_primeFactors.mpr ⟨hqi.1, hq_dvd_y, by positivity⟩
    have hmaps : ∀ x ∈ P, splitX x ∈ Eset ×ˢ P' := by
      intro x hxP
      obtain ⟨h1, h2, hpf⟩ := hP x hxP
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_image.mpr ⟨x, hxP, rfl⟩⟩
      dsimp [Eset, splitX]
      rw [Finset.mem_biUnion]
      have hfac_add : (x.1 * x.2).factorization p = x.1.factorization p + x.2.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hpos_k : 1 ≤ (x.1 * x.2).factorization p := by
        have hp_in : p ∈ (x.1 * x.2).primeFactors := by rw [hpf]; exact Finset.mem_insert_self p s
        exact hp.factorization_pos_of_dvd (by positivity) (Nat.mem_primeFactors.mp hp_in).2.1
      have hle_K : (x.1 * x.2).factorization p ≤ K :=
        Finset.le_sup (f := fun x => (x.1 * x.2).factorization p) hxP
      refine ⟨(x.1 * x.2).factorization p, Finset.mem_Icc.mpr ⟨hpos_k, hle_K⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨x.1.factorization p, Finset.mem_range.mpr (by omega), ?_⟩
      exact Prod.ext rfl (by omega)
    have hinj : Set.InjOn splitX ↑P := by
      intro x _ y _ hxy
      dsimp [splitX] at hxy
      have h1 := congrArg (fun t => t.1.1) hxy
      have h2 := congrArg (fun t => t.1.2) hxy
      have h3 := congrArg (fun t => t.2.1) hxy
      have h4 := congrArg (fun t => t.2.2) hxy
      dsimp only at h1 h2 h3 h4
      have hx1 : x.1 = y.1 := by
        conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)]
        conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd y.1 p)]
        rw [h3, h1]
      have hx2 : x.2 = y.2 := by
        conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)]
        conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd y.2 p)]
        rw [h4, h2]
      exact Prod.ext hx1 hx2
    have hE_sum : ∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) ≤ (2 : ℚ) / ((p : ℚ) - 2) := by
      have h1 : ∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) ≤
          ∑ k ∈ Finset.Icc 1 K, ∑ e ∈ (Finset.range (k + 1)).image (fun e₁ => (e₁, k - e₁)),
            (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) := by
        dsimp [Eset]
        exact sum_biUnion_le _ _ _ (fun _ => by positivity)
      have h2 : ∀ k ∈ Finset.Icc 1 K,
          ∑ e ∈ (Finset.range (k + 1)).image (fun e₁ => (e₁, k - e₁)),
            (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2)) = ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k := by
        intro k _
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
        have hcongr : ∀ e₁ ∈ Finset.range (k + 1),
            (1 : ℚ) / ((p : ℚ) ^ (e₁ + (k - e₁))) = (1 : ℚ) / (p : ℚ) ^ k := by
          intro e₁ he₁
          have := Finset.mem_range.mp he₁
          rw [Nat.add_sub_cancel' (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      calc
        ∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2))
            ≤ ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ k := by
          rw [← Finset.sum_congr rfl h2]
          exact h1
        _ ≤ 2 / ((p : ℚ) - 2) := weighted_geom_prime_le hp3 K
    have hval : ∀ x ∈ P,
        (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) =
        ((1 : ℚ) / ((p : ℚ) ^ ((splitX x).1.1 + (splitX x).1.2))) *
        ((1 : ℚ) / (((splitX x).2.1 * (splitX x).2.2 : ℕ) : ℚ)) := by
      intro x _
      dsimp [splitX]
      have hm1 := Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)
      have hm2 := Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)
      have hprod_eq : x.1 * x.2 = p ^ (x.1.factorization p + x.2.factorization p) *
          ((x.1 / p ^ x.1.factorization p) * (x.2 / p ^ x.2.factorization p)) := by
        rw [pow_add]
        calc
          x.1 * x.2 = (p ^ x.1.factorization p * (x.1 / p ^ x.1.factorization p)) *
              (p ^ x.2.factorization p * (x.2 / p ^ x.2.factorization p)) := by rw [hm1, hm2]
          _ = _ := by ring
      rw [hprod_eq]
      push_cast
      ring
    calc
      ∑ x ∈ P, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ)
          = ∑ x ∈ P, ((1 : ℚ) / ((p : ℚ) ^ ((splitX x).1.1 + (splitX x).1.2))) *
              ((1 : ℚ) / (((splitX x).2.1 * (splitX x).2.2 : ℕ) : ℚ)) :=
        Finset.sum_congr rfl hval
      _ = ∑ z ∈ P.image splitX, ((1 : ℚ) / ((p : ℚ) ^ (z.1.1 + z.1.2))) *
              ((1 : ℚ) / ((z.2.1 * z.2.2 : ℕ) : ℚ)) :=
        (Finset.sum_image (f := fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
          ((1 : ℚ) / ((p : ℚ) ^ (z.1.1 + z.1.2))) *
          ((1 : ℚ) / ((z.2.1 * z.2.2 : ℕ) : ℚ)))
          (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ z ∈ Eset ×ˢ P', ((1 : ℚ) / ((p : ℚ) ^ (z.1.1 + z.1.2))) *
              ((1 : ℚ) / ((z.2.1 * z.2.2 : ℕ) : ℚ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hmaps x hx
      _ = (∑ e ∈ Eset, (1 : ℚ) / ((p : ℚ) ^ (e.1 + e.2))) *
            (∑ y ∈ P', (1 : ℚ) / ((y.1 * y.2 : ℕ) : ℚ)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ ((2 : ℚ) / ((p : ℚ) - 2)) * ∏ q ∈ s, (2 : ℚ) / ((q : ℚ) - 2) := by
        refine mul_le_mul hE_sum (ih hsF P' hP') (Finset.sum_nonneg fun _ _ => by positivity) ?_
        have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
        have : (0 : ℚ) < (p : ℚ) - 2 := by linarith
        positivity
      _ = ∏ q ∈ insert p s, (2 : ℚ) / ((q : ℚ) - 2) := by
        rw [Finset.prod_insert hps]

private lemma G_lower_bound {M z Y : ℕ} (hM2 : 2 ∣ M) (hY2 : Y ^ 2 ≤ z) :
    (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => a.Coprime M), (1 : ℚ) / (a : ℚ)) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M), gf d := by
  classical
  let H := (Finset.Icc 1 Y).filter (fun a => a.Coprime M)
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M)
  let rad : ℕ × ℕ → ℕ := fun x => ∏ p ∈ (x.1 * x.2).primeFactors, p
  have hmaps : ∀ x ∈ H ×ˢ H, rad x ∈ D := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    have h1m := Finset.mem_filter.mp h1
    have h2m := Finset.mem_filter.mp h2
    have h1I := Finset.mem_Icc.mp h1m.1
    have h2I := Finset.mem_Icc.mp h2m.1
    have hprod_pos : 0 < x.1 * x.2 := Nat.mul_pos h1I.1 h2I.1
    have hprod_le : x.1 * x.2 ≤ z := by
      have : x.1 * x.2 ≤ Y * Y := Nat.mul_le_mul h1I.2 h2I.2
      nlinarith
    have hrad_dvd : rad x ∣ x.1 * x.2 := Nat.prod_primeFactors_dvd (x.1 * x.2)
    have hrad_pos : 0 < rad x :=
      Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
    have hrad_le : rad x ≤ z := (Nat.le_of_dvd hprod_pos hrad_dvd).trans hprod_le
    have hrad_sq : Squarefree (rad x) := by
      dsimp [rad]
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hpf : (∏ q ∈ (x.1 * x.2).primeFactors, q).primeFactors = (x.1 * x.2).primeFactors :=
        primeFactors_prod_of_primes fun q hq => (Nat.mem_primeFactors.mp hq).1
      -- Prove directly via prime factorizations
      have hfac : (∏ q ∈ (x.1 * x.2).primeFactors, q).factorization p ≤ 1 := by
        rw [Nat.factorization_prod (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero),
            Finsupp.finsetSum_apply]
        by_cases hmem : p ∈ (x.1 * x.2).primeFactors
        · rw [Finset.sum_eq_single p]
          · rw [hp.factorization_self]
          · intro q hq hqp
            have hq_pr := (Nat.mem_primeFactors.mp hq).1
            rw [hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · omega
          · intro q hq
            have hq_pr := (Nat.mem_primeFactors.mp hq).1
            have hqp : q ≠ p := fun h => hmem (h ▸ hq)
            rw [hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm]
      have hge2 : 2 ≤ (∏ q ∈ (x.1 * x.2).primeFactors, q).factorization p := by
        have hsq : p ^ 2 ∣ ∏ q ∈ (x.1 * x.2).primeFactors, q := by simpa [sq] using hdvd
        exact (hp.pow_dvd_iff_le_factorization hrad_pos.ne').mp hsq
      omega
    have hcop : (rad x).Coprime M :=
      (h1m.2.mul_left h2m.2).coprime_dvd_left hrad_dvd
    dsimp [D]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrad_pos, hrad_le⟩, hrad_sq, hcop⟩
  calc
    (∑ a ∈ H, (1 : ℚ) / (a : ℚ)) ^ 2
        = ∑ x ∈ H ×ˢ H, (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    _ = ∑ d ∈ D, ∑ x ∈ (H ×ˢ H).filter (fun x => rad x = d),
          (1 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ d ∈ D, gf d := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_m := Finset.mem_filter.mp hd
      have hd2 : d.Coprime 2 := hd_m.2.2.coprime_dvd_right hM2
      have hF : ∀ p ∈ d.primeFactors, p.Prime ∧ 3 ≤ p := fun p hp =>
        ⟨(Nat.mem_primeFactors.mp hp).1, prime_ge_three_of_coprime_two hd2 hp⟩
      refine pairs_fiber_sum_le d.primeFactors hF _ ?_
      intro x hx
      have hxm := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxm.1
      have h1pos : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
      have h2pos : 0 < x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      refine ⟨h1pos, h2pos, ?_⟩
      have hpf_rad : (rad x).primeFactors = (x.1 * x.2).primeFactors :=
        primeFactors_prod_of_primes fun p hp => (Nat.mem_primeFactors.mp hp).1
      rw [← hpf_rad, hxm.2]

-- ### Part 6: Sieve Application to Linear Prime Pairs and Proof of H3

private lemma sieve_count_bound {u j X z Y r : ℕ} {s : ℤ} {M : ℕ}
    (hM2 : 2 ∣ M) (hMu : u ∣ M) (hMj : j ∣ M) (hM1 : 1 ≤ M) (hs : |s| = (j : ℤ))
    (hz : 1 ≤ z) (hY2 : Y ^ 2 ≤ z) (hMY : M * 2 ^ r ≤ Y) (hr : 1 ≤ r) :
    let S := (Finset.Icc 1 X).filter fun n =>
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ M → ¬ (ℓ : ℤ) ∣ linPoly u s n
    (S.card : ℚ) ≤ (X : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) + (z : ℚ) ^ 4 := by
  classical
  intro S
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime M)
  let G := ∑ d ∈ D, gf d
  obtain ⟨hG_pos, lam, hlam1, hlam_abs, hQ⟩ := selberg_weights M z hM2 hz
  -- For every n ∈ S, ∑ d ∈ D with d ∣ linPoly, lam d = lam 1 = 1
  have hind : ∀ n ∈ S, (1 : ℚ) ≤ (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) ^ 2 := by
    intro n hn
    have hn_prop := (Finset.mem_filter.mp hn).2
    have hsum1 : (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) = 1 := by
      have h1D : 1 ∈ D := by
        dsimp [D]; rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left M⟩
      rw [Finset.sum_eq_single 1]
      · rw [Nat.cast_one, if_pos (one_dvd _), hlam1]
      · intro d hd hd1
        rw [if_neg]
        intro hdiv
        have hd_m := Finset.mem_filter.mp hd
        have hd_I := Finset.mem_Icc.mp hd_m.1
        have hge2 : 2 ≤ d := by omega
        let ℓ := d.minFac
        have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
        have hℓd : ℓ ∣ d := Nat.minFac_dvd d
        have hℓle : ℓ ≤ z := (Nat.le_of_dvd (by omega) hℓd).trans hd_I.2
        have hℓnM : ¬ ℓ ∣ M := by
          intro hMdiv
          have := Nat.dvd_gcd hℓd hMdiv
          rw [hd_m.2.2] at this
          exact hℓp.not_dvd_one this
        have hℓf : (ℓ : ℤ) ∣ linPoly u s n :=
          dvd_trans (Int.ofNat_dvd.mpr hℓd) hdiv
        exact hn_prop ℓ hℓp hℓle hℓnM hℓf
      · intro h; exact absurd h1D h
    rw [hsum1]
    norm_num
  -- Sum over n ∈ Icc 1 X
  have hS_le : (S.card : ℚ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc 1 X).filter fun n => (Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n).card : ℚ) := by
    calc
      (S.card : ℚ) = ∑ _n ∈ S, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ S, (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) ^ 2 :=
        Finset.sum_le_sum fun n hn => hind n hn
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (∑ d ∈ D, if (d : ℤ) ∣ linPoly u s n then lam d else 0) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ n ∈ Finset.Icc 1 X, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if (Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n then lam d₁ * lam d₂ else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        have hlcm_iff : ((Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n) ↔
            ((d₁ : ℤ) ∣ linPoly u s n ∧ (d₂ : ℤ) ∣ linPoly u s n) := by
          constructor
          · intro h
            exact ⟨dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left d₁ d₂)) h,
                   dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right d₁ d₂)) h⟩
          · rintro ⟨h1, h2⟩
            have h1' : d₁ ∣ (linPoly u s n).natAbs := Int.ofNat_dvd_left.mp h1
            have h2' : d₂ ∣ (linPoly u s n).natAbs := Int.ofNat_dvd_left.mp h2
            exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd h1' h2')
        by_cases h1 : (d₁ : ℤ) ∣ linPoly u s n <;> by_cases h2 : (d₂ : ℤ) ∣ linPoly u s n
        · rw [if_pos h1, if_pos h2, if_pos (hlcm_iff.mpr ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, mul_zero, if_neg (mt hlcm_iff.mp (by tauto))]
        · rw [if_neg h1, zero_mul, if_neg (mt hlcm_iff.mp (by tauto))]
        · rw [if_neg h1, zero_mul, if_neg (mt hlcm_iff.mp (by tauto))]
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
            (((Finset.Icc 1 X).filter fun n => (Nat.lcm d₁ d₂ : ℤ) ∣ linPoly u s n).card : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split main term X * Q(lam) + error
  let cnt : ℕ → ℚ := fun d =>
    (((Finset.Icc 1 X).filter fun n => (d : ℤ) ∣ linPoly u s n).card : ℚ)
  have herr_term : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      lam d₁ * lam d₂ * cnt (Nat.lcm d₁ d₂) ≤
      (X : ℚ) * (lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂)) + (wf d₁ : ℚ) * (wf d₂ : ℚ) := by
    intro d₁ hd₁ d₂ hd₂
    have h1m := Finset.mem_filter.mp hd₁
    have h2m := Finset.mem_filter.mp hd₂
    have h1p : 0 < d₁ := (Finset.mem_Icc.mp h1m.1).1
    have h2p : 0 < d₂ := (Finset.mem_Icc.mp h2m.1).1
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hp2 : p ^ 2 ∣ Nat.lcm d₁ d₂ := by simpa [sq] using hdvd
      have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero h1p.ne' h2p.ne')).mp hp2
      have hl_fac : (Nat.lcm d₁ d₂).factorization p =
          max (d₁.factorization p) (d₂.factorization p) := by
        rw [Nat.factorization_lcm h1p.ne' h2p.ne', Finsupp.sup_apply]
      rw [hl_fac] at hfac
      have h1f : d₁.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : p * p ∣ d₁ := by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization h1p.ne').mpr hgt
        exact hp.not_isUnit (h1m.2.1 p this)
      have h2f : d₂.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : p * p ∣ d₂ := by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization h2p.ne').mpr hgt
        exact hp.not_isUnit (h2m.2.1 p this)
      omega
    have hlcm_cop : (Nat.lcm d₁ d₂).Coprime M :=
      (h1m.2.2.mul_left h2m.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
    have hlcm_u : (Nat.lcm d₁ d₂).Coprime u :=
      hlcm_cop.coprime_dvd_right hMu
    have hlcm_s : ∀ p : ℕ, p.Prime → p ∣ Nat.lcm d₁ d₂ → ¬ (p : ℤ) ∣ s := by
      intro p hp hpd hps
      have hpj : p ∣ j := by
        have h1 : p ∣ s.natAbs := Int.ofNat_dvd_left.mp hps
        have h2 : s.natAbs = j := by
          have : (s.natAbs : ℤ) = (j : ℤ) := by rw [← Int.abs_eq_natAbs, hs]
          exact_mod_cast this
        exact h2 ▸ h1
      have hpM : p ∣ M := dvd_trans hpj hMj
      have := Nat.dvd_gcd hpd hpM
      rw [hlcm_cop] at this
      exact hp.not_dvd_one this
    have herr := interval_root_count_err (X := X) hlcm_sq hlcm_u hlcm_s
    have hdiff_le : |lam d₁ * lam d₂ * (cnt (Nat.lcm d₁ d₂) - (X : ℚ) * hf (Nat.lcm d₁ d₂))| ≤
        (wf d₁ : ℚ) * (wf d₂ : ℚ) := by
      rw [abs_mul, abs_mul]
      have hlam_prod : |lam d₁| * |lam d₂| ≤ 1 := by
        calc
          |lam d₁| * |lam d₂| ≤ 1 * 1 :=
            mul_le_mul (hlam_abs d₁ hd₁) (hlam_abs d₂ hd₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hwf_le : (wf (Nat.lcm d₁ d₂) : ℚ) ≤ (wf d₁ : ℚ) * (wf d₂ : ℚ) := by
        exact_mod_cast wf_lcm_le_mul h1p.ne' h2p.ne'
      calc
        |lam d₁| * |lam d₂| * |cnt (Nat.lcm d₁ d₂) - (X : ℚ) * hf (Nat.lcm d₁ d₂)|
            ≤ 1 * (wf (Nat.lcm d₁ d₂) : ℚ) :=
          mul_le_mul hlam_prod herr (abs_nonneg _) zero_le_one
        _ = (wf (Nat.lcm d₁ d₂) : ℚ) := one_mul _
        _ ≤ (wf d₁ : ℚ) * (wf d₂ : ℚ) := hwf_le
    have hle1 := (abs_le.mp hdiff_le).2
    linarith
  have hsum_bound : (S.card : ℚ) ≤ (X : ℚ) / G + (∑ d ∈ D, (wf d : ℚ)) ^ 2 := by
    calc
      (S.card : ℚ) ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * cnt (Nat.lcm d₁ d₂) := hS_le
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            ((X : ℚ) * (lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂)) + (wf d₁ : ℚ) * (wf d₂ : ℚ)) :=
        Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => herr_term d₁ hd₁ d₂ hd₂
      _ = (X : ℚ) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hf (Nat.lcm d₁ d₂)) +
            (∑ d ∈ D, (wf d : ℚ)) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul_sum]
      _ = (X : ℚ) / G + (∑ d ∈ D, (wf d : ℚ)) ^ 2 := by
        rw [hQ, mul_one_div]
  -- Bound (∑ d ∈ D, wf d)^2 ≤ z^4
  have herr_z4 : (∑ d ∈ D, (wf d : ℚ)) ^ 2 ≤ (z : ℚ) ^ 4 := by
    have h1 : ∑ d ∈ D, (wf d : ℚ) ≤ (z : ℚ) ^ 2 := by
      calc
        ∑ d ∈ D, (wf d : ℚ) ≤ ∑ d ∈ D, (z : ℚ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          have : wf d ≤ z := (wf_le_self hI.1).trans hI.2
          exact_mod_cast this
        _ = (D.card : ℚ) * (z : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℚ) * (z : ℚ) := by
          have hDc : D.card ≤ z := by
            have hsub : D ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
            exact (Finset.card_le_card hsub).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDc) (by positivity)
        _ = (z : ℚ) ^ 2 := by ring
    have hnonneg : 0 ≤ ∑ d ∈ D, (wf d : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
    calc
      (∑ d ∈ D, (wf d : ℚ)) ^ 2 ≤ ((z : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ hnonneg h1 2
      _ = (z : ℚ) ^ 4 := by ring
  -- Lower bound G ≥ (r / (2 * M))^2
  have hG_lo : ((r : ℚ) / (2 * (M : ℚ))) ^ 2 ≤ G := by
    have h1 := coprime_harmonic_lower hM1 hMY
    have h2 := G_lower_bound hM2 hY2
    have hnonneg : 0 ≤ (r : ℚ) / (2 * (M : ℚ)) := by positivity
    exact (pow_le_pow_left₀ hnonneg h1 2).trans h2
  have hr2_pos : (0 : ℚ) < ((r : ℚ) / (2 * (M : ℚ))) ^ 2 := by
    have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM1
    positivity
  have hXG : (X : ℚ) / G ≤ (X : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) := by
    calc
      (X : ℚ) / G ≤ (X : ℚ) / (((r : ℚ) / (2 * (M : ℚ))) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hr2_pos hG_lo
      _ = (X : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) := by
        have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
        field_simp [hrq, hMq]
        ring
  linarith

private lemma linear_prime_pair_count {A u v j T : ℕ} {s : ℤ}
    (hA : 1 ≤ A) (hu1 : 1 ≤ u) (huA : u ≤ A) (hv1 : 1 ≤ v) (hvA : v ≤ A)
    (hj1 : 1 ≤ j) (hjA : j ≤ A) (hs : |s| = (j : ℤ))
    (hL : 20 * (2 * A ^ 3 + 2) + 20 * (625 * (2 * A + 1)) + 1000 ≤ Nat.log 2 T) :
    let P : Finset ℕ := (Finset.Icc 1 (A * T)).filter fun p : ℕ =>
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (u : ℤ) * (p : ℤ) + s = (v : ℤ) * (q : ℤ)
    ((Nat.log 2 T + 1 : ℕ) : ℚ) ^ 2 * (P.card : ℚ) ≤
      (10001 * (A : ℚ) ^ 7) * (T : ℚ) := by
  classical
  intro P
  set L : ℕ := Nat.log 2 T
  set z : ℕ := 2 ^ (L / 5)
  set Y : ℕ := 2 ^ (L / 10)
  set r : ℕ := L / 20
  set M : ℕ := 2 * u * v * j
  have hT_pos : 0 < T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    have hL0 : L = 0 := by simp [L, hT0]
    omega
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 hT_pos.ne'
  have hz1 : 1 ≤ z := Nat.one_le_two_pow
  have hY2 : Y ^ 2 ≤ z := by
    dsimp [Y, z]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hM_le : M ≤ 2 * A ^ 3 := by
    have h1 : u * v ≤ A * A := Nat.mul_le_mul huA hvA
    have h2 : u * v * j ≤ A * A * A := Nat.mul_le_mul h1 hjA
    have h3 : A * A * A = A ^ 3 := by ring
    have h4 : M = 2 * (u * v * j) := by dsimp [M]; ring
    omega
  have hMY : M * 2 ^ r ≤ Y := by
    have hM_pow : M ≤ 2 ^ (L / 10 - r) := by
      have h1 : L / 10 - r ≥ 2 * A ^ 3 := by dsimp [r]; omega
      exact (hM_le.trans h1).trans (le_of_lt Nat.lt_two_pow_self)
    calc
      M * 2 ^ r ≤ 2 ^ (L / 10 - r) * 2 ^ r := Nat.mul_le_mul_right _ hM_pow
      _ = 2 ^ (L / 10 - r + r) := (pow_add 2 _ _).symm
      _ = Y := by
        dsimp [Y, r]
        congr 1
        omega
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  -- Split P into p ≤ A * z + A and p > A * z + A
  let S := (Finset.Icc 1 (A * T)).filter fun n =>
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ M → ¬ (ℓ : ℤ) ∣ linPoly u s n
  have hsub : P ⊆ Finset.Icc 1 (A * z + A) ∪ S := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hI := Finset.mem_Icc.mp hmem.1
    obtain ⟨hp_pr, q, hq_pr, heq⟩ := hmem.2
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ A * z + A
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hI.1, hsmall⟩)
    · right
      dsimp [S]
      rw [Finset.mem_filter]
      refine ⟨hmem.1, fun ℓ hℓp hℓz hℓM hℓf => ?_⟩
      have hℓ_dvd : (ℓ : ℤ) ∣ (p : ℤ) ∨ (ℓ : ℤ) ∣ (u : ℤ) * (p : ℤ) + s :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓp)).dvd_or_dvd hℓf
      rcases hℓ_dvd with h1 | h2
      · have hℓp_nat : ℓ ∣ p := Int.ofNat_dvd.mp h1
        have hpeq : p = ℓ := ((hp_pr.eq_one_or_self_of_dvd ℓ hℓp_nat).resolve_left hℓp.ne_one).symm
        have : p ≤ A * z + A := by
          have : z ≤ A * z := by nlinarith
          omega
        exact hsmall this
      · rw [heq] at h2
        have hℓvq : ℓ ∣ v * q := Int.ofNat_dvd.mp (by simpa only [← Nat.cast_mul] using h2)
        rcases hℓp.dvd_mul.mp hℓvq with hℓv | hℓq
        · exact hℓM (dvd_trans hℓv ⟨2 * u * j, by dsimp [M]; ring⟩)
        · have hqeq : q = ℓ := ((hq_pr.eq_one_or_self_of_dvd ℓ hℓq).resolve_left hℓp.ne_one).symm
          have hup : (u : ℤ) * (p : ℤ) ≤ (v : ℤ) * (ℓ : ℤ) + (j : ℤ) := by
            have : -(j : ℤ) ≤ s := by linarith [(abs_le.mp hs.le).1]
            rw [hqeq] at heq
            linarith
          have hup_nat : u * p ≤ v * ℓ + j := by exact_mod_cast hup
          have hp_le : p ≤ A * z + A := by
            have h1 : p ≤ u * p := Nat.le_mul_of_pos_left p hu1
            have h2 : v * ℓ ≤ A * z := Nat.mul_le_mul hvA hℓz
            omega
          exact hsmall hp_le
  have hcard_le : (P.card : ℚ) ≤ (A * z + A : ℕ) + (S.card : ℚ) := by
    have hnat : P.card ≤ (A * z + A) + S.card := by
      calc
        P.card ≤ (Finset.Icc 1 (A * z + A) ∪ S).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (A * z + A)).card + S.card := Finset.card_union_le _ _
        _ = (A * z + A) + S.card := by simp
    exact_mod_cast hnat
  have hM2 : 2 ∣ M := ⟨u * v * j, by dsimp [M]; ring⟩
  have hMu : u ∣ M := ⟨2 * v * j, by dsimp [M]; ring⟩
  have hMj : j ∣ M := ⟨2 * u * v, by dsimp [M]; ring⟩
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ u * v := Nat.mul_pos hu1 hv1
    have h2 : 1 ≤ u * v * j := Nat.mul_pos h1 hj1
    have h4 : M = 2 * (u * v * j) := by dsimp [M]; ring
    omega
  have hsieve := sieve_count_bound (X := A * T) hM2 hMu hMj hM1 hs hz1 hY2 hMY hr1
  change (S.card : ℚ) ≤ ((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) + (z : ℚ) ^ 4 at hsieve
  have hL25 : L + 1 ≤ 25 * r := by dsimp [r]; omega
  have hmain_term :
      ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2)) ≤
        10000 * (A : ℚ) ^ 7 * (T : ℚ) := by
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr1
    have hL25_q : ((L + 1 : ℕ) : ℚ) ≤ 25 * (r : ℚ) := by exact_mod_cast hL25
    have hLsq : ((L + 1 : ℕ) : ℚ) ^ 2 ≤ 625 * (r : ℚ) ^ 2 := by
      calc
        ((L + 1 : ℕ) : ℚ) ^ 2 ≤ (25 * (r : ℚ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL25_q 2
        _ = 625 * (r : ℚ) ^ 2 := by ring
    have hMq : (M : ℚ) ≤ 2 * (A : ℚ) ^ 3 := by exact_mod_cast hM_le
    have hMsq : (M : ℚ) ^ 2 ≤ 4 * (A : ℚ) ^ 6 := by
      calc
        (M : ℚ) ^ 2 ≤ (2 * (A : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hMq 2
        _ = 4 * (A : ℚ) ^ 6 := by ring
    have hdiv : ((L + 1 : ℕ) : ℚ) ^ 2 / (r : ℚ) ^ 2 ≤ 625 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      exact hLsq
    calc
      ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2))
          = (((L + 1 : ℕ) : ℚ) ^ 2 / (r : ℚ) ^ 2) * (4 * (A : ℚ) * (T : ℚ) * (M : ℚ) ^ 2) := by
        push_cast; ring
      _ ≤ 625 * (4 * (A : ℚ) * (T : ℚ) * (4 * (A : ℚ) ^ 6)) := by
        refine mul_le_mul hdiv ?_ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left hMsq (by positivity)
      _ = 10000 * (A : ℚ) ^ 7 * (T : ℚ) := by ring
  have herr_term :
      ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * z + A : ℕ) : ℚ) + (z : ℚ) ^ 4) ≤
        (A : ℚ) ^ 7 * (T : ℚ) := by
    have hz_small : (L + 1) ^ 2 * (2 * A + 1) ≤ z := by
      have hr4 : r ^ 4 ≤ z := by
        have h1 : r ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self
        have h2 : r ^ 4 ≤ (2 ^ r) ^ 4 := Nat.pow_le_pow_left h1 4
        have h3 : (2 ^ r) ^ 4 ≤ z := by
          dsimp [z, r]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact h2.trans h3
      have h625 : 625 * (2 * A + 1) ≤ r := by dsimp [r]; omega
      have hLsq : (L + 1) ^ 2 ≤ 625 * r ^ 2 := by
        calc
          (L + 1) ^ 2 ≤ (25 * r) ^ 2 := Nat.pow_le_pow_left hL25 2
          _ = 625 * r ^ 2 := by ring
      have hmul : (L + 1) ^ 2 * (2 * A + 1) ≤ r ^ 4 := by
        calc
          (L + 1) ^ 2 * (2 * A + 1) ≤ (625 * r ^ 2) * (2 * A + 1) :=
            Nat.mul_le_mul_right _ hLsq
          _ = (625 * (2 * A + 1)) * r ^ 2 := by ring
          _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ h625
          _ = r ^ 3 * 1 := by ring
          _ ≤ r ^ 3 * r := Nat.mul_le_mul_left _ hr1
          _ = r ^ 4 := by ring
      exact hmul.trans hr4
    have hz5 : z ^ 5 ≤ T := by
      have h1 : z ^ 5 ≤ 2 ^ L := by
        dsimp [z]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans h2L_le
    have hsum_nat : A * z + A + z ^ 4 ≤ (2 * A + 1) * z ^ 4 := by
      have hz_le4 : z ≤ z ^ 4 := by
        calc
          z = z * 1 := (mul_one z).symm
          _ ≤ z * z ^ 3 := Nat.mul_le_mul_left z (Nat.one_le_pow 3 z hz1)
          _ = z ^ 4 := by ring
      have h1_le4 : 1 ≤ z ^ 4 := Nat.one_le_pow 4 z hz1
      nlinarith
    have hprod_nat : (L + 1) ^ 2 * (A * z + A + z ^ 4) ≤ T := by
      calc
        (L + 1) ^ 2 * (A * z + A + z ^ 4)
            ≤ (L + 1) ^ 2 * ((2 * A + 1) * z ^ 4) := Nat.mul_le_mul_left _ hsum_nat
        _ = ((L + 1) ^ 2 * (2 * A + 1)) * z ^ 4 := by ring
        _ ≤ z * z ^ 4 := Nat.mul_le_mul_right _ hz_small
        _ = z ^ 5 := by ring
        _ ≤ T := hz5
    have hA7 : 1 ≤ A ^ 7 := Nat.one_le_pow 7 A hA
    have hprod_A7 : (L + 1) ^ 2 * (A * z + A + z ^ 4) ≤ A ^ 7 * T := by
      calc
        (L + 1) ^ 2 * (A * z + A + z ^ 4) ≤ 1 * T := by simpa using hprod_nat
        _ ≤ A ^ 7 * T := Nat.mul_le_mul_right T hA7
    exact_mod_cast hprod_A7
  calc
    ((L + 1 : ℕ) : ℚ) ^ 2 * (P.card : ℚ)
        ≤ ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * z + A : ℕ) : ℚ) + (S.card : ℚ)) :=
      mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ ≤ ((L + 1 : ℕ) : ℚ) ^ 2 *
          (((A * z + A : ℕ) : ℚ) +
            (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2) + (z : ℚ) ^ 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    _ = ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * T : ℕ) : ℚ) * (4 * (M : ℚ) ^ 2) / ((r : ℚ) ^ 2)) +
          ((L + 1 : ℕ) : ℚ) ^ 2 * (((A * z + A : ℕ) : ℚ) + (z : ℚ) ^ 4) := by ring
    _ ≤ 10000 * (A : ℚ) ^ 7 * (T : ℚ) + (A : ℚ) ^ 7 * (T : ℚ) :=
      add_le_add hmain_term herr_term
    _ = (10001 * (A : ℚ) ^ 7) * (T : ℚ) := by ring

theorem main_proof : OMA.R_oeis_a387231_c2_R3.H3 := by
  classical
  intro A C
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨0, fun T _ => ⟨∅, by simp, ?_⟩⟩
    intro r p q k u v j _ _ _ _ _ hk0 hkA
    omega
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨0, fun T _ => ⟨Finset.Icc 0 (A * (A * T) * (A * T)), by simp, ?_⟩⟩
    intro r p q k u v j _ _ _ hrT hpT _ hkA _ _ _ _ _ _ _
    rw [Finset.mem_Icc]
    refine ⟨Nat.zero_le _, ?_⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul hkA hrT) hpT
  have hA : 1 ≤ A := by omega
  have hC : 1 ≤ C := by omega
  let Lmin : ℕ := 400040 * C * A ^ 12 + (20 * (2 * A ^ 3 + 2) + 20 * (625 * (2 * A + 1)) + 1000)
  refine ⟨2 ^ Lmin, ?_⟩
  intro T hT
  set L : ℕ := Nat.log 2 T
  have hL_ge : Lmin ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_lt hT)
  have hL_sub : 20 * (2 * A ^ 3 + 2) + 20 * (625 * (2 * A + 1)) + 1000 ≤ Nat.log 2 T :=
    (Nat.le_add_left _ _).trans hL_ge
  have hL_dom_nat : 400040 * C * A ^ 12 ≤ L + 1 :=
    ((Nat.le_add_right _ _).trans hL_ge).trans (Nat.le_succ L)
  clear hT hL_ge Lmin
  let Pr : Finset ℕ := (Finset.Icc 1 (A * T)).filter Nat.Prime
  let Ppair : ℕ → ℕ → ℕ → Bool → Finset ℕ := fun u v j sgn =>
    (Finset.Icc 1 (A * T)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧
        (u : ℤ) * (p : ℤ) + (if sgn then (j : ℤ) else -(j : ℤ)) = (v : ℤ) * (q : ℤ)
  let E : Finset ℕ :=
    (Finset.Icc 1 A).biUnion fun k =>
      (Finset.Icc 1 A).biUnion fun u =>
        (Finset.Icc 1 A).biUnion fun v =>
          (Finset.Icc 1 A).biUnion fun j =>
            ({true, false} : Finset Bool).biUnion fun sgn =>
              Pr.biUnion fun r =>
                (Ppair u v j sgn).image fun p => k * r * p
  refine ⟨E, ?_, ?_⟩
  · have hE_card : E.card ≤
        ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
          ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
            Pr.card * (Ppair u v j sgn).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun sgn _ => ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ r ∈ Pr, ((Ppair u v j sgn).image fun p => k * r * p).card
            ≤ ∑ _r ∈ Pr, (Ppair u v j sgn).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Pr.card * (Ppair u v j sgn).card := by rw [Finset.sum_const, smul_eq_mul]
    have hPr_bound : ((L + 1 : ℕ) : ℚ) * (Pr.card : ℚ) ≤ 20 * (A : ℚ) * (T : ℚ) := by
      have hlog_le : L ≤ Nat.log 2 (A * T) :=
        Nat.log_mono_right (Nat.le_mul_of_pos_left T hA)
      have hnat : (L + 1) * Pr.card ≤ 20 * (A * T) := by
        calc
          (L + 1) * Pr.card ≤ (Nat.log 2 (A * T) + 1) * Pr.card :=
            Nat.mul_le_mul_right _ (by omega)
          _ ≤ 20 * (A * T) := chebyshev_upper (A * T)
      have hq : ((L + 1 : ℕ) : ℚ) * (Pr.card : ℚ) ≤ ((20 * (A * T) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    have hpair_bound : ∀ u ∈ Finset.Icc 1 A, ∀ v ∈ Finset.Icc 1 A, ∀ j ∈ Finset.Icc 1 A,
        ∀ sgn ∈ ({true, false} : Finset Bool),
        ((L + 1 : ℕ) : ℚ) ^ 3 * ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) ≤
          (200020 * (A : ℚ) ^ 8) * (T : ℚ) ^ 2 := by
      intro u hu v hv j hj sgn _
      have huI := Finset.mem_Icc.mp hu
      have hvI := Finset.mem_Icc.mp hv
      have hjI := Finset.mem_Icc.mp hj
      have hs_abs : |(if sgn then (j : ℤ) else -(j : ℤ))| = (j : ℤ) := by
        cases sgn <;> simp
      have hp := linear_prime_pair_count hA huI.1 huI.2 hvI.1 hvI.2 hjI.1 hjI.2 hs_abs hL_sub
      change ((L + 1 : ℕ) : ℚ) ^ 2 * ((Ppair u v j sgn).card : ℚ) ≤
          (10001 * (A : ℚ) ^ 7) * (T : ℚ) at hp
      calc
        ((L + 1 : ℕ) : ℚ) ^ 3 * ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ)
            = (((L + 1 : ℕ) : ℚ) * (Pr.card : ℚ)) *
              (((L + 1 : ℕ) : ℚ) ^ 2 * ((Ppair u v j sgn).card : ℚ)) := by
          push_cast; ring
        _ ≤ (20 * (A : ℚ) * (T : ℚ)) * ((10001 * (A : ℚ) ^ 7) * (T : ℚ)) :=
          mul_le_mul hPr_bound hp
            (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        _ = (200020 * (A : ℚ) ^ 8) * (T : ℚ) ^ 2 := by ring
    have hE3 : ((L + 1 : ℕ) : ℚ) ^ 3 * (E.card : ℚ) ≤
        (400040 * (A : ℚ) ^ 12) * (T : ℚ) ^ 2 := by
      have hE_q : (E.card : ℚ) ≤
          ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
            ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
              ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) := by
        exact_mod_cast hE_card
      calc
        ((L + 1 : ℕ) : ℚ) ^ 3 * (E.card : ℚ)
            ≤ ((L + 1 : ℕ) : ℚ) ^ 3 *
                ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
                  ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
                    ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hE_q (by positivity)
        _ = ∑ _k ∈ Finset.Icc 1 A, ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 A,
              ∑ j ∈ Finset.Icc 1 A, ∑ sgn ∈ ({true, false} : Finset Bool),
                ((L + 1 : ℕ) : ℚ) ^ 3 * ((Pr.card * (Ppair u v j sgn).card : ℕ) : ℚ) := by
          simp only [Finset.mul_sum]
        _ ≤ ∑ _k ∈ Finset.Icc 1 A, ∑ _u ∈ Finset.Icc 1 A, ∑ _v ∈ Finset.Icc 1 A,
              ∑ _j ∈ Finset.Icc 1 A, ∑ _sgn ∈ ({true, false} : Finset Bool),
                (200020 * (A : ℚ) ^ 8) * (T : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun u hu =>
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j hj =>
              Finset.sum_le_sum fun sgn hsgn => hpair_bound u hu v hv j hj sgn hsgn
        _ = (400040 * (A : ℚ) ^ 12) * (T : ℚ) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          have hpair2 : ({true, false} : Finset Bool).card = 2 := by simp
          rw [hpair2]
          push_cast
          ring
    have hL_dom : (400040 * (C : ℚ) * (A : ℚ) ^ 12) ≤ ((L + 1 : ℕ) : ℚ) := by
      exact_mod_cast hL_dom_nat
    have hL1_pos : (0 : ℚ) < ((L + 1 : ℕ) : ℚ) := by positivity
    have hfinal_q : ((C * (L + 1) ^ 2 * E.card : ℕ) : ℚ) ≤ ((T ^ 2 : ℕ) : ℚ) := by
      have hmul : ((L + 1 : ℕ) : ℚ) * ((C * (L + 1) ^ 2 * E.card : ℕ) : ℚ) ≤
          ((L + 1 : ℕ) : ℚ) * ((T ^ 2 : ℕ) : ℚ) := by
        calc
          ((L + 1 : ℕ) : ℚ) * ((C * (L + 1) ^ 2 * E.card : ℕ) : ℚ)
              = (C : ℚ) * (((L + 1 : ℕ) : ℚ) ^ 3 * (E.card : ℚ)) := by push_cast; ring
          _ ≤ (C : ℚ) * ((400040 * (A : ℚ) ^ 12) * (T : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_left hE3 (by positivity)
          _ = (400040 * (C : ℚ) * (A : ℚ) ^ 12) * (T : ℚ) ^ 2 := by ring
          _ ≤ ((L + 1 : ℕ) : ℚ) * (T : ℚ) ^ 2 :=
            mul_le_mul_of_nonneg_right hL_dom (by positivity)
          _ = ((L + 1 : ℕ) : ℚ) * ((T ^ 2 : ℕ) : ℚ) := by push_cast; ring
      exact le_of_mul_le_mul_left hmul hL1_pos
    exact_mod_cast hfinal_q
  · intro r p q k u v j hr hp hq hrT hpT hk0 hkA hu0 huA hv0 hvA hj0 hjA hrel
    have hk_mem : k ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hk0, hkA⟩
    have hu_mem : u ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hu0, huA⟩
    have hv_mem : v ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hv0, hvA⟩
    have hj_mem : j ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hj0, hjA⟩
    have hr_mem : r ∈ Pr := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos, hrT⟩, hr⟩
    rcases hrel with hplus | hminus
    · have hp_mem : p ∈ Ppair u v j true := by
        dsimp [Ppair]
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp.pos, hpT⟩, hp, q, hq, ?_⟩
        exact_mod_cast hplus
      dsimp [E]
      exact Finset.mem_biUnion.mpr ⟨k, hk_mem,
        Finset.mem_biUnion.mpr ⟨u, hu_mem,
          Finset.mem_biUnion.mpr ⟨v, hv_mem,
            Finset.mem_biUnion.mpr ⟨j, hj_mem,
              Finset.mem_biUnion.mpr ⟨true, by simp,
                Finset.mem_biUnion.mpr ⟨r, hr_mem,
                  Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩⟩⟩⟩⟩⟩⟩
    · have hp_mem : p ∈ Ppair u v j false := by
        dsimp [Ppair]
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp.pos, hpT⟩, hp, q, hq, ?_⟩
        have h1 : (v : ℤ) * (q : ℤ) + (j : ℤ) = (u : ℤ) * (p : ℤ) := by exact_mod_cast hminus
        linarith
      dsimp [E]
      exact Finset.mem_biUnion.mpr ⟨k, hk_mem,
        Finset.mem_biUnion.mpr ⟨u, hu_mem,
          Finset.mem_biUnion.mpr ⟨v, hv_mem,
            Finset.mem_biUnion.mpr ⟨j, hj_mem,
              Finset.mem_biUnion.mpr ⟨false, by simp,
                Finset.mem_biUnion.mpr ⟨r, hr_mem,
                  Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩⟩⟩⟩⟩⟩⟩

end OMA.P_oeis_a387231_c2_R3_H3

theorem OMA.solution : OMA.R_oeis_a387231_c2_R3.H3 :=
  OMA.P_oeis_a387231_c2_R3_H3.main_proof
