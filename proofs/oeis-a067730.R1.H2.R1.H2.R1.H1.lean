import OMAReductions.R_oeis_a067730_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a067730.R1.H2.R1.H2.R1.H1`: the `n - 1 = 5 t^2` four-prime successor branch of A067730

Exact Lean 4 proof of `OMA.R_oeis_a067730_R1_H2_R1_H2_R1.H1`:
for `n > 470` even with `¬ 4 ∣ n`, `(n - 1).primeFactors.card ≤ 3`, `(n + 1).primeFactors.card = 4`,
no odd prime `q ≤ 23` dividing `n`, and `n - 1 = 5 * t ^ 2` with `11 ∣ n + 1` and `13 ∣ n + 1`,
we have `sigma 1 (n - 1) + sigma 1 (n + 1) ≠ sigma 1 (2 * n)`.

Method:
1. Since `n + 1 = 5 * t ^ 2 + 2`, quadratic residue tests exclude `3, 17, 29, 31` from dividing
   `n + 1`, while `3 ∤ n` forces `3 ∣ n - 1` (alongside `5 ∣ n - 1`).
2. Using `OMA.OddSigmaHelpers.sigma_upper` and `sigma_double` (`7 * n ≤ 2 * sigma 1 (2 * n)`),
   exact rational Euler-factor upper bounds eliminate every prime-support configuration except the
   sole residual pair `left = {3, 5, 7}` and `right = {11, 13, 19, 23}` (in all four eliminated
   cases, `A_L + A_R < 7/2` and `A_R < A_L`, giving `σ(n-1) + σ(n+1) < 7n/2 ≤ σ(2n)`).
3. In the sole residual support `(n + 1).primeFactors = {11, 13, 19, 23}` with `7 ∣ n - 1`,
   writing `n + 1 = D * u ^ 2` with squarefree `D ∣ 11 * 13 * 19 * 23` and testing congruences
   modulo `3, 5, 7, 8` (`n + 1 ≡ 2 (mod 3, 5, 7)` and `n + 1 ≡ 7 (mod 8)`) eliminates 15 of the 16
   choices, leaving only `D = 23`, i.e. `23 * u ^ 2 = 5 * t ^ 2 + 2`.
4. Infinite descent on `t` via the Pell automorphism `(1126, 105)` of `X^2 - 115 Y^2 = 1`
   (`u' = 1126 u - 525 t`, `t' = 1126 t - 2415 u`, strictly decreasing for `t ≥ 16` and preserving
   `u' ≡ -u (mod 7)`, with unique base solution `(u, t) = (7, 15)` for `t ≤ 15`) proves `7 ∣ u`
   for every solution of `23 * u ^ 2 = 5 * t ^ 2 + 2`. Hence `7 ∣ n + 1` and `7 ∣ n - 1`,
   contradicting `7 ∤ 2`.

Attribution:
- OEIS A067730 conjecture: Benoit Cloitre (Feb 18, 2002).
- Problem statement `statements/oeis-a067730.lean`: `@chmillera-hub`.
- Parent reductions `oeis-a067730.R1` (`OMA.OddSigmaHelpers`, PR #8908 by `@Iraeeee`),
  `oeis-a067730.R1.H2.R1`, and `oeis-a067730.R1.H2.R1.H2.R1` (PR #177935 by `@vincentmele`).
- Step `oeis-a067730.R1.H2.R1.H2.R1.H1` formalization: `@bdolan02` (Math Neon 3).
-/

namespace OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1

open ArithmeticFunction Finset OMA.OddSigmaHelpers

private lemma not_two_dvd_sub_one {n : ℕ} (hn : 470 < n) (he : Even n) : ¬ 2 ∣ n - 1 := by
  obtain ⟨k, rfl⟩ := he
  rintro ⟨m, hm⟩
  omega

private lemma not_two_dvd_add_one {n : ℕ} (he : Even n) : ¬ 2 ∣ n + 1 := by
  obtain ⟨k, rfl⟩ := he
  rintro ⟨m, hm⟩
  omega

private lemma three_dvd_sub_one {n : ℕ} (hn : 470 < n) (h3n : ¬ 3 ∣ n) (h3R : ¬ 3 ∣ n + 1) :
    3 ∣ n - 1 := by
  have hlt := Nat.mod_lt n (show 0 < 3 by decide)
  interval_cases hmod : n % 3
  · exact (h3n (Nat.dvd_of_mod_eq_zero hmod)).elim
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · exact (h3R (Nat.dvd_of_mod_eq_zero (by omega))).elim

private lemma not_dvd_both_neighbors {n p : ℕ} (hn : 470 < n) (hp : 2 < p)
    (hL : p ∣ n - 1) (hR : p ∣ n + 1) : False := by
  have h2 : p ∣ (n + 1) - (n - 1) := Nat.dvd_sub hR hL
  have heq : (n + 1) - (n - 1) = 2 := by omega
  rw [heq] at h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
  omega

private lemma not_dvd_five_sq_add_two {t q : ℕ} (hq : q ∈ ([3, 17, 29, 31] : List ℕ)) :
    ¬ q ∣ 5 * t ^ 2 + 2 := by
  intro hdvd
  have h0 : (5 * (t % q) ^ 2 + 2) % q = 0 := by
    have hm : (5 * t ^ 2 + 2) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hm
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have hlt := Nat.mod_lt t (show 0 < 3 by decide)
    interval_cases (t % 3) <;> norm_num at h0
  · have hlt := Nat.mod_lt t (show 0 < 17 by decide)
    interval_cases (t % 17) <;> norm_num at h0
  · have hlt := Nat.mod_lt t (show 0 < 29 by decide)
    interval_cases (t % 29) <;> norm_num at h0
  · have hlt := Nat.mod_lt t (show 0 < 31 by decide)
    interval_cases (t % 31) <;> norm_num at h0

private lemma euler_prod_bound {m k B : ℕ} (hm : m ≠ 0) (S : Finset ℕ)
    (hS : S ⊆ m.primeFactors) (hcard : m.primeFactors.card ≤ k) (hB : 2 ≤ B)
    (hge : ∀ p ∈ m.primeFactors, p ∉ S → B ≤ p) :
    (sigma 1 m : ℚ) ≤
      ((∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) * ((B : ℚ) / ((B : ℚ) - 1)) ^ (k - S.card)) *
        (m : ℚ) := by
  let c : ℕ → ℚ := fun p => if p ∈ S then (p : ℚ) / ((p : ℚ) - 1) else (B : ℚ) / ((B : ℚ) - 1)
  have hB1 : (1 : ℚ) ≤ (B : ℚ) - 1 := by
    have : (2 : ℚ) ≤ B := by exact_mod_cast hB
    linarith
  have hBpos : (0 : ℚ) < (B : ℚ) - 1 := by linarith
  have hBfrac : (1 : ℚ) ≤ (B : ℚ) / ((B : ℚ) - 1) := by
    rw [le_div_iff₀ hBpos]
    linarith
  have hup := sigma_upper hm c (by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hpr.two_le
    have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    by_cases hpS : p ∈ S
    · simp only [c, if_pos hpS]
      refine ⟨(le_div_iff₀ hpm1).mpr (by linarith), ?_⟩
      field_simp
      linarith
    · simp only [c, if_neg hpS]
      have hpB : (B : ℚ) ≤ p := by exact_mod_cast hge p hp hpS
      refine ⟨hBfrac, ?_⟩
      field_simp
      nlinarith)
  have hsplit : m.primeFactors = S ∪ (m.primeFactors \ S) := (Finset.union_sdiff_of_subset hS).symm
  have hdisj : Disjoint S (m.primeFactors \ S) := disjoint_sdiff
  have hprod : ∏ p ∈ m.primeFactors, c p =
      (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
        ((B : ℚ) / ((B : ℚ) - 1)) ^ (m.primeFactors \ S).card := by
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      simp [c, hp]
    · calc
        ∏ p ∈ m.primeFactors \ S, c p = ∏ _p ∈ m.primeFactors \ S, (B : ℚ) / ((B : ℚ) - 1) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          simp [c, (Finset.mem_sdiff.mp hp).2]
        _ = ((B : ℚ) / ((B : ℚ) - 1)) ^ (m.primeFactors \ S).card := Finset.prod_const _
  have hsdiff_card : (m.primeFactors \ S).card ≤ k - S.card := by
    rw [Finset.card_sdiff_of_subset hS]
    omega
  have hpow : ((B : ℚ) / ((B : ℚ) - 1)) ^ (m.primeFactors \ S).card ≤
      ((B : ℚ) / ((B : ℚ) - 1)) ^ (k - S.card) :=
    pow_le_pow_right₀ hBfrac hsdiff_card
  have hSnonneg : (0 : ℚ) ≤ ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hpr.two_le
    exact div_nonneg (by positivity) (by linarith)
  have hm_nonneg : (0 : ℚ) ≤ m := by positivity
  rw [hprod] at hup
  exact hup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hSnonneg) hm_nonneg)

private lemma contra_of_abundancy {n : ℕ} (hn : 470 < n) (he : Even n)
    (heq : sigma 1 (n - 1) + sigma 1 (n + 1) = sigma 1 (2 * n))
    {AL AR : ℚ} (hL : (sigma 1 (n - 1) : ℚ) ≤ AL * ((n - 1 : ℕ) : ℚ))
    (hR : (sigma 1 (n + 1) : ℚ) ≤ AR * ((n : ℚ) + 1))
    (hsum : AL + AR < 7 / 2) (hdiff : AR ≤ AL) : False := by
  have hdown := sigma_double (by omega : 0 < n) he
  have hdownQ : 7 * (n : ℚ) ≤ 2 * (sigma 1 (2 * n) : ℚ) := by exact_mod_cast hdown
  have heqQ : (sigma 1 (n - 1) : ℚ) + (sigma 1 (n + 1) : ℚ) = (sigma 1 (2 * n) : ℚ) := by
    exact_mod_cast heq
  have hnm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hnm1] at hL
  have hnQ : (470 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  nlinarith

private lemma prime_ge_7 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    7 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | contradiction

private lemma prime_ge_17 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) : 17 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | contradiction

private lemma prime_ge_19 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) : 19 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | contradiction

private lemma prime_ge_23 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) (h19 : p ≠ 19) : 23 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | contradiction

private lemma prime_ge_37 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) (h19 : p ≠ 19)
    (h23 : p ≠ 23) (h29 : p ≠ 29) (h31 : p ≠ 31) : 37 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | contradiction

private lemma mod_eight_of_five_sq {n t : ℕ} (hn : 470 < n) (he : Even n)
    (ht : n - 1 = 5 * t ^ 2) : (n + 1) % 8 = 7 := by
  obtain ⟨k, hk⟩ := he
  have hodd : (5 * t ^ 2) % 2 = 1 := by omega
  have ht2 : t % 2 = 1 := by
    have hlt := Nat.mod_lt t (show 0 < 2 by decide)
    have hp := Nat.pow_mod t 2 2
    have h5 : (5 * (t % 2) ^ 2) % 2 = 1 := by
      rw [Nat.mul_mod, hp] at hodd
      simpa [Nat.mul_mod] using hodd
    interval_cases (t % 2) <;> omega
  have h28 : (t % 8) % 2 = 1 := by omega
  have htsq8 : t ^ 2 % 8 = 1 := by
    have hlt := Nat.mod_lt t (show 0 < 8 by decide)
    rw [Nat.pow_mod]
    interval_cases (t % 8) <;> omega
  have hr : n + 1 = 5 * t ^ 2 + 2 := by omega
  rw [hr]
  omega

private lemma mod_two_of_dvd_sub {n p : ℕ} (hn : 470 < n) (hL : p ∣ n - 1) (hp : 2 < p) :
    (n + 1) % p = 2 := by
  have h0 : (n - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hL
  have hr : n + 1 = (n - 1) + 2 := by omega
  rw [hr, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]

private lemma determine_right_D {D u : ℕ}
    (hD : D ∈ ([1, 11, 13, 143, 19, 209, 247, 2717, 23, 253, 299, 3289, 437, 4807, 5681, 62491] :
      List ℕ))
    (h3 : D * u ^ 2 % 3 = 2) (h5 : D * u ^ 2 % 5 = 2)
    (h7 : D * u ^ 2 % 7 = 2) (h8 : D * u ^ 2 % 8 = 7) : D = 23 := by
  have hcheck :
      ([1, 11, 13, 143, 19, 209, 247, 2717, 23, 253, 299, 3289, 437, 4807, 5681, 62491] :
        List ℕ).all (fun d =>
          decide (∀ a : Fin 3, (d * a.1 ^ 2) % 3 ≠ 2) ||
          decide (∀ a : Fin 5, (d * a.1 ^ 2) % 5 ≠ 2) ||
          decide (∀ a : Fin 7, (d * a.1 ^ 2) % 7 ≠ 2) ||
          decide (∀ a : Fin 8, (d * a.1 ^ 2) % 8 ≠ 7) || (d == 23)) = true := by
    decide
  have h := List.all_eq_true.mp hcheck D hD
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (((h' | h') | h') | h') | rfl
  · exact absurd (by rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]; exact h3)
      (h' ⟨u % 3, Nat.mod_lt u (by decide)⟩)
  · exact absurd (by rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]; exact h5)
      (h' ⟨u % 5, Nat.mod_lt u (by decide)⟩)
  · exact absurd (by rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]; exact h7)
      (h' ⟨u % 7, Nat.mod_lt u (by decide)⟩)
  · exact absurd (by rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]; exact h8)
      (h' ⟨u % 8, Nat.mod_lt u (by decide)⟩)
  · rfl

/-- Pell descent via `(1126, 105)` of `X^2 - 115 Y^2 = 1`: every solution `(u, t)` of
`23 * u ^ 2 = 5 * t ^ 2 + 2` satisfies `7 ∣ u`. -/
private lemma seven_dvd_of_pell235 :
    ∀ t u : ℕ, 23 * u ^ 2 = 5 * t ^ 2 + 2 → 7 ∣ u := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u h
    by_cases ht15 : t ≤ 15
    · have hu7 : u ≤ 7 := by nlinarith
      interval_cases t <;> interval_cases u <;> omega
    · let u' : ℤ := 1126 * (u : ℤ) - 525 * (t : ℤ)
      let t' : ℤ := 1126 * (t : ℤ) - 2415 * (u : ℤ)
      have hZ : 23 * (u : ℤ) ^ 2 = 5 * (t : ℤ) ^ 2 + 2 := by exact_mod_cast h
      have h'Z : 23 * u' ^ 2 = 5 * t' ^ 2 + 2 := by
        have hid : 23 * u' ^ 2 - 5 * t' ^ 2 = 23 * (u : ℤ) ^ 2 - 5 * (t : ℤ) ^ 2 := by
          dsimp only [u', t']; ring
        linarith
      have h'N : 23 * u'.natAbs ^ 2 = 5 * t'.natAbs ^ 2 + 2 := by
        have : ((23 * u'.natAbs ^ 2 : ℕ) : ℤ) = ((5 * t'.natAbs ^ 2 + 2 : ℕ) : ℤ) := by
          push_cast
          rw [sq_abs, sq_abs]
          exact h'Z
        exact_mod_cast this
      have ht_lt : t'.natAbs < t := by
        have ht16 : (16 : ℤ) ≤ t := by omega
        have h1 : (2415 * (u : ℤ)) ^ 2 = 253575 * (5 * (t : ℤ) ^ 2 + 2) := by
          have : (2415 * (u : ℤ)) ^ 2 = 253575 * (23 * (u : ℤ) ^ 2) := by ring
          rw [this, hZ]
        have h2 : (1125 * (t : ℤ)) ^ 2 < (2415 * (u : ℤ)) ^ 2 := by nlinarith
        have h3 : (2415 * (u : ℤ)) ^ 2 < (1127 * (t : ℤ)) ^ 2 := by nlinarith
        have h4 : 1125 * (t : ℤ) < 2415 * (u : ℤ) := by nlinarith
        have h5 : 2415 * (u : ℤ) < 1127 * (t : ℤ) := by nlinarith
        have hsq_lt : t' ^ 2 < (t : ℤ) ^ 2 := by dsimp only [t']; nlinarith
        have hsq_nat : ((t'.natAbs : ℤ) ^ 2) < (t : ℤ) ^ 2 := by
          rw [Int.natAbs_sq]; exact hsq_lt
        have hsq_N : t'.natAbs ^ 2 < t ^ 2 := by exact_mod_cast hsq_nat
        nlinarith
      have h7u' : 7 ∣ u'.natAbs := ih t'.natAbs ht_lt u'.natAbs h'N
      have h7u'Z : (7 : ℤ) ∣ u' := Int.natCast_dvd.mpr h7u'
      have h7uZ : (7 : ℤ) ∣ (u : ℤ) := by
        have hrel : (u : ℤ) = 7 * (161 * (u : ℤ) - 75 * (t : ℤ)) - u' := by
          dsimp only [u']; ring
        rw [hrel]
        exact dvd_sub (dvd_mul_right 7 _) h7u'Z
      exact Int.natCast_dvd_natCast.mp h7uZ

private lemma residual_contra {n t : ℕ} (hn : 470 < n) (he : Even n)
    (ht : n - 1 = 5 * t ^ 2) (h3L : 3 ∣ n - 1) (h7L : 7 ∣ n - 1)
    (hRset : (n + 1).primeFactors = {11, 13, 19, 23}) : False := by
  have h5L : 5 ∣ n - 1 := ⟨t ^ 2, ht⟩
  have h3R : (n + 1) % 3 = 2 := mod_two_of_dvd_sub hn h3L (by decide)
  have h5R : (n + 1) % 5 = 2 := mod_two_of_dvd_sub hn h5L (by decide)
  have h7R_mod : (n + 1) % 7 = 2 := mod_two_of_dvd_sub hn h7L (by decide)
  have h8R : (n + 1) % 8 = 7 := mod_eight_of_five_sq hn he ht
  have hright_eq : n + 1 = 5 * t ^ 2 + 2 := by omega
  have hnzR : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hdecomp := Nat.prod_primeFactors_pow_factorization hnzR
  rw [hRset] at hdecomp
  simp only [prod_insert (by decide : (11 : ℕ) ∉ ({13, 19, 23} : Finset ℕ)),
    prod_insert (by decide : (13 : ℕ) ∉ ({19, 23} : Finset ℕ)),
    prod_insert (by decide : (19 : ℕ) ∉ ({23} : Finset ℕ)), prod_singleton] at hdecomp
  let d := (n + 1).factorization 11
  let e := (n + 1).factorization 13
  let f := (n + 1).factorization 19
  let g := (n + 1).factorization 23
  change n + 1 = 11 ^ d * (13 ^ e * (19 ^ f * 23 ^ g)) at hdecomp
  let D := 11 ^ (d % 2) * (13 ^ (e % 2) * (19 ^ (f % 2) * 23 ^ (g % 2)))
  let u := 11 ^ (d / 2) * (13 ^ (e / 2) * (19 ^ (f / 2) * 23 ^ (g / 2)))
  have splitpow (p k : ℕ) : p ^ k = p ^ (k % 2) * (p ^ (k / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    exact (Nat.mod_add_div' k 2).symm
  have hsq : n + 1 = D * u ^ 2 := by
    rw [hdecomp, splitpow 11 d, splitpow 13 e, splitpow 19 f, splitpow 23 g]
    dsimp only [D, u]
    ring
  have hD_mem : D ∈ ([1, 11, 13, 143, 19, 209, 247, 2717, 23, 253, 299, 3289, 437, 4807, 5681,
      62491] : List ℕ) := by
    dsimp only [D]
    have hd : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
    have he2 : e % 2 = 0 ∨ e % 2 = 1 := Nat.mod_two_eq_zero_or_one e
    have hf : f % 2 = 0 ∨ f % 2 = 1 := Nat.mod_two_eq_zero_or_one f
    have hg : g % 2 = 0 ∨ g % 2 = 1 := Nat.mod_two_eq_zero_or_one g
    rcases hd with hd | hd <;> rcases he2 with he2 | he2 <;>
      rcases hf with hf | hf <;> rcases hg with hg | hg <;>
      rw [hd, he2, hf, hg] <;> decide
  have hD23 : D = 23 :=
    determine_right_D hD_mem (hsq ▸ h3R) (hsq ▸ h5R) (hsq ▸ h7R_mod) (hsq ▸ h8R)
  rw [hD23] at hsq
  have hpell : 23 * u ^ 2 = 5 * t ^ 2 + 2 := hsq.symm.trans hright_eq
  have h7u : 7 ∣ u := seven_dvd_of_pell235 t u hpell
  have h7R : 7 ∣ n + 1 := by
    rw [hsq]
    exact dvd_mul_of_dvd_right (dvd_pow h7u (by decide : 2 ≠ 0)) 23
  exact not_dvd_both_neighbors hn (by decide) h7L h7R

end OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R1_H2_R1.H1 := by
  intro n hn he hleft hcard _h4 hsmall ⟨t, ht, h11, h13⟩ heq
  have hnzL : n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (lt_trans (by decide : 1 < 470) hn)
  have hnzR : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hright_eq : n + 1 = 5 * t ^ 2 + 2 := by
    have h1 : 1 ≤ n := le_of_lt (lt_trans (by decide : 1 < 470) hn)
    calc
      n + 1 = (n - 1) + (1 + 1) := by rw [← Nat.add_assoc, Nat.sub_add_cancel h1]
      _ = 5 * t ^ 2 + 2 := by rw [ht]
  have hnot2L : ¬ 2 ∣ n - 1 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_two_dvd_sub_one hn he
  have hnot2R : ¬ 2 ∣ n + 1 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_two_dvd_add_one he
  have hnot3R : ¬ 3 ∣ n + 1 := by
    rw [hright_eq]; exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_five_sq_add_two (by decide)
  have hnot17R : ¬ 17 ∣ n + 1 := by
    rw [hright_eq]; exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_five_sq_add_two (by decide)
  have hnot29R : ¬ 29 ∣ n + 1 := by
    rw [hright_eq]; exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_five_sq_add_two (by decide)
  have hnot31R : ¬ 31 ∣ n + 1 := by
    rw [hright_eq]; exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_five_sq_add_two (by decide)
  have hnot3n : ¬ 3 ∣ n := hsmall 3 (by decide) (by decide) (by decide)
  have h3L : 3 ∣ n - 1 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.three_dvd_sub_one hn hnot3n hnot3R
  have h5L : 5 ∣ n - 1 := ⟨t ^ 2, ht⟩
  have hnot5R : ¬ 5 ∣ n + 1 := fun h5R =>
    OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_both_neighbors hn (by decide) h5L h5R
  have hnot11L : ¬ 11 ∣ n - 1 := fun h11L =>
    OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_both_neighbors hn (by decide) h11L h11
  have hnot13L : ¬ 13 ∣ n - 1 := fun h13L =>
    OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_both_neighbors hn (by decide) h13L h13
  have hmemL : ∀ p : ℕ, p.Prime → p ∣ n - 1 → p ∈ (n - 1).primeFactors :=
    fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, hnzL⟩
  have hmemR : ∀ p : ℕ, p.Prime → p ∣ n + 1 → p ∈ (n + 1).primeFactors :=
    fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, hnzR⟩
  have hS35 : ({3, 5} : Finset ℕ) ⊆ (n - 1).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmemL 3 (by decide) h3L
    · exact hmemL 5 (by decide) h5L
  have hS1113 : ({11, 13} : Finset ℕ) ⊆ (n + 1).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmemR 11 (by decide) h11
    · exact hmemR 13 (by decide) h13
  have hL_ge7 : ∀ p ∈ (n - 1).primeFactors, p ∉ ({3, 5} : Finset ℕ) → 7 ≤ p := by
    intro p hp hnot
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.prime_ge_7 hpr
      (fun h => hnot2L (h ▸ hd)) hnot.1 hnot.2
  have hL_bound_gen :
      (ArithmeticFunction.sigma 1 (n - 1) : ℚ) ≤ (35 / 16 : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    have hb := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzL {3, 5} hS35 hleft
      (by decide : 2 ≤ 7) hL_ge7
    norm_num at hb
    exact hb
  by_cases h7R : 7 ∣ n + 1
  · -- Case 1: 7 ∣ n + 1 ⇒ left extra prime ≥ 17, right extra prime ≥ 19
    have hnot7L : ¬ 7 ∣ n - 1 := fun h7L =>
      OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.not_dvd_both_neighbors hn (by decide) h7L h7R
    have hL_ge17 : ∀ p ∈ (n - 1).primeFactors, p ∉ ({3, 5} : Finset ℕ) → 17 ≤ p := by
      intro p hp hnot
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.prime_ge_17 hpr
        (fun h => hnot2L (h ▸ hd)) hnot.1 hnot.2
        (fun h => hnot7L (h ▸ hd)) (fun h => hnot11L (h ▸ hd)) (fun h => hnot13L (h ▸ hd))
    have hL1 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzL {3, 5} hS35 hleft
      (by decide : 2 ≤ 17) hL_ge17
    norm_num at hL1
    have hS71113 : ({7, 11, 13} : Finset ℕ) ⊆ (n + 1).primeFactors := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hmemR 7 (by decide) h7R
      · exact hmemR 11 (by decide) h11
      · exact hmemR 13 (by decide) h13
    have hR_ge19 : ∀ p ∈ (n + 1).primeFactors, p ∉ ({7, 11, 13} : Finset ℕ) → 19 ≤ p := by
      intro p hp hnot
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.prime_ge_19 hpr
        (fun h => hnot2R (h ▸ hd)) (fun h => hnot3R (h ▸ hd)) (fun h => hnot5R (h ▸ hd))
        hnot.1 hnot.2.1 hnot.2.2 (fun h => hnot17R (h ▸ hd))
    have hR1 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzR {7, 11, 13} hS71113
      hcard.le (by decide : 2 ≤ 19) hR_ge19
    norm_num at hR1
    exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.contra_of_abundancy hn he heq hL1 hR1
      (by norm_num) (by norm_num)
  · by_cases h19R : 19 ∣ n + 1
    · by_cases h23R : 23 ∣ n + 1
      · -- Right support is exactly {11, 13, 19, 23}
        have hS4 : ({11, 13, 19, 23} : Finset ℕ) ⊆ (n + 1).primeFactors := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact hmemR 11 (by decide) h11
          · exact hmemR 13 (by decide) h13
          · exact hmemR 19 (by decide) h19R
          · exact hmemR 23 (by decide) h23R
        have hRset : (n + 1).primeFactors = {11, 13, 19, 23} := by
          apply (Finset.eq_of_subset_of_card_le hS4 ?_).symm
          rw [hcard]
          decide
        by_cases h7L : 7 ∣ n - 1
        · -- Case 5: sole residual support Left = {3, 5, 7}, Right = {11, 13, 19, 23}
          exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.residual_contra hn he ht h3L h7L hRset
        · -- Case 4: Right = {11, 13, 19, 23}, 7 ∤ n - 1 ⇒ left extra prime ≥ 17
          have hL_ge17 : ∀ p ∈ (n - 1).primeFactors, p ∉ ({3, 5} : Finset ℕ) → 17 ≤ p := by
            intro p hp hnot
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hd := Nat.dvd_of_mem_primeFactors hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.prime_ge_17 hpr
              (fun h => hnot2L (h ▸ hd)) hnot.1 hnot.2
              (fun h => h7L (h ▸ hd)) (fun h => hnot11L (h ▸ hd)) (fun h => hnot13L (h ▸ hd))
          have hL4 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzL {3, 5} hS35 hleft
            (by decide : 2 ≤ 17) hL_ge17
          norm_num at hL4
          have hR4 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzR {11, 13, 19, 23}
            hS4 hcard.le (by decide : 2 ≤ 2)
            (fun p hp hnot => by rw [hRset] at hp; exact (hnot hp).elim)
          norm_num at hR4
          exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.contra_of_abundancy hn he heq hL4 hR4
            (by norm_num) (by norm_num)
      · -- Case 3: 7 ∤ n + 1, 19 ∣ n + 1, 23 ∤ n + 1 ⇒ right extra prime ≥ 37
        have hS3 : ({11, 13, 19} : Finset ℕ) ⊆ (n + 1).primeFactors := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact hmemR 11 (by decide) h11
          · exact hmemR 13 (by decide) h13
          · exact hmemR 19 (by decide) h19R
        have hR_ge37 : ∀ p ∈ (n + 1).primeFactors, p ∉ ({11, 13, 19} : Finset ℕ) → 37 ≤ p := by
          intro p hp hnot
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hd := Nat.dvd_of_mem_primeFactors hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.prime_ge_37 hpr
            (fun h => hnot2R (h ▸ hd)) (fun h => hnot3R (h ▸ hd)) (fun h => hnot5R (h ▸ hd))
            (fun h => h7R (h ▸ hd)) hnot.1 hnot.2.1 (fun h => hnot17R (h ▸ hd))
            hnot.2.2 (fun h => h23R (h ▸ hd)) (fun h => hnot29R (h ▸ hd)) (fun h => hnot31R (h ▸ hd))
        have hR3 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzR {11, 13, 19} hS3
          hcard.le (by decide : 2 ≤ 37) hR_ge37
        norm_num at hR3
        exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.contra_of_abundancy hn he heq hL_bound_gen hR3
          (by norm_num) (by norm_num)
    · -- Case 2: 7 ∤ n + 1, 19 ∤ n + 1 ⇒ both right extra primes ≥ 23
      have hR_ge23 : ∀ p ∈ (n + 1).primeFactors, p ∉ ({11, 13} : Finset ℕ) → 23 ≤ p := by
        intro p hp hnot
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hd := Nat.dvd_of_mem_primeFactors hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.prime_ge_23 hpr
          (fun h => hnot2R (h ▸ hd)) (fun h => hnot3R (h ▸ hd)) (fun h => hnot5R (h ▸ hd))
          (fun h => h7R (h ▸ hd)) hnot.1 hnot.2 (fun h => hnot17R (h ▸ hd)) (fun h => h19R (h ▸ hd))
      have hR2 := OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.euler_prod_bound hnzR {11, 13} hS1113
        hcard.le (by decide : 2 ≤ 23) hR_ge23
      norm_num at hR2
      exact OMA.P_oeis_a067730_R1_H2_R1_H2_R1_H1.contra_of_abundancy hn he heq hL_bound_gen hR2
        (by norm_num) (by norm_num)
