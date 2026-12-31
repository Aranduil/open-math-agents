import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1

namespace OMA.P_agrawal_H3_mod3_1200

open Polynomial

private def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

private theorem isPrimeAux_iff (n : ℕ) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (isPrimeAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [isPrimeAux, true_iff]
    intro k hk hkk _
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    nlinarith
  | fuel + 1, d, hd, hle => by
    simp only [isPrimeAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hk hkk _
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [isPrimeAux_iff n fuel (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkd
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
          · exact h k (by omega) hkk hkd
        · intro h k hk hkk hkd
          exact h k (by omega) hkk hkd

private theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [h2, ↓reduceIte]
    rw [isPrimeAux_iff n n 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm hlt hdvd => ?_⟩
      rcases hdvd with ⟨r, hr⟩
      by_cases hmm : m * m ≤ n
      · exact h m hm hmm ⟨r, hr⟩
      · have hrm : r < m := by nlinarith
        have hr2 : 2 ≤ r := by nlinarith
        have hrr : r * r ≤ n := by nlinarith
        exact h r hr2 hrr ⟨m, by linarith⟩
    · rintro ⟨_, h⟩ k hk hkk hdvd
      have hlt : k < n := by nlinarith
      exact h k hk hlt hdvd

private def minFacAux (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d == 0 then d
    else minFacAux n (d + 1) fuel

private def minFacB (n : ℕ) : ℕ :=
  if n < 2 then n else minFacAux n 2 n

private theorem minFacAux_eq (n : ℕ) (hn : 1 < n) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → minFacAux n d fuel = n.minFac
  | 0, d, hd, hle, hprev => by
    simp only [minFacAux]
    have hnp : n.Prime := by
      rw [Nat.prime_def_lt']
      exact ⟨hn, fun m hm hlt hdvd => hprev m hm (by omega) hdvd⟩
    exact hnp.minFac_eq.symm
  | fuel + 1, d, hd, hle, hprev => by
    simp only [minFacAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      have hnp : n.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hn, fun m hm hlt hdvd => ?_⟩
        rcases hdvd with ⟨r, hr⟩
        by_cases hmm : m * m ≤ n
        · have hm_lt : m < d := by nlinarith
          exact hprev m hm hm_lt ⟨r, hr⟩
        · have hr2 : 2 ≤ r := by nlinarith
          have hrr : r * r ≤ n := by nlinarith
          have hr_lt : r < d := by nlinarith
          exact hprev r hr2 hr_lt ⟨m, by linarith⟩
      exact hnp.minFac_eq.symm
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte]
        have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have hle_mf : n.minFac ≤ d := Nat.minFac_le_of_dvd hd hd_dvd
        have hge_mf : d ≤ n.minFac := by
          by_contra hlt
          have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
          exact hprev n.minFac hmf_p.two_le (by omega) (Nat.minFac_dvd n)
        omega
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        apply minFacAux_eq n hn fuel (d + 1) (by omega) (by omega)
        intro k hk hlt hkd
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
        · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
        · exact hprev k hk hlt' hkd

private theorem minFacB_eq (n : ℕ) (hn : 1 < n) : minFacB n = n.minFac := by
  unfold minFacB
  have hnot : ¬ n < 2 := by omega
  simp only [hnot, ↓reduceIte]
  exact minFacAux_eq n hn n 2 (by omega) (by omega) (fun k hk hlt => by omega)

private def powMod (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := powMod b (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powMod_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → powMod b e m fuel = b ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powMod]
  | fuel + 1, e, he => by
    simp only [powMod]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [powMod_eq b m fuel (e / 2) hhalf_lt]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_succ]
        have hexp : 2 * (e / 2) + 1 = e := by omega
        rw [hexp]
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        have hexp : 2 * (e / 2) = e := by omega
        rw [hexp]

private noncomputable def foldCoeff {R : Type*} [CommRing R] (m k : ℕ) (f : R[X]) : R :=
  ∑ i ∈ Finset.range (f.natDegree + 1), if i % m = k then f.coeff i else 0

private theorem foldCoeff_eq_range {R : Type*} [CommRing R] (m k N : ℕ) (f : R[X])
    (hN : f.natDegree < N) :
    foldCoeff m k f = ∑ i ∈ Finset.range N, if i % m = k then f.coeff i else 0 := by
  unfold foldCoeff
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

private theorem foldCoeff_X_pow_sub_one_mul {R : Type*} [CommRing R] (m k : ℕ) (hm : 0 < m)
    (g : R[X]) : foldCoeff m k ((X ^ m - 1) * g) = 0 := by
  set f := (X ^ m - 1) * g
  set N := max f.natDegree (g.natDegree + m) + 1
  have hfN : f.natDegree < N := by omega
  have hgN : g.natDegree < N := by omega
  have h1 : foldCoeff m k f =
      ∑ i ∈ Finset.range (m + N), if i % m = k then f.coeff i else 0 :=
    foldCoeff_eq_range m k (m + N) f (by omega)
  rw [h1]
  have hsub : ∀ i, f.coeff i = (X ^ m * g).coeff i - g.coeff i := by
    intro i
    simp [f, sub_mul]
  have hsplit : (∑ i ∈ Finset.range (m + N), if i % m = k then f.coeff i else 0) =
      (∑ i ∈ Finset.range (m + N), if i % m = k then (X ^ m * g).coeff i else 0) -
      (∑ i ∈ Finset.range (m + N), if i % m = k then g.coeff i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hsub]
  rw [hsplit]
  have hshift : (∑ i ∈ Finset.range (m + N), if i % m = k then (X ^ m * g).coeff i else 0) =
      ∑ j ∈ Finset.range N, if j % m = k then g.coeff j else 0 := by
    rw [Finset.sum_range_add]
    have hlow : (∑ i ∈ Finset.range m, if i % m = k then (X ^ m * g).coeff i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [Polynomial.coeff_X_pow_mul']
      have hnot : ¬ m ≤ i := by omega
      simp [hnot]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_mod_left, Polynomial.coeff_X_pow_mul']
    have hle : m ≤ m + j := by omega
    simp [hle]
  have htail : (∑ i ∈ Finset.range (m + N), if i % m = k then g.coeff i else 0) =
      ∑ j ∈ Finset.range N, if j % m = k then g.coeff j else 0 := by
    rw [← foldCoeff_eq_range m k (m + N) g (by omega), foldCoeff_eq_range m k N g hgN]
  rw [hshift, htail, sub_self]

private theorem coeff_X_sub_one_pow {R : Type*} [CommRing R] (n i : ℕ) :
    ((X - 1 : R[X]) ^ n).coeff i =
      if i ≤ n then (-1 : R) ^ (n - i) * (n.choose i : R) else 0 := by
  have hsub : (X - 1 : R[X]) = X + C (-1 : R) := by simp [sub_eq_add_neg]
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  by_cases hin : i ≤ n
  · simp only [hin, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i),
        Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j hj hji
      rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ j),
        Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
    · intro hi
      simp only [Finset.mem_range] at hi
      omega
  · simp only [hin, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ j),
      Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

private theorem coeff_X_add_one_pow {R : Type*} [CommRing R] (n i : ℕ) :
    ((X + 1 : R[X]) ^ n).coeff i = (n.choose i : R) := by
  have h1 : (X + 1 : R[X]) = X + C (1 : R) := by simp
  rw [h1, add_pow, Polynomial.finsetSum_coeff]
  by_cases hin : i ≤ n
  · rw [Finset.sum_eq_single i]
    · rw [C_1, one_pow, ← C_eq_natCast, mul_one, mul_comm (X ^ i),
        Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j hj hji
      rw [C_1, one_pow, ← C_eq_natCast, mul_one, mul_comm (X ^ j),
        Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
    · intro hi
      simp only [Finset.mem_range] at hi
      omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [C_1, one_pow, ← C_eq_natCast, mul_one, mul_comm (X ^ j),
      Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

private theorem coeff_X_pow_add_one_pow {R : Type*} [CommRing R] (q m a : ℕ) (hq : 0 < q) :
    (((X : R[X]) ^ q + 1) ^ m).coeff a =
      if a % q = 0 then (m.choose (a / q) : R) else 0 := by
  have h1 : ((X : R[X]) ^ q + 1) = X ^ q + C (1 : R) := by simp
  rw [h1, add_pow, Polynomial.finsetSum_coeff]
  by_cases hmod : a % q = 0
  · simp only [hmod, ↓reduceIte]
    by_cases hle : a / q ≤ m
    · rw [Finset.sum_eq_single (a / q)]
      · rw [C_1, one_pow, ← C_eq_natCast, mul_one, ← pow_mul, mul_comm (X ^ _),
          Polynomial.coeff_C_mul_X_pow]
        have hqmul : q * (a / q) = a := by
          have := Nat.div_add_mod a q
          omega
        rw [hqmul, if_pos rfl]
      · intro j hj hja
        rw [C_1, one_pow, ← C_eq_natCast, mul_one, ← pow_mul, mul_comm (X ^ _),
          Polynomial.coeff_C_mul_X_pow]
        have hne : q * j ≠ a := by
          intro heq
          apply hja
          have : q * j / q = a / q := congrArg (· / q) heq
          rw [Nat.mul_div_right j hq] at this
          exact this
        rw [if_neg (Ne.symm hne)]
      · intro ha
        simp only [Finset.mem_range] at ha
        omega
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [C_1, one_pow, ← C_eq_natCast, mul_one, ← pow_mul, mul_comm (X ^ _),
        Polynomial.coeff_C_mul_X_pow]
      have hne : q * j ≠ a := by
        intro heq
        have : q * j / q = a / q := congrArg (· / q) heq
        rw [Nat.mul_div_right j hq] at this
        omega
      rw [if_neg (Ne.symm hne)]
  · simp only [hmod, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    rw [C_1, one_pow, ← C_eq_natCast, mul_one, ← pow_mul, mul_comm (X ^ _),
      Polynomial.coeff_C_mul_X_pow]
    have hne : q * j ≠ a := by
      intro heq
      apply hmod
      rw [← heq, Nat.mul_mod_right]
    rw [if_neg (Ne.symm hne)]

private theorem lucas_step (q n i : ℕ) (hq : q.Prime) :
    (n.choose i : ZMod q) =
      ((n % q).choose (i % q) : ZMod q) * ((n / q).choose (i / q) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hpoly : (X + 1 : (ZMod q)[X]) ^ n =
      ((X : (ZMod q)[X]) ^ q + 1) ^ (n / q) * (X + 1) ^ (n % q) := by
    have hsplit : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul, add_pow_char, one_pow]
  have hcoeff := congrArg (fun f => f.coeff i) hpoly
  rw [coeff_X_add_one_pow, Polynomial.coeff_mul] at hcoeff
  rw [hcoeff]
  have hmem : (q * (i / q), i % q) ∈ Finset.HasAntidiagonal.antidiagonal i := by
    simp [Nat.div_add_mod i q]
  rw [Finset.sum_eq_single (q * (i / q), i % q)]
  · rw [coeff_X_pow_add_one_pow q (n / q) (q * (i / q)) hq.pos,
      Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right (i / q) hq.pos,
      coeff_X_add_one_pow, mul_comm]
  · intro x hx hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_pow_add_one_pow q (n / q) x.1 hq.pos, coeff_X_add_one_pow]
    by_cases hmod : x.1 % q = 0
    · by_cases hlt : x.2 < q
      · exfalso
        apply hne
        ext
        · have hx1 : x.1 = q * (x.1 / q) := by
            have := Nat.div_add_mod x.1 q
            omega
          have hi_div : i / q = x.1 / q := by
            conv_lhs => rw [← hx, hx1]
            rw [Nat.mul_add_div hq.pos, Nat.div_eq_of_lt hlt, add_zero]
          dsimp
          rw [hi_div]
          exact hx1
        · have hx1 : x.1 = q * (x.1 / q) := by
            have := Nat.div_add_mod x.1 q
            omega
          have hi_mod : i % q = x.2 := by
            rw [← hx, hx1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          dsimp
          exact hi_mod.symm
      · have hgt : n % q < x.2 := by
          have := Nat.mod_lt n hq.pos
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · simp [hmod]
  · intro hnot
    exact absurd hmem hnot

private def factMod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | a + 1 => ((a + 1) * factMod q a) % q

private theorem factMod_eq (q : ℕ) : ∀ a, factMod q a = a.factorial % q
  | 0 => by simp [factMod]
  | a + 1 => by
    rw [factMod, factMod_eq q a, Nat.factorial_succ, Nat.mul_mod_mod]

private def chooseModP (q ni ii : ℕ) : ℕ :=
  if ii > ni then 0
  else
    let den := (factMod q ii * factMod q (ni - ii)) % q
    (factMod q ni * powMod den (q - 2) q 6) % q

private theorem chooseModP_eq (q ni ii : ℕ) (hq : q.Prime) (hq64 : q < 64) (hni : ni < q) :
    (chooseModP q ni ii : ZMod q) = (ni.choose ii : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  unfold chooseModP
  by_cases hgt : ii > ni
  · simp only [hgt, ↓reduceIte, Nat.cast_zero]
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
  · simp only [hgt, ↓reduceIte]
    have hle : ii ≤ ni := by omega
    set den := (factMod q ii * factMod q (ni - ii)) % q
    have hden_cast : (den : ZMod q) = ((ii.factorial * (ni - ii).factorial : ℕ) : ZMod q) := by
      simp only [den, factMod_eq, ZMod.natCast_mod, Nat.cast_mul]
    have hden_ne : (den : ZMod q) ≠ 0 := by
      rw [hden_cast]
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      rcases hq.dvd_mul.mp h0 with hd1 | hd2
      · have := hq.dvd_factorial.mp hd1
        omega
      · have := hq.dvd_factorial.mp hd2
        omega
    have hinv : (den : ZMod q) * (powMod den (q - 2) q 6 : ZMod q) = 1 := by
      have hpow : (powMod den (q - 2) q 6 : ZMod q) = (den : ZMod q) ^ (q - 2) := by
        rw [powMod_eq den q 6 (q - 2) (by omega), ZMod.natCast_mod, Nat.cast_pow]
      rw [hpow, ← pow_succ']
      have hexp : q - 2 + 1 = q - 1 := by have := hq.two_le; omega
      rw [hexp]
      exact ZMod.pow_card_sub_one_eq_one hden_ne
    have hfac : (ni.choose ii : ZMod q) * (den : ZMod q) = (ni.factorial : ZMod q) := by
      rw [hden_cast, ← Nat.cast_mul, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hle]
    rw [ZMod.natCast_mod, Nat.cast_mul, factMod_eq, ZMod.natCast_mod, ← hfac, mul_assoc, hinv, mul_one]

private def lucasAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % q
  | fuel + 1, n, i =>
    if n == 0 && i == 0 then 1 % q
    else
      let ni := n % q
      let ii := i % q
      if ii > ni then 0
      else (chooseModP q ni ii * lucasAux q fuel (n / q) (i / q)) % q

private theorem lucasAux_eq (q : ℕ) (hq : q.Prime) (hq64 : q < 64) :
    ∀ fuel n i, n < q ^ fuel → i < q ^ fuel →
      (lucasAux q fuel n i : ZMod q) = (n.choose i : ZMod q)
  | 0, n, i, hn, hi => by
    have hn0 : n = 0 := by simp at hn; omega
    have hi0 : i = 0 := by simp at hi; omega
    subst hn0 hi0
    simp [lucasAux]
  | fuel + 1, n, i, hn, hi => by
    simp only [lucasAux]
    by_cases h0 : n = 0 ∧ i = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · have hb0 : (n == 0 && i == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        tauto
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hn_lt : n / q < q ^ fuel := by
        rw [pow_succ] at hn
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hi_lt : i / q < q ^ fuel := by
        rw [pow_succ] at hi
        exact Nat.div_lt_of_lt_mul (by linarith)
      by_cases hgt : i % q > n % q
      · simp only [hgt, ↓reduceIte, Nat.cast_zero]
        rw [lucas_step q n i hq, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      · simp only [hgt, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul,
          chooseModP_eq q (n % q) (i % q) hq hq64 (Nat.mod_lt n hq.pos),
          lucasAux_eq q hq hq64 fuel (n / q) (i / q) hn_lt hi_lt,
          ← lucas_step q n i hq]

private def signedTerm (n q i : ℕ) : ℕ :=
  let c := lucasAux q 11 n i
  if (n - i) % 2 == 1 then (q - c % q) % q else c % q

private theorem signedTerm_eq (n q i : ℕ) (hq : q.Prime) (hq64 : q < 64)
    (hn : n < 2048) (hin : i ≤ n) :
    (signedTerm n q i : ZMod q) = (-1 : ZMod q) ^ (n - i) * (n.choose i : ZMod q) := by
  have h2pow : 2048 ≤ q ^ 11 := by
    have h2 : 2 ≤ q := hq.two_le
    have := Nat.pow_le_pow_left h2 11
    norm_num at this
    exact this
  have hluc : (lucasAux q 11 n i : ZMod q) = (n.choose i : ZMod q) :=
    lucasAux_eq q hq hq64 11 n i (by omega) (by omega)
  unfold signedTerm
  by_cases hodd : (n - i) % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte]
    have hneg1 : (-1 : ZMod q) ^ (n - i) = -1 := (Nat.odd_iff.mpr hodd).neg_one_pow
    rw [hneg1, neg_one_mul, ← hluc]
    have hlt : lucasAux q 11 n i % q < q := Nat.mod_lt _ hq.pos
    have hadd : (q - lucasAux q 11 n i % q) + lucasAux q 11 n i % q = q := by omega
    have hz : (((q - lucasAux q 11 n i % q : ℕ) : ZMod q) +
        (lucasAux q 11 n i % q : ZMod q)) = 0 := by
      rw [← Nat.cast_add, hadd, ZMod.natCast_self]
    rw [ZMod.natCast_mod, eq_neg_of_add_eq_zero_left hz, ZMod.natCast_mod]
  · have hb : ((n - i) % 2 == 1) = false := beq_false_of_ne hodd
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have heven : Even (n - i) := Nat.even_iff.mpr (by omega)
    rw [heven.neg_one_pow, one_mul, ZMod.natCast_mod, hluc]

private def foldSumTree (n p q k tlo : ℕ) : ℕ → ℕ
  | 0 =>
    let i := k + tlo * p
    if i ≤ n then signedTerm n q i else 0
  | d + 1 =>
    if k + tlo * p > n then 0
    else (foldSumTree n p q k tlo d + foldSumTree n p q k (tlo + 2 ^ d) d) % q

private theorem foldSumTree_eq (n p q k : ℕ) : ∀ d tlo,
    (foldSumTree n p q k tlo d : ZMod q) =
      ∑ t ∈ Finset.Ico tlo (tlo + 2 ^ d),
        if k + t * p ≤ n then (signedTerm n q (k + t * p) : ZMod q) else 0
  | 0, tlo => by
    simp only [foldSumTree, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
    split_ifs <;> simp
  | d + 1, tlo => by
    simp only [foldSumTree]
    by_cases hgt : k + tlo * p > n
    · simp only [hgt, ↓reduceIte, Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_Ico] at ht
      have hnot : ¬ k + t * p ≤ n := by
        have := Nat.mul_le_mul_right p ht.1
        omega
      simp [hnot]
    · simp only [hgt, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add]
      rw [foldSumTree_eq n p q k d tlo, foldSumTree_eq n p q k d (tlo + 2 ^ d)]
      have hsplit : tlo + 2 ^ (d + 1) = tlo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hconsec := Finset.sum_Ico_consecutive
        (f := fun t => if k + t * p ≤ n then (signedTerm n q (k + t * p) : ZMod q) else 0)
        (Nat.le_add_right tlo (2 ^ d)) (Nat.le_add_right (tlo + 2 ^ d) (2 ^ d))
      rw [hsplit, ← hconsec]

private def foldDiff (n p q k : ℕ) : ℕ :=
  let s := foldSumTree n p q k 0 8
  let s1 := if k == n % p then (s + q - 1) % q else s % q
  if k == 0 then (s1 + 1) % q else s1

private theorem foldDiff_eq (n p q k : ℕ) (hq : q.Prime) (hq64 : q < 64)
    (hp5 : 5 ≤ p) (hn : n ≤ 1200) (hk : k < p) :
    (foldDiff n p q k : ZMod q) =
      foldCoeff p k (((X - 1 : (ZMod q)[X]) ^ n) - (X ^ n - 1)) := by
  set f : (ZMod q)[X] := (X - 1) ^ n - (X ^ n - 1)
  have hf_deg : f.natDegree < n + 1 := by
    have hXsub : (X - 1 : (ZMod q)[X]).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_X_sub_C_le (1 : ZMod q)
    have h1 : ((X - 1 : (ZMod q)[X]) ^ n).natDegree ≤ n := by
      calc ((X - 1 : (ZMod q)[X]) ^ n).natDegree
          ≤ n * (X - 1 : (ZMod q)[X]).natDegree := Polynomial.natDegree_pow_le
        _ ≤ n * 1 := Nat.mul_le_mul_left n hXsub
        _ = n := mul_one n
    have h2 : ((X : (ZMod q)[X]) ^ n - 1).natDegree ≤ n := by
      calc ((X : (ZMod q)[X]) ^ n - 1).natDegree
          ≤ max ((X : (ZMod q)[X]) ^ n).natDegree (1 : (ZMod q)[X]).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ max n 0 := max_le_max (Polynomial.natDegree_X_pow_le n) (by simp)
        _ = n := max_eq_left (Nat.zero_le n)
    have h3 : f.natDegree ≤ n := le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
    omega
  rw [foldCoeff_eq_range p k (n + 1) f hf_deg]
  have hsub : (∑ i ∈ Finset.range (n + 1), if i % p = k then f.coeff i else 0) =
      (∑ i ∈ Finset.range (n + 1), if i % p = k then ((X - 1 : (ZMod q)[X]) ^ n).coeff i else 0) -
      (∑ i ∈ Finset.range (n + 1), if i % p = k then ((X : (ZMod q)[X]) ^ n).coeff i else 0) +
      (∑ i ∈ Finset.range (n + 1), if i % p = k then (1 : (ZMod q)[X]).coeff i else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i % p = k
    · simp only [h, ↓reduceIte, f, Polynomial.coeff_sub]
      ring
    · simp [h]
  rw [hsub]
  have hXn : (∑ i ∈ Finset.range (n + 1), if i % p = k then ((X : (ZMod q)[X]) ^ n).coeff i else 0) =
      if k = n % p then 1 else 0 := by
    rw [Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_X_pow, ↓reduceIte]
      by_cases h : k = n % p
      · simp [h]
      · have h' : n % p ≠ k := Ne.symm h
        simp [h, h']
    · intro i _ hin
      simp [Polynomial.coeff_X_pow, hin]
    · intro hn'
      simp at hn'
  have h1 : (∑ i ∈ Finset.range (n + 1), if i % p = k then (1 : (ZMod q)[X]).coeff i else 0) =
      if k = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp only [Polynomial.coeff_one, ↓reduceIte, Nat.zero_mod]
      by_cases h : k = 0
      · simp [h]
      · have h' : 0 ≠ k := Ne.symm h
        simp [h, h']
    · intro i _ hi0
      simp [Polynomial.coeff_one, hi0]
    · intro h0'
      simp at h0'
  have hmain : (foldSumTree n p q k 0 8 : ZMod q) =
      ∑ i ∈ Finset.range (n + 1), if i % p = k then ((X - 1 : (ZMod q)[X]) ^ n).coeff i else 0 := by
    rw [foldSumTree_eq, zero_add, Nat.Ico_zero_eq_range]
    symm
    have hfilt : (∑ i ∈ Finset.range (n + 1),
        if i % p = k then ((X - 1 : (ZMod q)[X]) ^ n).coeff i else 0) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i % p = k),
          ((X - 1 : (ZMod q)[X]) ^ n).coeff i := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hfilt2 : (∑ t ∈ Finset.range (2 ^ 8),
        if k + t * p ≤ n then (signedTerm n q (k + t * p) : ZMod q) else 0) =
        ∑ t ∈ (Finset.range (2 ^ 8)).filter (fun t => k + t * p ≤ n),
          (signedTerm n q (k + t * p) : ZMod q) := by
      rw [Finset.sum_filter]
    rw [hfilt2]
    refine Finset.sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      constructor
      · exact Nat.div_lt_of_lt_mul (by nlinarith)
      · have hdiv : i = i % p + (i / p) * p := by
          have := Nat.div_add_mod i p
          linarith
        omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have h1 : i₁ = p * (i₁ / p) + i₁ % p := (Nat.div_add_mod i₁ p).symm
      have h2 : i₂ = p * (i₂ / p) + i₂ % p := (Nat.div_add_mod i₂ p).symm
      rw [heq] at h1
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨k + t * p, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      · rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hi_eq : k + (i / p) * p = i := by
        have := Nat.div_add_mod i p
        linarith
      rw [hi_eq, coeff_X_sub_one_pow, if_pos (by omega),
        signedTerm_eq n q i hq hq64 (by omega) (by omega)]
  rw [hXn, h1, ← hmain]
  unfold foldDiff
  have hq1 : 1 ≤ q := hq.pos
  set s := foldSumTree n p q k 0 8
  have hs1 : (((if k == n % p then (s + q - 1) % q else s % q) : ℕ) : ZMod q) =
      (s : ZMod q) - (if k = n % p then 1 else 0) := by
    by_cases h : k = n % p
    · simp only [h, beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod]
      have hadd : (s + q - 1) + 1 = s + q := by omega
      have heq : (((s + q - 1 : ℕ) : ZMod q) + 1) = (s : ZMod q) := by
        have hcast : (((s + q - 1) + 1 : ℕ) : ZMod q) = ((s + q : ℕ) : ZMod q) :=
          congrArg Nat.cast hadd
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, ZMod.natCast_self, add_zero] at hcast
        exact hcast
      exact eq_sub_of_add_eq heq
    · have hb : (k == n % p) = false := beq_false_of_ne h
      simp [hb, h, ZMod.natCast_mod]
  by_cases hk0 : k = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    simpa [hk0] using congrArg (· + (1 : ZMod q)) hs1
  · have hb0 : (k == 0) = false := beq_false_of_ne hk0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, hk0, add_zero]
    exact hs1

private def witnessKs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 77]

private def hasBadK (n p q : ℕ) : Bool :=
  witnessKs.any fun k => decide (k < p) && foldDiff n p q k != 0

private def checkPair (n q p : ℕ) : Bool :=
  if p % 4 == 3 && decide (5 ≤ p) && decide ((p + 2) * q ≤ n) &&
      (n * n - 1) % p != 0 && isPrimeB p then
    let r := powMod (n - p) ((n - 1) / 2) n 10
    if r == 1 || r == n - 1 then hasBadK n p q else true
  else true

private def checkPTree (n q hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else checkPair n q lo
  | d + 1 =>
    if lo > hi then true
    else checkPTree n q hi lo d && checkPTree n q hi (lo + 2 ^ d) d

private theorem checkPTree_sound (n q hi : ℕ) : ∀ d lo, checkPTree n q hi lo d = true →
    ∀ p, lo ≤ p → p < lo + 2 ^ d → p ≤ hi → checkPair n q p = true
  | 0, lo, h, p, hlo, hhi, hphi => by
    have : p = lo := by omega
    subst this
    have hnotgt : ¬ p > hi := by omega
    simpa [checkPTree, hnotgt] using h
  | d + 1, lo, h, p, hlo, hhi, hphi => by
    simp only [checkPTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact checkPTree_sound n q hi d lo h.1 p hlo hlt hphi
    · exact checkPTree_sound n q hi d (lo + 2 ^ d) h.2 p (by omega)
        (by rw [pow_succ] at hhi; omega) hphi

private def checkN (n : ℕ) : Bool :=
  if n % 2 == 1 && !isPrimeB n then
    let q := minFacB n
    checkPTree n q (n / q) 5 9
  else true

private def checkNTree (hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else checkN lo
  | d + 1 =>
    if lo > hi then true
    else checkNTree hi lo d && checkNTree hi (lo + 2 ^ d) d

private theorem checkNTree_sound (hi : ℕ) : ∀ d lo, checkNTree hi lo d = true →
    ∀ n, lo ≤ n → n < lo + 2 ^ d → n ≤ hi → checkN n = true
  | 0, lo, h, n, hlo, hhi, hnhi => by
    have : n = lo := by omega
    subst this
    have hnotgt : ¬ n > hi := by omega
    simpa [checkNTree, hnotgt] using h
  | d + 1, lo, h, n, hlo, hhi, hnhi => by
    simp only [checkNTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ d
    · exact checkNTree_sound hi d lo h.1 n hlo hlt hnhi
    · exact checkNTree_sound hi d (lo + 2 ^ d) h.2 n (by omega)
        (by rw [pow_succ] at hhi; omega) hnhi

private theorem h_chk1 : checkNTree 1200 601 7 = true := by decide
private theorem h_chk2 : checkNTree 1200 729 7 = true := by decide
private theorem h_chk3 : checkNTree 1200 857 7 = true := by decide
private theorem h_chk4 : checkNTree 1200 985 7 = true := by decide
private theorem h_chk5 : checkNTree 1200 1113 7 = true := by decide

theorem solve : OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hnlo hnhi hn1 hnnp hnodd hp hp5 hcop hmul1 hmul2 _ _ _ hpoly hp4 hsq1 hsq2
  by_contra hndvd
  have hcn : checkN n = true := by
    by_cases h1 : n < 729
    · exact checkNTree_sound 1200 7 601 h_chk1 n (by omega) h1 hnhi
    · by_cases h2 : n < 857
      · exact checkNTree_sound 1200 7 729 h_chk2 n (by omega) h2 hnhi
      · by_cases h3 : n < 985
        · exact checkNTree_sound 1200 7 857 h_chk3 n (by omega) h3 hnhi
        · by_cases h4 : n < 1113
          · exact checkNTree_sound 1200 7 985 h_chk4 n (by omega) h4 hnhi
          · exact checkNTree_sound 1200 7 1113 h_chk5 n (by omega) (by omega) hnhi
  set q := n.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hq_sq : q * q ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnnp
    simpa [sq] using this
  have hq64 : q < 64 := by nlinarith
  have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hn_npb : isPrimeB n = false := by
    cases h : isPrimeB n with
    | false => rfl
    | true => exact absurd ((isPrimeB_iff n).mp h) hnnp
  unfold checkN at hcn
  rw [minFacB_eq n hn1] at hcn
  simp only [hodd_mod, beq_self_eq_true, hn_npb, Bool.not_false, Bool.and_self, ↓reduceIte] at hcn
  have hmul : (p + 2) * q ≤ n := hmul2 hnodd
  have hp_le_div : p ≤ n / q := by
    have : p * q ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le hq_prime.pos).mpr this
  have hq3 : 3 ≤ q := by
    rcases hq_prime.eq_two_or_odd with h2 | hqodd
    · have : 2 ∣ n := h2 ▸ hq_dvd
      omega
    · have := hq_prime.two_le
      omega
  have hp_lt_517 : p < 5 + 2 ^ 9 := by nlinarith
  have hp_lt_n : p < n := by nlinarith
  have hcp : checkPair n q p = true :=
    checkPTree_sound n q (n / q) 9 5 hcn p hp5 hp_lt_517 hp_le_div
  unfold checkPair at hcp
  have hpb : isPrimeB p = true := (isPrimeB_iff p).mpr hp
  have hndvd_mod : (n * n - 1) % p ≠ 0 := by
    intro h0
    apply hndvd
    have hsq : n ^ 2 - 1 = n * n - 1 := by ring_nf
    rw [hsq]
    exact Nat.dvd_of_mod_eq_zero h0
  have hndvd_b : ((n * n - 1) % p != 0) = true := bne_iff_ne.mpr hndvd_mod
  simp only [hp4, beq_self_eq_true, hp5, decide_true, hmul, hndvd_b, hpb,
    Bool.and_self, ↓reduceIte] at hcp
  have hnegp : -(p : ZMod n) = ((n - p : ℕ) : ZMod n) := by
    have hadd : (n - p) + p = n := by omega
    have hz : (((n - p : ℕ) : ZMod n) + (p : ZMod n)) = 0 := by
      rw [← Nat.cast_add, hadd, ZMod.natCast_self]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  have hpow_or : powMod (n - p) ((n - 1) / 2) n 10 = 1 ∨
      powMod (n - p) ((n - 1) / 2) n 10 = n - 1 := by
    rw [powMod_eq (n - p) n 10 ((n - 1) / 2) (by omega)]
    by_cases hsq : IsSquare (n : ZMod p)
    · left
      have h1 := hsq1 hsq
      rw [hnegp] at h1
      have hcast : (((n - p) ^ ((n - 1) / 2) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        simpa [Nat.cast_pow] using h1
      rw [ZMod.natCast_eq_natCast_iff'] at hcast
      rw [hcast, Nat.mod_eq_of_lt (by omega)]
    · right
      have h2 := hsq2 hsq
      rw [hnegp] at h2
      have hneg1 : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        have hadd : (n - 1) + 1 = n := by omega
        have hz : (((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n)) = 0 := by
          rw [← Nat.cast_add, hadd, ZMod.natCast_self]
        rw [Nat.cast_one] at hz
        exact (eq_neg_of_add_eq_zero_left hz).symm
      have hcast : (((n - p) ^ ((n - 1) / 2) : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_pow, h2, hneg1]
      rw [ZMod.natCast_eq_natCast_iff'] at hcast
      rw [hcast, Nat.mod_eq_of_lt (by omega)]
  have hpm_b : (powMod (n - p) ((n - 1) / 2) n 10 == 1 ||
      powMod (n - p) ((n - 1) / 2) n 10 == n - 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact hpow_or
  simp only [hpm_b, ↓reduceIte] at hcp
  unfold hasBadK at hcp
  rw [List.any_eq_true] at hcp
  rcases hcp with ⟨k, _, hkcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hkcond
  rcases hkcond with ⟨hkp, hne0⟩
  have hdiv1 : ((X : (ZMod n)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) :=
    dvd_trans (dvd_pow_self _ hq_prime.ne_zero) hpoly
  have hdivq : ((X : (ZMod q)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    rcases hdiv1 with ⟨g, hg⟩
    refine ⟨Polynomial.map (ZMod.castHom hq_dvd (ZMod q)) g, ?_⟩
    have hmap := congrArg (Polynomial.map (ZMod.castHom hq_dvd (ZMod q))) hg
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_one, Polynomial.map_X] using hmap
  rcases hdivq with ⟨g, hg⟩
  have hfold0 : foldCoeff p k (((X - 1 : (ZMod q)[X]) ^ n) - (X ^ n - 1)) = 0 := by
    rw [hg]
    exact foldCoeff_X_pow_sub_one_mul p k (by omega) g
  rw [← foldDiff_eq n p q k hq_prime hq64 hp5 hnhi hkp] at hfold0
  rw [ZMod.natCast_eq_zero_iff] at hfold0
  have hlt_q : foldDiff n p q k < q := by
    unfold foldDiff
    split_ifs <;> exact Nat.mod_lt _ hq_prime.pos
  have hfd0 : foldDiff n p q k = 0 := by
    rcases hfold0 with ⟨t, ht⟩
    cases t with
    | zero => omega
    | succ t' =>
      have : q ≤ foldDiff n p q k := by nlinarith
      omega
  exact hne0 hfd0

end OMA.P_agrawal_H3_mod3_1200

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_agrawal_H3_mod3_1200.solve
