import OMAReductions.R_OeisA1157_conjecture_R2_H2_R2_H2_R1_H2_R1

-- Step OeisA1157.conjecture.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA1157.conjecture.R2.H2.R2.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/proofs/OeisA1157.conjecture.R2.H2.R2.H2.R1.H1.lean (originally commit 7deade8867d17c34d17777d896a436170518189e, receipt 161727)
-- Credit: @benfavre (general sigma_r / I_r bounds, cSigma, cVp, rational arithmetic, checkDFS, and elim_triple adapted from OeisA1157.conjecture.R2.H2.R2.H2.R1.H1)

/-
Proof of OeisA1157.conjecture.R2.H2.R2.H2.R1.H2.R1.H1:
For 300 < n <= 600, 0 < n, 0 < m, n.primeFactors != m.primeFactors, sigma 1 n * m = sigma 1 m * n,
and any prime r dividing gcd_{p : v_p(n) != v_p(m)} (p * (p - 1)), we have
sigma r n * m ^ r != sigma r m * n ^ r.

Method:
1. If n | m, then sigma 1 n * m = sigma 1 m * n forces m = n, contradicting n.primeFactors != m.primeFactors.
2. Hence some prime p | n satisfies v_p(m) < v_p(n), which forces r | p * (p - 1),
   p | sigma 1 n, and p ^ r | sigma r n.
3. For all 300 < n <= 600, only 99 triples (n, p, r) satisfy those divisibility conditions.
4. For each of the 99 triples, peeling off primes < Q and applying the elementary linear bound
   I_r(k) - 1 <= (I_1(k) - 1) / Q ^ (r - 1) on the Q-rough part k yields a strict inequality
   contradicting I_1(m) = I_1(n) and I_r(m) = I_r(n).
-/

namespace OMA.P_OeisA1157_R2_H2_R2_H2_R1_H2_R1_H1

open ArithmeticFunction Finset

/- ### Part 1: Elementary properties of sigma_r and I_r(m) = sigma_r(m) / m^r -/

lemma sigma_pos {r m : ℕ} (hm : 0 < m) : 0 < sigma r m := by
  rw [sigma_apply]
  exact Finset.sum_pos (fun d hd => pow_pos (Nat.pos_of_mem_divisors hd) r)
    (Nat.nonempty_divisors.mpr (by omega))

lemma eq_of_dvd_of_sigma_one_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdvd : n ∣ m) (hsig : sigma 1 n * m = sigma 1 m * n) : m = n := by
  rcases hdvd with ⟨t, rfl⟩
  have ht_pos : 0 < t := Nat.pos_of_mul_pos_left hm
  by_contra hne
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    subst ht1
    exact hne (mul_one n)
  have hsub : (n.divisors.image (fun d => d * t)) ⊆ (n * t).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨mul_dvd_mul_right hd.1 t, by positivity⟩
  have h1_mem : 1 ∈ (n * t).divisors := Nat.one_mem_divisors.mpr (by positivity)
  have h1_not : 1 ∉ n.divisors.image (fun d => d * t) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨d, hd, hdt⟩
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    nlinarith
  have hsum_img : ∑ x ∈ n.divisors.image (fun d => d * t), x = sigma 1 n * t := by
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right ht_pos hab)]
    rw [sigma_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by simp
  have hlt_sig : sigma 1 n * t < sigma 1 (n * t) := by
    have hsplit := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x)
      (Finset.insert_subset_iff.mpr ⟨h1_mem, hsub⟩) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert h1_not, hsum_img] at hsplit
    have hsig_nt : sigma 1 (n * t) = ∑ x ∈ (n * t).divisors, x := by
      rw [sigma_apply]
      exact Finset.sum_congr rfl fun x _ => pow_one x
    omega
  have hlt_mul : sigma 1 n * (n * t) < sigma 1 (n * t) * n := by
    calc
      sigma 1 n * (n * t) = (sigma 1 n * t) * n := by ring
      _ < sigma 1 (n * t) * n := Nat.mul_lt_mul_of_pos_right hlt_sig hn
  omega

lemma factorization_bound_of_sigma_eq {n m r p : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hsig : sigma r n * m ^ r = sigma r m * n ^ r) :
    n.factorization p ≤ m.factorization p + (sigma r n).factorization p / r := by
  have hsn : sigma r n ≠ 0 := (sigma_pos hn).ne'
  have hsm : sigma r m ≠ 0 := (sigma_pos hm).ne'
  have hmr : m ^ r ≠ 0 := pow_ne_zero r hm.ne'
  have hnr : n ^ r ≠ 0 := pow_ne_zero r hn.ne'
  have hfac := congrArg (fun x => x.factorization p) hsig
  rw [Nat.factorization_mul hsn hmr, Nat.factorization_mul hsm hnr,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
  have hle : r * n.factorization p ≤ (sigma r n).factorization p + r * m.factorization p := by
    omega
  have hdiv : n.factorization p ≤ ((sigma r n).factorization p + r * m.factorization p) / r := by
    rw [Nat.le_div_iff_mul_le hr]
    linarith
  rw [Nat.add_mul_div_left _ _ hr] at hdiv
  omega

noncomputable def I (r k : ℕ) : ℚ := (sigma r k : ℚ) / ((k : ℚ) ^ r)

lemma I_pos {r k : ℕ} (hk : 0 < k) : 0 < I r k := by
  unfold I
  have hs : (0 : ℚ) < (sigma r k : ℚ) := Nat.cast_pos.mpr (sigma_pos hk)
  have hk' : (0 : ℚ) < (k : ℚ) ^ r := pow_pos (Nat.cast_pos.mpr hk) r
  exact div_pos hs hk'

lemma I_mul_of_coprime {r a b : ℕ} (hcop : Nat.Coprime a b) :
    I r (a * b) = I r a * I r b := by
  unfold I
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

lemma I_eq_sum_divisors {r k : ℕ} (hk : 0 < k) :
    I r k = ∑ d ∈ k.divisors, (1 : ℚ) / (d : ℚ) ^ r := by
  unfold I
  rw [sigma_apply, Nat.cast_sum, Finset.sum_div]
  have hdiv_mem : ∀ d ∈ k.divisors, k / d ∈ k.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk.ne'⟩
  have hbij : ∑ d ∈ k.divisors, ((d ^ r : ℕ) : ℚ) / (k : ℚ) ^ r =
      ∑ d ∈ k.divisors, (((k / d : ℕ) : ℚ) ^ r) / (k : ℚ) ^ r := by
    refine Finset.sum_bij (fun d _ => k / d) ?_ ?_ ?_ ?_
    · intro d hd; exact hdiv_mem d hd
    · intro d1 hd1 d2 hd2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
      have hd1_pos : 0 < k / d1 := Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd1)) (Nat.pos_of_mem_divisors hd1)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (heq ▸ hd1_pos) (h1.trans h2.symm)
    · intro d hd
      exact ⟨k / d, hdiv_mem d hd, Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk.ne'⟩
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk.ne']
      push_cast; rfl
  rw [hbij]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hk_eq : (k : ℚ) = (d : ℚ) * ((k / d : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
  rw [hk_eq, mul_pow]
  have hq_ne : ((k / d : ℕ) : ℚ) ^ r ≠ 0 := by
    have hpos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) (Nat.pos_of_mem_divisors hd)
    exact pow_ne_zero r (Nat.cast_ne_zero.mpr hpos.ne')
  field_simp [hd_pos.ne', hq_ne]

lemma I_ge_one {r k : ℕ} (hk : 0 < k) : 1 ≤ I r k := by
  rw [I_eq_sum_divisors hk]
  have h1 : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  have hle := Finset.single_le_sum (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ r)
    (fun d _ => by positivity) h1
  simpa using hle

lemma I_linear_tail_bound {r k Q : ℕ} (hk : 0 < k) (hr : 1 ≤ r) (hQ : 0 < Q)
    (hrough : ∀ q ∈ k.primeFactors, Q ≤ q) :
    I r k - 1 ≤ (I 1 k - 1) / (Q : ℚ) ^ (r - 1) := by
  rw [I_eq_sum_divisors hk, I_eq_sum_divisors hk]
  have h1 : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  have hsub_r : ∑ d ∈ k.divisors, (1 : ℚ) / (d : ℚ) ^ r - 1 =
      ∑ d ∈ k.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ r := by
    rw [← Finset.add_sum_erase _ _ h1]
    simp
  have hsub_1 : ∑ d ∈ k.divisors, (1 : ℚ) / (d : ℚ) ^ 1 - 1 =
      ∑ d ∈ k.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 1 := by
    rw [← Finset.add_sum_erase _ _ h1]
    simp
  rw [hsub_r, hsub_1, Finset.sum_div]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hd_mem : d ∈ k.divisors := (Finset.mem_erase.mp hd).2
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd_mem
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
  obtain ⟨q, hq_prime, hq_dvd_d⟩ := Nat.exists_prime_and_dvd hd_ne1
  have hq_mem : q ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_d hd_dvd, hk.ne'⟩
  have hQd : Q ≤ d := le_trans (hrough q hq_mem) (Nat.le_of_dvd hd_pos hq_dvd_d)
  have hQd_q : (Q : ℚ) ^ (r - 1) ≤ (d : ℚ) ^ (r - 1) := by
    exact_mod_cast Nat.pow_le_pow_left hQd (r - 1)
  have hQ_pos : (0 : ℚ) < (Q : ℚ) ^ (r - 1) := pow_pos (Nat.cast_pos.mpr hQ) _
  have hd_qpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hr_eq : (d : ℚ) ^ r = (d : ℚ) ^ 1 * (d : ℚ) ^ (r - 1) := by
    rw [← pow_add, show 1 + (r - 1) = r by omega]
  rw [hr_eq, div_div, one_div_le_one_div (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left hQd_q (by positivity)

lemma I_prime_pow_mono {r q a b : ℕ} (hq : q.Prime) (hab : a ≤ b) :
    I r (q ^ a) ≤ I r (q ^ b) := by
  have hqa : 0 < q ^ a := pow_pos hq.pos a
  have hqb : 0 < q ^ b := pow_pos hq.pos b
  rw [I_eq_sum_divisors hqa, I_eq_sum_divisors hqb]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨dvd_trans hd.1 (Nat.pow_dvd_pow q hab), hqb.ne'⟩

lemma I_prime_pow_le_inf {r q a : ℕ} (hq : q.Prime) (hr : 1 ≤ r) :
    I r (q ^ a) ≤ ((q : ℚ) ^ r) / ((q : ℚ) ^ r - 1) := by
  unfold I
  have hqr_gt1 : 1 < q ^ r := one_lt_pow₀ hq.one_lt (by omega)
  have hqr_sub_pos : (0 : ℚ) < (q : ℚ) ^ r - 1 := by
    have : (1 : ℚ) < (q : ℚ) ^ r := by exact_mod_cast hqr_gt1
    linarith
  have hqa_pos : (0 : ℚ) < ((q ^ a : ℕ) : ℚ) ^ r :=
    pow_pos (Nat.cast_pos.mpr (pow_pos hq.pos a)) r
  rw [div_le_div_iff₀ hqa_pos hqr_sub_pos]
  rw [sigma_apply_prime_pow hq]
  have hcast : ((∑ j ∈ Finset.range (a + 1), q ^ (j * r) : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (a + 1), ((q : ℚ) ^ r) ^ j := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hcast, geom_sum_mul]
  have hpow : ((q : ℚ) ^ r) ^ (a + 1) = (q : ℚ) ^ r * ((q ^ a : ℕ) : ℚ) ^ r := by
    push_cast
    rw [pow_succ', ← pow_mul, ← pow_mul, mul_comm r a]
  linarith

/- ### Part 2: Computable rational arithmetic and branch verifier -/

def cSigma (r n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)).foldl (fun acc d => acc + d ^ r) 0

lemma cSigma_eq_sigma (r n : ℕ) (hn : 0 < n) : cSigma r n = sigma r n := by
  unfold cSigma
  rw [sigma_apply]
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a d => a + d ^ r) acc = acc + (l.map (fun d => d ^ r)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hfold, zero_add]
  have hnodup : ((List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)).Nodup :=
    (List.nodup_range).filter _
  have htoFinset : ((List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)).toFinset = n.divisors := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdpos, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, hn.ne'⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd), Nat.pos_of_dvd_of_pos hdvd hn,
        Nat.mod_eq_zero_of_dvd hdvd⟩
  rw [← htoFinset, List.sum_toFinset _ hnodup]

def cVpAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, p, n =>
    if p ≤ 1 || n == 0 || n % p != 0 then 0
    else 1 + cVpAux k p (n / p)

def cVp (p n : ℕ) : ℕ := cVpAux 60 p n

lemma cVpAux_le_factorization {p : ℕ} (hp : p.Prime) :
    ∀ k n : ℕ, 0 < n → cVpAux k p n ≤ n.factorization p
  | 0, _, _ => Nat.zero_le _
  | k + 1, n, hn => by
      unfold cVpAux
      split_ifs with h
      · exact Nat.zero_le _
      · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, not_or, not_le,
          not_ne_iff] at h
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h.2
        have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        have ih := cVpAux_le_factorization hp k (n / p) hdiv_pos
        have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
        conv_rhs => rw [hmul]
        rw [Nat.factorization_mul hp.ne_zero hdiv_pos.ne', Finsupp.add_apply,
            hp.factorization_self]
        omega

lemma cVpAux_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ k n : ℕ, 0 < n → n.factorization p ≤ k → cVpAux k p n = n.factorization p
  | 0, n, _, hle => by
      have : n.factorization p = 0 := by omega
      simp [cVpAux, this]
  | k + 1, n, hn, hle => by
      unfold cVpAux
      split_ifs with h
      · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
        rcases h with (hp1 | hn0) | hmod
        · exact absurd hp.two_le (by omega)
        · omega
        · have hndvd : ¬ p ∣ n := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
          symm
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
      · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, not_or, not_le,
          not_ne_iff] at h
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h.2
        have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
        have hfac : n.factorization p = 1 + (n / p).factorization p := by
          conv_lhs => rw [hmul]
          rw [Nat.factorization_mul hp.ne_zero hdiv_pos.ne', Finsupp.add_apply,
              hp.factorization_self]
        rw [hfac, cVpAux_eq_factorization hp k (n / p) hdiv_pos (by omega)]

lemma cVp_eq_factorization {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hsmall : n < 2 ^ 60) :
    cVp p n = n.factorization p := by
  apply cVpAux_eq_factorization hp 60 n hn
  have h1 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
  have h2 : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  by_contra hgt
  push Not at hgt
  have h3 : 2 ^ 60 ≤ 2 ^ n.factorization p := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def qMul (a b : ℕ × ℕ) : ℕ × ℕ :=
  let num := a.1 * b.1
  let den := a.2 * b.2
  let g := Nat.gcd num den
  (num / g, den / g)

lemma qMul_val (a b : ℕ × ℕ) (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (qMul a b).2 ∧
    ((qMul a b).1 : ℚ) / ((qMul a b).2 : ℚ) = ((a.1 : ℚ) / (a.2 : ℚ)) * ((b.1 : ℚ) / (b.2 : ℚ)) := by
  unfold qMul
  dsimp only
  set num := a.1 * b.1
  set den := a.2 * b.2
  set g := Nat.gcd num den
  have hden : 0 < den := Nat.mul_pos ha hb
  have hg : 0 < g := Nat.gcd_pos_of_pos_right num hden
  have hgd_den : g ∣ den := Nat.gcd_dvd_right num den
  have hgd_num : g ∣ num := Nat.gcd_dvd_left num den
  have hden_div : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hden hgd_den) hg
  refine ⟨hden_div, ?_⟩
  have h1 : (num : ℚ) = (g : ℚ) * ((num / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgd_num).symm
  have h2 : (den : ℚ) = (g : ℚ) * ((den / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgd_den).symm
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  rw [← mul_div_mul_comm]
  have hnum_q : (a.1 : ℚ) * (b.1 : ℚ) = (num : ℚ) := by dsimp only [num]; push_cast; rfl
  have hden_q : (a.2 : ℚ) * (b.2 : ℚ) = (den : ℚ) := by dsimp only [den]; push_cast; rfl
  rw [hnum_q, hden_q, h1, h2]
  field_simp [hg_ne]

def qIExact (r q a : ℕ) : ℕ × ℕ :=
  let s := (List.range (a + 1)).foldl (fun acc i => acc + q ^ (r * i)) 0
  let d := q ^ (r * a)
  let g := Nat.gcd s d
  (s / g, d / g)

lemma qIExact_val {r q a : ℕ} (hq : q.Prime) :
    0 < (qIExact r q a).2 ∧
    ((qIExact r q a).1 : ℚ) / ((qIExact r q a).2 : ℚ) = I r (q ^ a) := by
  unfold qIExact
  dsimp only
  set s := (List.range (a + 1)).foldl (fun acc i => acc + q ^ (r * i)) 0
  set d := q ^ (r * a)
  set g := Nat.gcd s d
  have hd_pos : 0 < d := pow_pos hq.pos _
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s hd_pos
  have hgd_s : g ∣ s := Nat.gcd_dvd_left s d
  have hgd_d : g ∣ d := Nat.gcd_dvd_right s d
  have hd_div : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hgd_d) hg_pos
  refine ⟨hd_div, ?_⟩
  have hs_eq : s = sigma r (q ^ a) := by
    rw [sigma_apply_prime_pow hq]
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun acc i => acc + q ^ (r * i)) acc = acc + (l.map (fun i => q ^ (r * i))).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp [ih]; omega
    dsimp only [s]
    rw [hfold, zero_add]
    have htoF : (List.range (a + 1)).toFinset = Finset.range (a + 1) := by
      ext x; simp
    rw [← htoF, List.sum_toFinset _ List.nodup_range]
    congr 1; exact List.map_congr_left fun i _ => by rw [mul_comm]
  have hd_eq : d = (q ^ a) ^ r := by rw [← pow_mul, mul_comm]
  unfold I
  rw [← hs_eq]
  have h1 : (s : ℚ) = (g : ℚ) * ((s / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgd_s).symm
  have h2 : (d : ℚ) = (g : ℚ) * ((d / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgd_d).symm
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hd_q : ((q ^ a : ℕ) : ℚ) ^ r = (d : ℚ) := by rw [hd_eq]; push_cast; rfl
  rw [hd_q, h1, h2]
  field_simp [hg_ne]

def qIInf (r q : ℕ) : ℕ × ℕ := (q ^ r, q ^ r - 1)

lemma qIInf_val {r q : ℕ} (hq : q.Prime) (hr : 1 ≤ r) :
    0 < (qIInf r q).2 ∧
    ((qIInf r q).1 : ℚ) / ((qIInf r q).2 : ℚ) = ((q : ℚ) ^ r) / ((q : ℚ) ^ r - 1) := by
  unfold qIInf
  have hgt : 1 < q ^ r := one_lt_pow₀ hq.one_lt (by omega)
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub (le_of_lt hgt)]
  push_cast
  rfl

def checkLeaf (I1_n Ir_n : ℕ × ℕ) (Qr : ℕ) (I1_lo Ir_lo Ir_hi : ℕ × ℕ) : Bool :=
  if I1_n.1 * I1_lo.2 < I1_lo.1 * I1_n.2 then true
  else if Ir_n.1 * Ir_lo.2 < Ir_lo.1 * Ir_n.2 then true
  else
    let A := I1_n.1 * I1_lo.2
    let B := I1_lo.1 * I1_n.2
    Ir_hi.1 * (Qr * B + (A - B)) * Ir_n.2 < Ir_n.1 * Ir_hi.2 * (Qr * B)

lemma checkLeaf_sound {n m m' r Q : ℕ} {I1_n Ir_n I1_lo Ir_lo Ir_hi : ℕ × ℕ}
    (_hn : 0 < n) (_hm : 0 < m) (hm' : 0 < m') (hr : 1 ≤ r) (hQ : 0 < Q)
    (_h1_eq : I 1 m = I 1 n) (_hr_eq : I r m = I r n)
    (hrough : ∀ q ∈ m'.primeFactors, Q ≤ q)
    (hI1_n_pos : 0 < I1_n.2) (hI1_n : (I1_n.1 : ℚ) / (I1_n.2 : ℚ) = I 1 n)
    (hIr_n_pos : 0 < Ir_n.2) (hIr_n : (Ir_n.1 : ℚ) / (Ir_n.2 : ℚ) = I r n)
    (hI1_lo_pos : 0 < I1_lo.2) (hI1_lo_num : 0 < I1_lo.1)
    (hI1_lo : ((I1_lo.1 : ℚ) / (I1_lo.2 : ℚ)) * I 1 m' ≤ I 1 n)
    (hIr_lo_pos : 0 < Ir_lo.2)
    (hIr_lo : ((Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ)) * I r m' ≤ I r n)
    (hIr_hi_pos : 0 < Ir_hi.2)
    (hIr_hi : I r n ≤ ((Ir_hi.1 : ℚ) / (Ir_hi.2 : ℚ)) * I r m')
    (hok : checkLeaf I1_n Ir_n (Q ^ (r - 1)) I1_lo Ir_lo Ir_hi = true) :
    False := by
  have h1m' : 1 ≤ I 1 m' := I_ge_one hm'
  have hrm' : 1 ≤ I r m' := I_ge_one hm'
  have hI1_lo_le : (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) ≤ (I1_n.1 : ℚ) / (I1_n.2 : ℚ) := by
    rw [hI1_n]
    calc
      (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) = ((I1_lo.1 : ℚ) / (I1_lo.2 : ℚ)) * 1 := (mul_one _).symm
      _ ≤ ((I1_lo.1 : ℚ) / (I1_lo.2 : ℚ)) * I 1 m' :=
          mul_le_mul_of_nonneg_left h1m' (by positivity)
      _ ≤ I 1 n := hI1_lo
  have hIr_lo_le : (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) ≤ (Ir_n.1 : ℚ) / (Ir_n.2 : ℚ) := by
    rw [hIr_n]
    calc
      (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) = ((Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ)) * 1 := (mul_one _).symm
      _ ≤ ((Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ)) * I r m' :=
          mul_le_mul_of_nonneg_left hrm' (by positivity)
      _ ≤ I r n := hIr_lo
  have hAB1 : I1_lo.1 * I1_n.2 ≤ I1_n.1 * I1_lo.2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hI1_lo_pos) (Nat.cast_pos.mpr hI1_n_pos)] at hI1_lo_le
    exact_mod_cast hI1_lo_le
  have hAB2 : Ir_lo.1 * Ir_n.2 ≤ Ir_n.1 * Ir_lo.2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hIr_lo_pos) (Nat.cast_pos.mpr hIr_n_pos)] at hIr_lo_le
    exact_mod_cast hIr_lo_le
  unfold checkLeaf at hok
  rw [if_neg (by omega), if_neg (by omega)] at hok
  simp only [decide_eq_true_eq] at hok
  set Qr := Q ^ (r - 1)
  set A := I1_n.1 * I1_lo.2
  set B := I1_lo.1 * I1_n.2
  have hQr_pos : 0 < Qr := pow_pos hQ (r - 1)
  have hB_pos : 0 < B := Nat.mul_pos hI1_lo_num hI1_n_pos
  have htail := I_linear_tail_bound hm' hr hQ hrough
  have hI1_m'_ub : I 1 m' ≤ (A : ℚ) / (B : ℚ) := by
    have hlo_pos : (0 : ℚ) < (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) :=
      div_pos (Nat.cast_pos.mpr hI1_lo_num) (Nat.cast_pos.mpr hI1_lo_pos)
    have hdiv : I 1 m' ≤ I 1 n / ((I1_lo.1 : ℚ) / (I1_lo.2 : ℚ)) := by
      rw [le_div_iff₀ hlo_pos, mul_comm]; exact hI1_lo
    rw [← hI1_n] at hdiv
    have hAB_eq : ((I1_n.1 : ℚ) / (I1_n.2 : ℚ)) / ((I1_lo.1 : ℚ) / (I1_lo.2 : ℚ)) =
        (A : ℚ) / (B : ℚ) := by
      have h1 : (A : ℚ) = (I1_n.1 : ℚ) * (I1_lo.2 : ℚ) := by dsimp only [A]; push_cast; rfl
      have h2 : (B : ℚ) = (I1_lo.1 : ℚ) * (I1_n.2 : ℚ) := by dsimp only [B]; push_cast; rfl
      rw [h1, h2, div_div_div_eq, mul_comm (I1_n.2 : ℚ)]
    rw [hAB_eq] at hdiv
    exact hdiv
  have hIr_m'_ub : I r m' ≤ ((Qr * B + (A - B) : ℕ) : ℚ) / ((Qr * B : ℕ) : ℚ) := by
    have hQr_q : ((Q : ℚ) ^ (r - 1)) = (Qr : ℚ) := by dsimp only [Qr]; push_cast; rfl
    rw [hQr_q] at htail
    have hstep : I r m' ≤ 1 + ((A : ℚ) / (B : ℚ) - 1) / (Qr : ℚ) := by
      have h1 : (I 1 m' - 1) / (Qr : ℚ) ≤ ((A : ℚ) / (B : ℚ) - 1) / (Qr : ℚ) :=
        div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have heq : 1 + ((A : ℚ) / (B : ℚ) - 1) / (Qr : ℚ) =
        ((Qr * B + (A - B) : ℕ) : ℚ) / ((Qr * B : ℕ) : ℚ) := by
      have hnum : ((Qr * B + (A - B) : ℕ) : ℚ) = (Qr : ℚ) * (B : ℚ) + ((A : ℚ) - (B : ℚ)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hAB1]
      have hden : ((Qr * B : ℕ) : ℚ) = (Qr : ℚ) * (B : ℚ) := Nat.cast_mul Qr B
      rw [hnum, hden]
      have hBne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      have hQne : (Qr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQr_pos.ne'
      field_simp [hBne, hQne]
    rw [← heq]
    exact hstep
  have hIr_n_ub : (Ir_n.1 : ℚ) / (Ir_n.2 : ℚ) ≤
      ((Ir_hi.1 : ℚ) / (Ir_hi.2 : ℚ)) *
        (((Qr * B + (A - B) : ℕ) : ℚ) / ((Qr * B : ℕ) : ℚ)) := by
    rw [hIr_n]
    exact le_trans hIr_hi (mul_le_mul_of_nonneg_left hIr_m'_ub (by positivity))
  rw [← mul_div_mul_comm, div_le_div_iff₀ (Nat.cast_pos.mpr hIr_n_pos)
    (mul_pos (Nat.cast_pos.mpr hIr_hi_pos) (Nat.cast_pos.mpr (Nat.mul_pos hQr_pos hB_pos)))] at hIr_n_ub
  have hnat : Ir_n.1 * (Ir_hi.2 * (Qr * B)) ≤ Ir_hi.1 * (Qr * B + (A - B)) * Ir_n.2 := by
    exact_mod_cast hIr_n_ub
  have hnat' : Ir_n.1 * Ir_hi.2 * (Qr * B) ≤ Ir_hi.1 * (Qr * B + (A - B)) * Ir_n.2 := by
    nlinarith
  omega

def checkLoop (n p_miss r Qr : ℕ) (I1_n Ir_n : ℕ × ℕ) (q : ℕ)
    (lo_forced : ℕ) (cont : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Bool)
    (I1_lo Ir_lo Ir_hi : ℕ × ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let a := lo_forced + k
    let b1 := cont (qMul I1_lo (qIExact 1 q a)) (qMul Ir_lo (qIExact r q a))
      (qMul Ir_hi (qIExact r q a))
    b1 && checkLoop n p_miss r Qr I1_n Ir_n q lo_forced cont I1_lo Ir_lo Ir_hi k

def checkDFS (n p_miss r Qr : ℕ) (I1_n Ir_n : ℕ × ℕ) :
    List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | [], I1_lo, Ir_lo, Ir_hi =>
    checkLeaf I1_n Ir_n Qr I1_lo Ir_lo Ir_hi
  | (q, steps) :: rest, I1_lo, Ir_lo, Ir_hi =>
    if I1_n.1 * I1_lo.2 < I1_lo.1 * I1_n.2 then true
    else if Ir_n.1 * Ir_lo.2 < Ir_lo.1 * Ir_n.2 then true
    else
      let eq := cVp q n
      let lo1 := eq - cVp q (cSigma 1 n)
      let lor := eq - cVp q (cSigma r n) / r
      let lo_forced := max lo1 lor
      if q == p_miss then
        checkLoop n p_miss r Qr I1_n Ir_n q lo_forced
          (checkDFS n p_miss r Qr I1_n Ir_n rest) I1_lo Ir_lo Ir_hi (eq - lo_forced)
      else if (q * (q - 1)) % r != 0 then
        checkDFS n p_miss r Qr I1_n Ir_n rest
          (qMul I1_lo (qIExact 1 q eq)) (qMul Ir_lo (qIExact r q eq))
          (qMul Ir_hi (qIExact r q eq))
      else
        let okExact := checkLoop n p_miss r Qr I1_n Ir_n q lo_forced
          (checkDFS n p_miss r Qr I1_n Ir_n rest) I1_lo Ir_lo Ir_hi steps
        let t := lo_forced + steps
        let okTail := checkDFS n p_miss r Qr I1_n Ir_n rest
          (qMul I1_lo (qIExact 1 q t)) (qMul Ir_lo (qIExact r q t))
          (qMul Ir_hi (qIInf r q))
        okExact && okTail

lemma checkLoop_extract {n p_miss r Qr q lo_forced : ℕ} {I1_n Ir_n I1_lo Ir_lo Ir_hi : ℕ × ℕ}
    {cont : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Bool} :
    ∀ k a : ℕ, lo_forced ≤ a → a < lo_forced + k →
      checkLoop n p_miss r Qr I1_n Ir_n q lo_forced cont I1_lo Ir_lo Ir_hi k = true →
      cont (qMul I1_lo (qIExact 1 q a)) (qMul Ir_lo (qIExact r q a))
        (qMul Ir_hi (qIExact r q a)) = true
  | 0, _, hlo, hhi, _ => by omega
  | k + 1, a, hlo, hhi, hok => by
      unfold checkLoop at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a = lo_forced + k
      · subst heq; exact hok.1
      · exact checkLoop_extract k a hlo (by omega) hok.2

lemma qIExact_num_pos {r q a : ℕ} (hq : q.Prime) : 0 < (qIExact r q a).1 := by
  have hval := qIExact_val (r := r) (q := q) (a := a) hq
  have hpos : 0 < I r (q ^ a) := I_pos (pow_pos hq.pos a)
  rw [← hval.2] at hpos
  by_contra h0
  have hnum0 : (qIExact r q a).1 = 0 := by omega
  rw [hnum0] at hpos
  simp at hpos

lemma qMul_num_pos {a b : ℕ × ℕ} (ha1 : 0 < a.1) (ha2 : 0 < a.2) (hb1 : 0 < b.1) (hb2 : 0 < b.2) :
    0 < (qMul a b).1 := by
  have hval := qMul_val a b ha2 hb2
  have hpos : (0 : ℚ) < ((qMul a b).1 : ℚ) / ((qMul a b).2 : ℚ) := by
    rw [hval.2]
    exact mul_pos (div_pos (Nat.cast_pos.mpr ha1) (Nat.cast_pos.mpr ha2))
      (div_pos (Nat.cast_pos.mpr hb1) (Nat.cast_pos.mpr hb2))
  by_contra h0
  have hnum0 : (qMul a b).1 = 0 := by omega
  rw [hnum0] at hpos
  simp at hpos

lemma peel_prime {m' q : ℕ} (hm' : 0 < m') (hq : q.Prime) :
    ∃ m'' : ℕ, 0 < m'' ∧ m' = q ^ (m'.factorization q) * m'' ∧
      Nat.Coprime (q ^ (m'.factorization q)) m'' ∧ q ∉ m''.primeFactors ∧
      (∀ l : ℕ, l ≠ q → m''.factorization l = m'.factorization l) ∧
      (∀ l ∈ m''.primeFactors, l ∈ m'.primeFactors ∧ l ≠ q) := by
  set a := m'.factorization q
  have hdvd : q ^ a ∣ m' := Nat.ordProj_dvd m' q
  set m'' := m' / q ^ a
  have hqa_pos : 0 < q ^ a := pow_pos hq.pos a
  have hm''_pos : 0 < m'' := Nat.div_pos (Nat.le_of_dvd hm' hdvd) hqa_pos
  have hmul : m' = q ^ a * m'' := (Nat.mul_div_cancel' hdvd).symm
  have hndvd : ¬ q ∣ m'' := Nat.not_dvd_ordCompl hq hm'.ne'
  have hcop : Nat.Coprime (q ^ a) m'' :=
    Nat.Coprime.pow_left a (hq.coprime_iff_not_dvd.mpr hndvd)
  have hnotmem : q ∉ m''.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
  have hfac_eq : ∀ l : ℕ, l ≠ q → m''.factorization l = m'.factorization l := by
    intro l hl
    have h1 := congrArg (fun x => x.factorization l) hmul
    rw [Nat.factorization_mul hqa_pos.ne' hm''_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hq.factorization, Finsupp.single_eq_of_ne hl, mul_zero, zero_add] at h1
    exact h1.symm
  have hpf_sub : ∀ l ∈ m''.primeFactors, l ∈ m'.primeFactors ∧ l ≠ q := by
    intro l hl
    have hl_ne : l ≠ q := fun heq => hnotmem (heq ▸ hl)
    have hl_mem : l ∈ m'.primeFactors := by
      rw [Nat.mem_primeFactors] at hl ⊢
      exact ⟨hl.1, dvd_trans hl.2.1 ⟨q ^ a, by rw [mul_comm]; exact hmul⟩, hm'.ne'⟩
    exact ⟨hl_mem, hl_ne⟩
  exact ⟨m'', hm''_pos, hmul, hcop, hnotmem, hfac_eq, hpf_sub⟩

lemma checkDFS_sound {n m p_miss r Q : ℕ} {I1_n Ir_n : ℕ × ℕ}
    (hn : 0 < n) (hm : 0 < m) (hr : 1 ≤ r) (hQ : 0 < Q)
    (hn_small : n < 2 ^ 60) (hs1_small : sigma 1 n < 2 ^ 60) (hsr_small : sigma r n < 2 ^ 60)
    (hs1 : sigma 1 n * m = sigma 1 m * n) (hsr : sigma r n * m ^ r = sigma r m * n ^ r)
    (hpmiss : m.factorization p_miss < n.factorization p_miss)
    (hfixed : ∀ q : ℕ, q.Prime → ¬ r ∣ q * (q - 1) → m.factorization q = n.factorization q)
    (hI1_n_pos : 0 < I1_n.2) (hI1_n : (I1_n.1 : ℚ) / (I1_n.2 : ℚ) = I 1 n)
    (hIr_n_pos : 0 < Ir_n.2) (hIr_n : (Ir_n.1 : ℚ) / (Ir_n.2 : ℚ) = I r n) :
    ∀ (P_steps : List (ℕ × ℕ)) (m' : ℕ) (I1_lo Ir_lo Ir_hi : ℕ × ℕ),
      0 < m' →
      (∀ x ∈ P_steps, x.1.Prime) →
      (P_steps.map Prod.fst).Nodup →
      (∀ q ∈ m'.primeFactors, Q ≤ q ∨ ∃ s, (q, s) ∈ P_steps) →
      (∀ x ∈ P_steps, m'.factorization x.1 = m.factorization x.1) →
      0 < I1_lo.1 → 0 < I1_lo.2 → ((I1_lo.1 : ℚ) / (I1_lo.2 : ℚ)) * I 1 m' ≤ I 1 n →
      0 < Ir_lo.2 → ((Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ)) * I r m' ≤ I r n →
      0 < Ir_hi.2 → I r n ≤ ((Ir_hi.1 : ℚ) / (Ir_hi.2 : ℚ)) * I r m' →
      checkDFS n p_miss r (Q ^ (r - 1)) I1_n Ir_n P_steps I1_lo Ir_lo Ir_hi = true →
      False
  | [], m', I1_lo, Ir_lo, Ir_hi, hm', _, _, hpf, _, hI1_1, hI1_2, hI1_le, hIr_2, hIr_le, hIrh_2, hIrh_le, hok => by
      have h1_eq : I 1 m = I 1 n := by
        unfold I
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have : ((sigma 1 m * n : ℕ) : ℚ) = ((sigma 1 n * m : ℕ) : ℚ) := by rw [hs1]
        push_cast at this; linarith
      have hr_eq : I r m = I r n := by
        unfold I
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have : ((sigma r m * n ^ r : ℕ) : ℚ) = ((sigma r n * m ^ r : ℕ) : ℚ) := by rw [hsr]
        push_cast at this; linarith
      have hrough : ∀ q ∈ m'.primeFactors, Q ≤ q := by
        intro q hq
        rcases hpf q hq with hQle | ⟨s, hs⟩
        · exact hQle
        · simp at hs
      exact checkLeaf_sound hn hm hm' hr hQ h1_eq hr_eq hrough
        hI1_n_pos hI1_n hIr_n_pos hIr_n hI1_2 hI1_1 hI1_le hIr_2 hIr_le hIrh_2 hIrh_le hok
  | (q, steps) :: rest, m', I1_lo, Ir_lo, Ir_hi, hm', hprimes, hnodup, hpf, hfac_eq,
      hI1_1, hI1_2, hI1_le, hIr_2, hIr_le, hIrh_2, hIrh_le, hok => by
      -- First handle early pruning!
      unfold checkDFS at hok
      have h1m' : 1 ≤ I 1 m' := I_ge_one hm'
      have hrm' : 1 ≤ I r m' := I_ge_one hm'
      have hI1_lo_le : (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) ≤ (I1_n.1 : ℚ) / (I1_n.2 : ℚ) := by
        rw [hI1_n]; nlinarith [hI1_le, show (0 : ℚ) ≤ (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) by positivity]
      have hIr_lo_le : (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) ≤ (Ir_n.1 : ℚ) / (Ir_n.2 : ℚ) := by
        rw [hIr_n]; nlinarith [hIr_le, show (0 : ℚ) ≤ (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) by positivity]
      have hAB1 : I1_lo.1 * I1_n.2 ≤ I1_n.1 * I1_lo.2 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hI1_2) (Nat.cast_pos.mpr hI1_n_pos)] at hI1_lo_le
        exact_mod_cast hI1_lo_le
      have hAB2 : Ir_lo.1 * Ir_n.2 ≤ Ir_n.1 * Ir_lo.2 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hIr_2) (Nat.cast_pos.mpr hIr_n_pos)] at hIr_lo_le
        exact_mod_cast hIr_lo_le
      rw [if_neg (by omega), if_neg (by omega)] at hok
      dsimp only at hok
      have hq : q.Prime := hprimes (q, steps) (by simp)
      have hprimes_rest : ∀ x ∈ rest, x.1.Prime := fun x hx => hprimes x (by simp [hx])
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hq_not_rest : ∀ x ∈ rest, x.1 ≠ q := fun x hx heq =>
        hnodup.1 (List.mem_map.mpr ⟨x, hx, heq⟩)
      obtain ⟨m'', hm''_pos, hm'_mul, hcop, hq_not_m'', hm''_fac, hm''_pf⟩ := peel_prime hm' hq
      have hpf_rest : ∀ l ∈ m''.primeFactors, Q ≤ l ∨ ∃ s, (l, s) ∈ rest := by
        intro l hl
        rcases hm''_pf l hl with ⟨hl_m', hl_neq⟩
        rcases hpf l hl_m' with hQle | ⟨s, hs⟩
        · exact Or.inl hQle
        · simp only [List.mem_cons, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, _⟩ | hrest
          · exact absurd rfl hl_neq
          · exact Or.inr ⟨s, hrest⟩
      have hfac_rest : ∀ x ∈ rest, m''.factorization x.1 = m.factorization x.1 := by
        intro x hx
        rw [hm''_fac x.1 (hq_not_rest x hx), hfac_eq x (by simp [hx])]
      have ha_eq : m'.factorization q = m.factorization q := hfac_eq (q, steps) (by simp)
      set a := m.factorization q
      have hI1_split : I 1 m' = I 1 (q ^ a) * I 1 m'' := by
        conv_lhs => rw [hm'_mul]
        rw [I_mul_of_coprime hcop, ha_eq]
      have hIr_split : I r m' = I r (q ^ a) * I r m'' := by
        conv_lhs => rw [hm'_mul]
        rw [I_mul_of_coprime hcop, ha_eq]
      -- Compute exact cVp values
      have heq_n : cVp q n = n.factorization q := cVp_eq_factorization hq hn hn_small
      have heq_s1 : cVp q (cSigma 1 n) = (sigma 1 n).factorization q := by
        rw [cSigma_eq_sigma 1 n hn]
        exact cVp_eq_factorization hq (sigma_pos hn) hs1_small
      have heq_sr : cVp q (cSigma r n) = (sigma r n).factorization q := by
        rw [cSigma_eq_sigma r n hn]
        exact cVp_eq_factorization hq (sigma_pos hn) hsr_small
      have hb1 := factorization_bound_of_sigma_eq (r := 1) (p := q) hn hm (by decide) (by simpa using hs1)
      have hbr := factorization_bound_of_sigma_eq (p := q) hn hm (by omega) hsr
      set lo_forced := max (cVp q n - cVp q (cSigma 1 n)) (cVp q n - cVp q (cSigma r n) / r)
      have ha_ge : lo_forced ≤ a := by
        rw [Nat.div_one] at hb1
        simp only [lo_forced, heq_n, heq_s1, heq_sr]
        omega
      -- Helper for an exact branch `a_val = a`
      have exact_step : ∀ (hok' : checkDFS n p_miss r (Q ^ (r - 1)) I1_n Ir_n rest
          (qMul I1_lo (qIExact 1 q a)) (qMul Ir_lo (qIExact r q a))
          (qMul Ir_hi (qIExact r q a)) = true), False := by
        intro hok'
        have hv1 := qIExact_val (r := 1) (q := q) (a := a) hq
        have hvr := qIExact_val (r := r) (q := q) (a := a) hq
        have hm1 := qMul_val I1_lo (qIExact 1 q a) hI1_2 hv1.1
        have hmr := qMul_val Ir_lo (qIExact r q a) hIr_2 hvr.1
        have hmrh := qMul_val Ir_hi (qIExact r q a) hIrh_2 hvr.1
        have hnum1 := qMul_num_pos hI1_1 hI1_2 (qIExact_num_pos hq) hv1.1
        refine checkDFS_sound hn hm hr hQ hn_small hs1_small hsr_small hs1 hsr hpmiss hfixed
          hI1_n_pos hI1_n hIr_n_pos hIr_n rest m'' _ _ _ hm''_pos hprimes_rest hnodup.2
          hpf_rest hfac_rest hnum1 hm1.1 ?_ hmr.1 ?_ hmrh.1 ?_ hok'
        · rw [hm1.2, hv1.2, mul_assoc, ← hI1_split]; exact hI1_le
        · rw [hmr.2, hvr.2, mul_assoc, ← hIr_split]; exact hIr_le
        · rw [hmrh.2, hvr.2, mul_assoc, ← hIr_split]; exact hIrh_le
      -- Case split matching checkDFS
      split_ifs at hok with hq_pm hq_ndvd
      · simp only [beq_iff_eq] at hq_pm
        subst hq_pm
        have ha_lt : a < cVp q n := by rw [heq_n]; exact hpmiss
        have hok' := checkLoop_extract (cVp q n - lo_forced) a ha_ge (by omega) hok
        exact exact_step hok'
      · simp only [bne_iff_ne] at hq_ndvd
        have hndvd : ¬ r ∣ q * (q - 1) := fun h => hq_ndvd (Nat.mod_eq_zero_of_dvd h)
        have ha_eq_n : a = cVp q n := by rw [heq_n]; exact hfixed q hq hndvd
        rw [← ha_eq_n] at hok
        exact exact_step hok
      · simp only [Bool.and_eq_true] at hok
        by_cases ha_lt : a < lo_forced + steps
        · have hok' := checkLoop_extract steps a ha_ge ha_lt hok.1
          exact exact_step hok'
        · set t := lo_forced + steps
          have ht_le : t ≤ a := by omega
          have hv1 := qIExact_val (r := 1) (q := q) (a := t) hq
          have hvr := qIExact_val (r := r) (q := q) (a := t) hq
          have hvinf := qIInf_val (r := r) (q := q) hq hr
          have hm1 := qMul_val I1_lo (qIExact 1 q t) hI1_2 hv1.1
          have hmr := qMul_val Ir_lo (qIExact r q t) hIr_2 hvr.1
          have hmrh := qMul_val Ir_hi (qIInf r q) hIrh_2 hvinf.1
          have hnum1 := qMul_num_pos hI1_1 hI1_2 (qIExact_num_pos hq) hv1.1
          have hmono1 : I 1 (q ^ t) ≤ I 1 (q ^ a) := I_prime_pow_mono hq ht_le
          have hmonor : I r (q ^ t) ≤ I r (q ^ a) := I_prime_pow_mono hq ht_le
          have hcapr : I r (q ^ a) ≤ (q : ℚ) ^ r / ((q : ℚ) ^ r - 1) := I_prime_pow_le_inf hq hr
          refine checkDFS_sound hn hm hr hQ hn_small hs1_small hsr_small hs1 hsr hpmiss hfixed
            hI1_n_pos hI1_n hIr_n_pos hIr_n rest m'' _ _ _ hm''_pos hprimes_rest hnodup.2
            hpf_rest hfac_rest hnum1 hm1.1 ?_ hmr.1 ?_ hmrh.1 ?_ hok.2
          · rw [hm1.2, hv1.2, mul_assoc]
            calc
              (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) * (I 1 (q ^ t) * I 1 m'')
                  ≤ (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) * (I 1 (q ^ a) * I 1 m'') :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hmono1 (le_of_lt (I_pos hm''_pos))) (by positivity)
              _ = (I1_lo.1 : ℚ) / (I1_lo.2 : ℚ) * I 1 m' := by rw [← hI1_split]
              _ ≤ I 1 n := hI1_le
          · rw [hmr.2, hvr.2, mul_assoc]
            calc
              (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) * (I r (q ^ t) * I r m'')
                  ≤ (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) * (I r (q ^ a) * I r m'') :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hmonor (le_of_lt (I_pos hm''_pos))) (by positivity)
              _ = (Ir_lo.1 : ℚ) / (Ir_lo.2 : ℚ) * I r m' := by rw [← hIr_split]
              _ ≤ I r n := hIr_le
          · rw [hmrh.2, hvinf.2, mul_assoc]
            calc
              I r n ≤ (Ir_hi.1 : ℚ) / (Ir_hi.2 : ℚ) * I r m' := hIrh_le
              _ = (Ir_hi.1 : ℚ) / (Ir_hi.2 : ℚ) * (I r (q ^ a) * I r m'') := by rw [hIr_split]
              _ ≤ (Ir_hi.1 : ℚ) / (Ir_hi.2 : ℚ) * (((q : ℚ) ^ r / ((q : ℚ) ^ r - 1)) * I r m'') :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hcapr (le_of_lt (I_pos hm''_pos))) (by positivity)

/- ### Part 3: Classification of the 99 surviving (n, p, r) triples for 300 < n <= 600 -/

def checkAllPrimesLt (Q : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (List.range Q).all fun q =>
    if Nat.Prime q then P.any (fun x => x.1 == q) else true

def checkPrimesList (P : List (ℕ × ℕ)) : Bool :=
  P.all (fun x => Nat.Prime x.1) && (P.map Prod.fst).Nodup

lemma elim_triple {n m p_miss r Q : ℕ} {P_steps : List (ℕ × ℕ)}
    (hn : 0 < n) (hm : 0 < m) (hr : 1 ≤ r) (hQ : 0 < Q)
    (hn_small : n < 2 ^ 60) (hs1_small : cSigma 1 n < 2 ^ 60) (hsr_small : cSigma r n < 2 ^ 60)
    (hs1 : sigma 1 n * m = sigma 1 m * n) (hsr : sigma r n * m ^ r = sigma r m * n ^ r)
    (hpmiss : m.factorization p_miss < n.factorization p_miss)
    (hfixed : ∀ q : ℕ, q.Prime → ¬ r ∣ q * (q - 1) → m.factorization q = n.factorization q)
    (hP_valid : checkPrimesList P_steps = true)
    (hP_cover : checkAllPrimesLt Q P_steps = true)
    (hdfs : checkDFS n p_miss r (Q ^ (r - 1)) (cSigma 1 n, n) (cSigma r n, n ^ r)
      P_steps (1, 1) (1, 1) (1, 1) = true) : False := by
  have hs1_eq : cSigma 1 n = sigma 1 n := cSigma_eq_sigma 1 n hn
  have hsr_eq : cSigma r n = sigma r n := cSigma_eq_sigma r n hn
  simp only [checkPrimesList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hP_valid
  have hpf_cov : ∀ q ∈ m.primeFactors, Q ≤ q ∨ ∃ s, (q, s) ∈ P_steps := by
    intro q hq
    by_cases hlt : q < Q
    · right
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hmem := List.all_eq_true.mp hP_cover q (List.mem_range.mpr hlt)
      simp only [hq_prime, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hmem
      rcases hmem with ⟨⟨q', s⟩, hmem', hqq⟩
      dsimp only at hqq
      subst hqq
      exact ⟨s, hmem'⟩
    · left; omega
  have hI1_n : ((cSigma 1 n : ℕ) : ℚ) / (n : ℚ) = I 1 n := by
    rw [hs1_eq]; unfold I; simp
  have hIr_n : ((cSigma r n : ℕ) : ℚ) / ((n ^ r : ℕ) : ℚ) = I r n := by
    rw [hsr_eq]; unfold I; push_cast; rfl
  have h1_eq : I 1 m = I 1 n := by
    unfold I
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : ((sigma 1 m * n : ℕ) : ℚ) = ((sigma 1 n * m : ℕ) : ℚ) := by rw [hs1]
    push_cast at this; linarith
  have hr_eq : I r m = I r n := by
    unfold I
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : ((sigma r m * n ^ r : ℕ) : ℚ) = ((sigma r n * m ^ r : ℕ) : ℚ) := by rw [hsr]
    push_cast at this; linarith
  exact checkDFS_sound hn hm hr hQ hn_small (hs1_eq ▸ hs1_small) (hsr_eq ▸ hsr_small)
    hs1 hsr hpmiss hfixed hn hI1_n (pow_pos hn r) hIr_n
    P_steps m (1, 1) (1, 1) (1, 1) hm
    hP_valid.1 hP_valid.2 hpf_cov (fun _ _ => rfl)
    (by decide) (by decide) (by simp [h1_eq])
    (by decide) (by simp [hr_eq])
    (by decide) (by simp [hr_eq])
    hdfs

def configOf (n p r : ℕ) : Option (ℕ × List (ℕ × ℕ)) :=
  match n, p, r with
  | 306, 3, 3 => some (11, [(2, 0), (3, 0), (5, 0), (7, 1)])
  | 308, 2, 2 => some (7, [(2, 0), (3, 1), (5, 1)])
  | 310, 2, 2 => some (3, [(2, 0)])
  | 312, 2, 2 => some (11, [(2, 0), (3, 2), (5, 1), (7, 1)])
  | 318, 2, 2 => some (3, [(2, 0)])
  | 318, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 321, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 322, 2, 2 => some (3, [(2, 0)])
  | 330, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 330, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 336, 2, 2 => some (13, [(2, 0), (3, 1), (5, 1), (7, 1), (11, 1)])
  | 340, 2, 2 => some (7, [(2, 0), (3, 1), (5, 0)])
  | 345, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 348, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 354, 2, 2 => some (3, [(2, 0)])
  | 354, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 357, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 360, 3, 3 => some (11, [(2, 0), (3, 0), (5, 0), (7, 1)])
  | 364, 2, 2 => some (7, [(2, 0), (3, 1), (5, 1)])
  | 366, 2, 2 => some (3, [(2, 0)])
  | 370, 2, 2 => some (3, [(2, 0)])
  | 372, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 374, 2, 2 => some (3, [(2, 0)])
  | 378, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 380, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 390, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 390, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 402, 2, 2 => some (3, [(2, 0)])
  | 406, 2, 2 => some (3, [(2, 0)])
  | 408, 2, 2 => some (13, [(2, 0), (3, 2), (5, 1), (7, 1), (11, 1)])
  | 408, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 410, 2, 2 => some (3, [(2, 0)])
  | 414, 3, 3 => some (11, [(2, 0), (3, 0), (5, 0), (7, 1)])
  | 418, 2, 2 => some (3, [(2, 0)])
  | 420, 2, 2 => some (7, [(2, 0), (3, 0), (5, 0)])
  | 426, 2, 2 => some (3, [(2, 0)])
  | 426, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 430, 2, 2 => some (3, [(2, 0)])
  | 432, 2, 2 => some (13, [(2, 0), (3, 0), (5, 1), (7, 1), (11, 1)])
  | 434, 2, 2 => some (3, [(2, 0)])
  | 435, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 438, 2, 2 => some (3, [(2, 0)])
  | 440, 2, 2 => some (11, [(2, 0), (3, 1), (5, 0), (7, 1)])
  | 442, 2, 2 => some (3, [(2, 0)])
  | 444, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 456, 2, 2 => some (13, [(2, 0), (3, 2), (5, 1), (7, 1), (11, 1)])
  | 459, 3, 3 => some (23, [(2, 0), (3, 0), (5, 0), (7, 1), (11, 0), (13, 1), (17, 0), (19, 1)])
  | 460, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 462, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 462, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 470, 2, 2 => some (3, [(2, 0)])
  | 474, 2, 2 => some (3, [(2, 0)])
  | 476, 2, 2 => some (7, [(2, 0), (3, 1), (5, 1)])
  | 477, 3, 3 => some (11, [(2, 0), (3, 0), (5, 0), (7, 1)])
  | 480, 2, 2 => some (23, [(2, 0), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)])
  | 480, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 492, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 494, 2, 2 => some (3, [(2, 0)])
  | 495, 3, 3 => some (11, [(2, 0), (3, 0), (5, 0), (7, 1)])
  | 498, 2, 2 => some (3, [(2, 0)])
  | 498, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 500, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 506, 2, 2 => some (3, [(2, 0)])
  | 510, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 510, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 516, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 518, 2, 2 => some (3, [(2, 0)])
  | 520, 2, 2 => some (11, [(2, 0), (3, 1), (5, 1), (7, 1)])
  | 520, 5, 2 => some (7, [(2, 1), (3, 1), (5, 0)])
  | 522, 3, 3 => some (11, [(2, 0), (3, 0), (5, 0), (7, 1)])
  | 528, 2, 2 => some (13, [(2, 0), (3, 1), (5, 1), (7, 1), (11, 0)])
  | 530, 2, 2 => some (3, [(2, 0)])
  | 532, 2, 2 => some (7, [(2, 0), (3, 1), (5, 1)])
  | 532, 7, 3 => some (11, [(2, 0), (3, 1), (5, 0), (7, 0)])
  | 534, 2, 2 => some (3, [(2, 0)])
  | 534, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 537, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 540, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 546, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 552, 2, 2 => some (13, [(2, 0), (3, 2), (5, 1), (7, 1), (11, 1)])
  | 552, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 560, 2, 2 => some (13, [(2, 0), (3, 1), (5, 1), (7, 1), (11, 1)])
  | 561, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 564, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 570, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 570, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 570, 5, 2 => some (7, [(2, 2), (3, 1), (5, 0)])
  | 572, 2, 2 => some (7, [(2, 0), (3, 1), (5, 1)])
  | 574, 2, 2 => some (3, [(2, 0)])
  | 580, 2, 2 => some (5, [(2, 0), (3, 1)])
  | 582, 2, 2 => some (3, [(2, 0)])
  | 585, 13, 2 => some (17, [(2, 1), (3, 0), (5, 1), (7, 1), (11, 1), (13, 0)])
  | 588, 3, 2 => some (5, [(2, 0), (3, 0)])
  | 590, 2, 2 => some (3, [(2, 0)])
  | 591, 3, 3 => some (5, [(2, 0), (3, 0)])
  | 594, 2, 2 => some (5, [(2, 0), (3, 0)])
  | 594, 3, 3 => some (23, [(2, 0), (3, 0), (5, 0), (7, 1), (11, 0), (13, 1), (17, 0), (19, 1)])
  | 598, 2, 2 => some (3, [(2, 0)])
  | 600, 5, 2 => some (23, [(2, 1), (3, 1), (5, 0), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)])
  | _, _, _ => none

def checkOne (n : ℕ) : Bool :=
  let s1 := cSigma 1 n
  (List.range (n + 1)).all fun p =>
    if n % p == 0 && s1 % p == 0 && Nat.Prime p then
      (List.range (p + 1)).all fun r =>
        if (p * (p - 1)) % r == 0 && Nat.Prime r then
          let sr := cSigma r n
          if sr % (p ^ r) != 0 then true
          else
            match configOf n p r with
            | none => false
            | some (Q, P_steps) =>
              (n < 2 ^ 60) && (s1 < 2 ^ 60) && (sr < 2 ^ 60) && (0 < Q) &&
              checkPrimesList P_steps && checkAllPrimesLt Q P_steps &&
              checkDFS n p r (Q ^ (r - 1)) (s1, n) (sr, n ^ r) P_steps (1, 1) (1, 1) (1, 1)
        else true
    else true

def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all fun idx => checkOne (lo + idx)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1000000 in
lemma checkRange_301_400 : checkRange 301 100 = true := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1000000 in
lemma checkRange_401_500 : checkRange 401 100 = true := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1000000 in
lemma checkRange_501_600 : checkRange 501 100 = true := by decide

end OMA.P_OeisA1157_R2_H2_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n m hlo hn_le hn_pos hm_pos hpf_ne hs1 r hr_mem hsr
  open OMA.P_OeisA1157_R2_H2_R2_H2_R1_H2_R1_H1 in
  -- Step 1: n cannot divide m
  have hndvd : ¬ n ∣ m := fun hdvd => by
    have heq := eq_of_dvd_of_sigma_one_eq hn_pos hm_pos hdvd hs1
    exact hpf_ne (congrArg Nat.primeFactors heq.symm)
  -- Step 2: find a prime p | n with m.factorization p < n.factorization p
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ m.factorization p < n.factorization p := by
    by_contra hno
    push Not at hno
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd hn_pos.ne' hm_pos.ne']
    intro p
    by_cases hp : p ∈ n.primeFactors
    · rw [Nat.mem_primeFactors] at hp
      exact hno p hp.1 hp.2.1
    · have h0 : n.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hpr : p.Prime
        · right; left; exact fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hn_pos.ne'⟩)
        · left; exact hpr
      omega
  obtain ⟨p, hp_prime, hp_dvd_n, hp_lt⟩ := hex_p
  -- Step 3: r is prime and divides p * (p - 1), and fixes all q with not (r | q * (q - 1))
  set S := (n.primeFactors ∪ m.primeFactors).filter (fun q => n.factorization q ≠ m.factorization q)
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_gcd : r ∣ S.gcd (fun q => q * (q - 1)) := Nat.dvd_of_mem_primeFactors hr_mem
  have hp_in_S : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_union]
    exact ⟨Or.inl (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, hn_pos.ne'⟩), by omega⟩
  have hr_dvd_p : r ∣ p * (p - 1) := dvd_trans hr_dvd_gcd (Finset.gcd_dvd hp_in_S)
  have hfixed : ∀ q : ℕ, q.Prime → ¬ r ∣ q * (q - 1) → m.factorization q = n.factorization q := by
    intro q hq hnd
    by_contra hne
    have hq_in_S : q ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_union]
      refine ⟨?_, fun h => hne h.symm⟩
      by_cases h0 : n.factorization q = 0
      · have hm0 : m.factorization q ≠ 0 := fun h => hne (h.trans h0.symm)
        right
        exact Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_of_factorization_pos hm0, hm_pos.ne'⟩
      · left
        exact Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_of_factorization_pos h0, hn_pos.ne'⟩
    exact hnd (dvd_trans hr_dvd_gcd (Finset.gcd_dvd hq_in_S))
  -- Step 4: p | sigma 1 n and p^r | sigma r n
  have hb1 := factorization_bound_of_sigma_eq (r := 1) (p := p) hn_pos hm_pos (by decide) (by simpa using hs1)
  have hbr := factorization_bound_of_sigma_eq (p := p) hn_pos hm_pos hr_prime.pos hsr
  have hs1_pos : 0 < ArithmeticFunction.sigma 1 n := sigma_pos hn_pos
  have hsr_pos : 0 < ArithmeticFunction.sigma r n := sigma_pos hn_pos
  have hp_dvd_s1 : p ∣ ArithmeticFunction.sigma 1 n := by
    rw [Nat.div_one] at hb1
    exact Nat.dvd_of_factorization_pos (by omega : (ArithmeticFunction.sigma 1 n).factorization p ≠ 0)
  have hpr_dvd_sr : p ^ r ∣ ArithmeticFunction.sigma r n := by
    have hr_le : r ≤ (ArithmeticFunction.sigma r n).factorization p := by
      have h1 : 1 ≤ (ArithmeticFunction.sigma r n).factorization p / r := by omega
      rw [Nat.le_div_iff_mul_le hr_prime.pos] at h1
      linarith
    exact dvd_trans (Nat.pow_dvd_pow p hr_le) (Nat.ordProj_dvd _ p)
  -- Step 5: invoke checkRange for 300 < n <= 600
  have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos hp_dvd_n
  have hr_le_p : r ≤ p := by
    rcases hr_prime.dvd_mul.mp hr_dvd_p with h1 | h2
    · exact Nat.le_of_dvd hp_prime.pos h1
    · have : 0 < p - 1 := by have := hp_prime.two_le; omega
      have := Nat.le_of_dvd this h2
      omega
  have hall_n : checkOne n = true := by
    by_cases h1 : n ≤ 400
    · have h := List.all_eq_true.mp checkRange_301_400 (n - 301) (List.mem_range.mpr (by omega))
      rw [show 301 + (n - 301) = n by omega] at h
      exact h
    · by_cases h2 : n ≤ 500
      · have h := List.all_eq_true.mp checkRange_401_500 (n - 401) (List.mem_range.mpr (by omega))
        rw [show 401 + (n - 401) = n by omega] at h
        exact h
      · have h := List.all_eq_true.mp checkRange_501_600 (n - 501) (List.mem_range.mpr (by omega))
        rw [show 501 + (n - 501) = n by omega] at h
        exact h
  unfold checkOne at hall_n
  dsimp only at hall_n
  have hall_p := List.all_eq_true.mp hall_n p (List.mem_range.mpr (by omega))
  have hs1_c : cSigma 1 n = ArithmeticFunction.sigma 1 n := cSigma_eq_sigma 1 n hn_pos
  have hsr_c : cSigma r n = ArithmeticFunction.sigma r n := cSigma_eq_sigma r n hn_pos
  have hp_mod : n % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_n
  have hs1_mod : cSigma 1 n % p = 0 := by rw [hs1_c]; exact Nat.mod_eq_zero_of_dvd hp_dvd_s1
  simp only [hp_prime, hp_mod, hs1_mod, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hall_p
  have hall_r := List.all_eq_true.mp hall_p r (List.mem_range.mpr (by omega))
  have hr_mod : (p * (p - 1)) % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd_p
  simp only [hr_prime, hr_mod, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hall_r
  have hsr_mod : cSigma r n % (p ^ r) = 0 := by rw [hsr_c]; exact Nat.mod_eq_zero_of_dvd hpr_dvd_sr
  simp only [hsr_mod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hall_r
  cases hcfg : configOf n p r with
  | none => rw [hcfg] at hall_r; simp at hall_r
  | some qp =>
    rcases qp with ⟨Q, P_steps⟩
    rw [hcfg] at hall_r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall_r
    rcases hall_r with ⟨⟨⟨⟨⟨⟨hn_sm, hs1_sm⟩, hsr_sm⟩, hQ_pos⟩, hP_val⟩, hP_cov⟩, hdfs⟩
    exact elim_triple hn_pos hm_pos hr_prime.one_lt.le hQ_pos hn_sm hs1_sm hsr_sm
      hs1 hsr hp_lt hfixed hP_val hP_cov hdfs
