import OMAReductions.R_oeis_a387231_c2_R3

-- Credit: @ordinarybob

/-!
# Proof of oeis-a387231-c2.R3.H2

We prove the linear-in-`n` upper bound for products `k * r * t ≤ 4 * T^2` where `k` is
`m`-smooth and `r ≤ t` are primes with `T ≤ 2^n * r`.

1. From the central binomial inequality `Nat.choose (2 * M) M ≤ 4 ^ M`, we obtain the
   dyadic Chebyshev bound `j * #{p prime : 2^j < p ≤ 2^(j+1)} ≤ 2^(j+1)` for every `j ≥ 1`,
   and hence `(Nat.log 2 X + 1) * π(X) ≤ 20 * X` for all `X : ℕ`.
2. By induction on the prime support `F`, every finite set `K` of positive `F`-smooth
   integers satisfies `∑ k ∈ K, (1 : ℚ) / k ≤ 2 ^ F.card`.
3. Partitioning `r` into `n + 3 ≤ 4 * n` dyadic shells `(2^j, 2^(j+1)]` around `[T / 2^n, 2*T]`
   and applying Chebyshev to both `r` and `t ≤ 4 * T^2 / (k * r)` yields the desired bound
   with `C = 2560 * 2 ^ m.primeFactors.card` and `B = 2 ^ (4 * n + 8)`.
-/

namespace OMA.P_oeis_a387231_c2_R3_H2

open Finset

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
      exact (haP.coprime_iff_not_dvd).mpr (fun hd => hne ((hpP.eq_one_or_self_of_dvd a hd).resolve_left haP.ne_one))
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

private lemma geom_half_sum_le (E : ℕ) :
    ∑ e ∈ Finset.range E, ((1 : ℚ) / 2) ^ e ≤ 2 := by
  have h : ∑ e ∈ Finset.range E, ((1 : ℚ) / 2) ^ e = 2 - 2 * ((1 : ℚ) / 2) ^ E := by
    induction E with
    | zero => norm_num
    | succ E ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hpos : (0 : ℚ) ≤ 2 * ((1 : ℚ) / 2) ^ E := by positivity
  linarith

private lemma prime_inv_geom_sum_le {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.range E, ((p : ℚ)⁻¹) ^ e ≤ 2 := by
  calc
    ∑ e ∈ Finset.range E, ((p : ℚ)⁻¹) ^ e
        ≤ ∑ e ∈ Finset.range E, ((1 : ℚ) / 2) ^ e := by
      refine Finset.sum_le_sum fun e _ => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ e
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
    _ ≤ 2 := geom_half_sum_le E

private lemma sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : g a ∈ t.image g
    · rw [Finset.insert_eq_of_mem h]
      linarith [hf (g a)]
    · rw [Finset.sum_insert h]
      linarith

private lemma smooth_recip_sum_le (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    ∀ (K : Finset ℕ), (∀ k ∈ K, 0 < k ∧ k.primeFactors ⊆ F) →
      ∑ k ∈ K, (1 : ℚ) / (k : ℚ) ≤ (2 : ℚ) ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro K hK
    have hsub : K ⊆ {1} := by
      intro k hk
      rw [Finset.mem_singleton]
      obtain ⟨hkpos, hpf⟩ := hK k hk
      by_contra hne
      have hge2 : 2 ≤ k := by omega
      have hm : k.minFac ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩
      exact Finset.notMem_empty _ (hpf hm)
    calc
      ∑ k ∈ K, (1 : ℚ) / (k : ℚ)
          ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℚ) / (k : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = (2 : ℚ) ^ (∅ : Finset ℕ).card := by simp
  | @insert p s hps ih =>
    intro K hK
    have hp : p.Prime := hF p (Finset.mem_insert_self p s)
    have hsF : ∀ q ∈ s, q.Prime := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    set E : ℕ := K.sup (fun k => k.factorization p)
    set K' : Finset ℕ := K.image (fun k => k / p ^ (k.factorization p))
    have hK' : ∀ k' ∈ K', 0 < k' ∧ k'.primeFactors ⊆ s := by
      intro k' hk'
      obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.mp hk'
      obtain ⟨hkpos, hkpf⟩ := hK k hkK
      have hdvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
      have hmul : p ^ (k.factorization p) * (k / p ^ (k.factorization p)) = k :=
        Nat.mul_div_cancel' hdvd
      have hk'pos : 0 < k / p ^ (k.factorization p) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, mul_zero] at hmul
        omega
      have hndvd_p : ¬ p ∣ k / p ^ (k.factorization p) := by
        intro hdiv
        have hpow : p ^ (k.factorization p + 1) ∣ k := by
          rw [pow_succ]
          conv_rhs => rw [← hmul]
          exact mul_dvd_mul_left _ hdiv
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mp hpow
        omega
      refine ⟨hk'pos, fun q hq => ?_⟩
      have hq_info := Nat.mem_primeFactors.mp hq
      have hk'_dvd : k / p ^ (k.factorization p) ∣ k :=
        ⟨p ^ (k.factorization p), by rw [mul_comm, hmul]⟩
      have hq_dvd_k : q ∣ k := dvd_trans hq_info.2.1 hk'_dvd
      have hq_ins : q ∈ insert p s :=
        hkpf (Nat.mem_primeFactors.mpr ⟨hq_info.1, hq_dvd_k, by omega⟩)
      rcases Finset.mem_insert.mp hq_ins with rfl | hqs
      · exact absurd hq_info.2.1 hndvd_p
      · exact hqs
    let g : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hsub : K ⊆ ((Finset.range (E + 1)) ×ˢ K').image g := by
      intro k hk
      rw [Finset.mem_image]
      refine ⟨(k.factorization p, k / p ^ (k.factorization p)), ?_, ?_⟩
      · rw [Finset.mem_product]
        refine ⟨Finset.mem_range.mpr ?_, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
        have hle : k.factorization p ≤ E := Finset.le_sup (f := fun k => k.factorization p) hk
        omega
      · exact Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
    calc
      ∑ k ∈ K, (1 : ℚ) / (k : ℚ)
          ≤ ∑ k ∈ ((Finset.range (E + 1)) ×ˢ K').image g, (1 : ℚ) / (k : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ (Finset.range (E + 1)) ×ˢ K', (1 : ℚ) / ((g x : ℕ) : ℚ) :=
        sum_image_le ((Finset.range (E + 1)) ×ˢ K') g (fun n => (1 : ℚ) / (n : ℚ))
          (fun _ => by positivity)
      _ = ∑ e ∈ Finset.range (E + 1), ∑ k' ∈ K', (((p : ℚ)⁻¹) ^ e * ((1 : ℚ) / (k' : ℚ))) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k' _ => ?_
        dsimp [g]
        push_cast
        rw [one_div, one_div, mul_inv, inv_pow]
      _ = (∑ e ∈ Finset.range (E + 1), ((p : ℚ)⁻¹) ^ e) * (∑ k' ∈ K', (1 : ℚ) / (k' : ℚ)) := by
        rw [Finset.sum_mul_sum]
      _ ≤ 2 * (2 : ℚ) ^ s.card := by
        refine mul_le_mul (prime_inv_geom_sum_le hp (E + 1)) (ih hsF K' hK') ?_ (by norm_num)
        exact Finset.sum_nonneg fun _ _ => by positivity
      _ = (2 : ℚ) ^ (insert p s).card := by
        rw [Finset.card_insert_of_notMem hps, pow_succ, mul_comm]

theorem main_proof : OMA.R_oeis_a387231_c2_R3.H2 := by
  classical
  intro m hm
  refine ⟨2560 * 2 ^ m.primeFactors.card, ?_⟩
  intro n hn
  refine ⟨2 ^ (4 * n + 8), ?_⟩
  intro T hT
  set L : ℕ := Nat.log 2 T
  have hL_ge : 4 * n + 8 ≤ L :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_lt hT)
  have hT_pos : 0 < T := by
    have : 0 < 2 ^ (4 * n + 8) := Nat.two_pow_pos _
    omega
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hT_lt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
  set K_set : Finset ℕ :=
    (Finset.Icc 1 (4 * T ^ 2)).filter (fun k => k.primeFactors ⊆ m.primeFactors)
  set J_set : Finset ℕ := Finset.Icc (L - n - 1) (L + 1)
  let R_set : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  let T_set : ℕ → ℕ → Finset ℕ := fun k r =>
    (Finset.Icc (2 ^ (L - n)) (4 * T ^ 2 / (k * r))).filter Nat.Prime
  let S : Finset ℕ :=
    K_set.biUnion fun k =>
      J_set.biUnion fun j =>
        (R_set j).biUnion fun r =>
          (T_set k r).image fun t => k * r * t
  refine ⟨S, ?_, ?_⟩
  · have hS_card : S.card ≤
        ∑ k ∈ K_set, ∑ j ∈ J_set, ∑ r ∈ R_set j, (T_set k r).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
      exact Finset.card_image_le
    have hT_bound : ∀ k ∈ K_set, ∀ j ∈ J_set, ∀ r ∈ R_set j,
        ((L + 1 : ℕ) : ℚ) * ((T_set k r).card : ℚ) ≤
          160 * ((T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j)) := by
      intro k hk j hj r hr
      have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hr_lo : 2 ^ j < r := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
      set X : ℕ := 4 * T ^ 2 / (k * r)
      by_cases hX : X < 2 ^ (L - n)
      · have hempty : T_set k r = ∅ := by
          dsimp [T_set]
          rw [Finset.filter_eq_empty_iff]
          intro t ht
          have := Finset.mem_Icc.mp ht
          omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
        positivity
      · have hX_ge : 2 ^ (L - n) ≤ X := by omega
        have hlogX : L - n ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) hX_ge
        have hL_le_logX : L + 1 ≤ 2 * (Nat.log 2 X + 1) := by omega
        have hT_sub : T_set k r ⊆ (Finset.Icc 1 X).filter Nat.Prime := by
          intro t ht
          have hmem := Finset.mem_filter.mp ht
          have hIcc := Finset.mem_Icc.mp hmem.1
          have h1 : 1 ≤ 2 ^ (L - n) := Nat.one_le_two_pow
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans h1 hIcc.1, hIcc.2⟩, hmem.2⟩
        have hnat : (L + 1) * (T_set k r).card ≤ 40 * X := by
          calc
            (L + 1) * (T_set k r).card
                ≤ (2 * (Nat.log 2 X + 1)) * ((Finset.Icc 1 X).filter Nat.Prime).card :=
              Nat.mul_le_mul hL_le_logX (Finset.card_le_card hT_sub)
            _ = 2 * ((Nat.log 2 X + 1) * ((Finset.Icc 1 X).filter Nat.Prime).card) := by ring
            _ ≤ 2 * (20 * X) := Nat.mul_le_mul_left 2 (chebyshev_upper X)
            _ = 40 * X := by ring
        have hq : ((L + 1 : ℕ) : ℚ) * ((T_set k r).card : ℚ) ≤ 40 * (X : ℚ) := by
          exact_mod_cast hnat
        have hX_q : (X : ℚ) ≤ (4 * (T : ℚ) ^ 2) / ((k : ℚ) * (r : ℚ)) := by
          dsimp [X]
          have hdiv := Nat.cast_div_le (m := 4 * T ^ 2) (n := k * r) (α := ℚ)
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hdiv
        have hden : (0 : ℚ) < (k : ℚ) * ((2 : ℚ) ^ j) := by positivity
        have hden_le : (k : ℚ) * ((2 : ℚ) ^ j) ≤ (k : ℚ) * (r : ℚ) := by
          have hr_q : ((2 : ℚ) ^ j) ≤ (r : ℚ) := by exact_mod_cast le_of_lt hr_lo
          exact mul_le_mul_of_nonneg_left hr_q (by positivity)
        have hdiv_le : (4 * (T : ℚ) ^ 2) / ((k : ℚ) * (r : ℚ)) ≤
            (4 * (T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j)) :=
          div_le_div_of_nonneg_left (by positivity) hden hden_le
        calc
          ((L + 1 : ℕ) : ℚ) * ((T_set k r).card : ℚ)
              ≤ 40 * (X : ℚ) := hq
          _ ≤ 40 * ((4 * (T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j))) := by
            linarith [hX_q.trans hdiv_le]
          _ = 160 * ((T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j)) := by ring
    have hR_bound : ∀ j ∈ J_set, ((L + 1 : ℕ) : ℚ) * ((R_set j).card : ℚ) ≤ 4 * ((2 : ℚ) ^ j) := by
      intro j hj
      have hj_lo : L - n - 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hL2j : L + 1 ≤ 2 * j := by omega
      have hnat : (L + 1) * (R_set j).card ≤ 4 * 2 ^ j := by
        calc
          (L + 1) * (R_set j).card
              ≤ (2 * j) * (R_set j).card := Nat.mul_le_mul_right _ hL2j
          _ = 2 * (j * (R_set j).card) := by ring
          _ ≤ 2 * 2 ^ (j + 1) := Nat.mul_le_mul_left 2 (dyadic_primes_bound j)
          _ = 4 * 2 ^ j := by rw [pow_succ]; ring
      exact_mod_cast hnat
    have hJ_card : J_set.card ≤ 4 * n := by
      dsimp [J_set]
      rw [Nat.card_Icc]
      omega
    have hK_sum : ∑ k ∈ K_set, (1 : ℚ) / (k : ℚ) ≤ (2 : ℚ) ^ m.primeFactors.card := by
      refine smooth_recip_sum_le m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) K_set ?_
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      exact ⟨(Finset.mem_Icc.mp hmem.1).1, hmem.2⟩
    have hmain_q :
        (((L + 1 : ℕ) : ℚ) ^ 2) * (S.card : ℚ) ≤
          ((2560 * 2 ^ m.primeFactors.card * n * T ^ 2 : ℕ) : ℚ) := by
      have hS_q : (S.card : ℚ) ≤
          ∑ k ∈ K_set, ∑ j ∈ J_set, ∑ r ∈ R_set j, ((T_set k r).card : ℚ) := by
        exact_mod_cast hS_card
      calc
        (((L + 1 : ℕ) : ℚ) ^ 2) * (S.card : ℚ)
            ≤ (((L + 1 : ℕ) : ℚ) ^ 2) *
                ∑ k ∈ K_set, ∑ j ∈ J_set, ∑ r ∈ R_set j, ((T_set k r).card : ℚ) :=
          mul_le_mul_of_nonneg_left hS_q (by positivity)
        _ = ∑ k ∈ K_set, ∑ j ∈ J_set,
              ((L + 1 : ℕ) : ℚ) *
                ∑ r ∈ R_set j, (((L + 1 : ℕ) : ℚ) * ((T_set k r).card : ℚ)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ k ∈ K_set, ∑ j ∈ J_set,
              ((L + 1 : ℕ) : ℚ) *
                ∑ _r ∈ R_set j, (160 * ((T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j))) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun r hr => hT_bound k hk j hj r hr
        _ = ∑ k ∈ K_set, ∑ j ∈ J_set,
              (((L + 1 : ℕ) : ℚ) * ((R_set j).card : ℚ)) *
                (160 * ((T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j))) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ ∑ k ∈ K_set, ∑ j ∈ J_set,
              (4 * ((2 : ℚ) ^ j)) *
                (160 * ((T : ℚ) ^ 2) / ((k : ℚ) * ((2 : ℚ) ^ j))) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_right (hR_bound j hj) (by positivity)
        _ = ∑ k ∈ K_set, ∑ _j ∈ J_set, (640 * ((T : ℚ) ^ 2) * ((1 : ℚ) / (k : ℚ))) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          have h2j_ne : ((2 : ℚ) ^ j) ≠ 0 := by positivity
          field_simp [h2j_ne]
          ring
        _ = (J_set.card : ℚ) * (640 * ((T : ℚ) ^ 2)) * (∑ k ∈ K_set, (1 : ℚ) / (k : ℚ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        _ ≤ ((4 * n : ℕ) : ℚ) * (640 * ((T : ℚ) ^ 2)) * ((2 : ℚ) ^ m.primeFactors.card) := by
          have hJ_q : (J_set.card : ℚ) ≤ ((4 * n : ℕ) : ℚ) := by exact_mod_cast hJ_card
          refine mul_le_mul ?_ hK_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hJ_q (by positivity)
        _ = ((2560 * 2 ^ m.primeFactors.card * n * T ^ 2 : ℕ) : ℚ) := by
          push_cast
          ring
    exact_mod_cast hmain_q
  · intro k r t hk_pos hk_supp hr ht hrt hTr hkrt
    have hk_mem : k ∈ K_set := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hk_pos, ?_⟩, ?_⟩
      · have hrt1 : 1 ≤ r * t := Nat.mul_pos hr.pos ht.pos
        have hk_le : k ≤ k * r * t := by
          calc
            k = k * 1 := (mul_one k).symm
            _ ≤ k * (r * t) := Nat.mul_le_mul_left k hrt1
            _ = k * r * t := (mul_assoc k r t).symm
        exact hk_le.trans hkrt
      · intro p hp
        have hp_info := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp_info.1, hk_supp p hp_info.1 hp_info.2.1, by omega⟩
    have hr_lo : 2 ^ (L - n) ≤ r := by
      have hmul : 2 ^ n * 2 ^ (L - n) = 2 ^ L := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hle : 2 ^ n * 2 ^ (L - n) ≤ 2 ^ n * r := by
        rw [hmul]
        exact h2L_le.trans hTr
      exact Nat.le_of_mul_le_mul_left hle (Nat.two_pow_pos n)
    have hr_hi : r < 2 ^ (L + 2) := by
      have hsq : r * r ≤ 4 * T ^ 2 := by
        calc
          r * r ≤ 1 * r * t := by
            rw [one_mul]
            exact Nat.mul_le_mul_left r hrt
          _ ≤ k * r * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right r hk_pos)
          _ ≤ 4 * T ^ 2 := hkrt
      have h2T : r ≤ 2 * T := by
        by_contra hgt
        push Not at hgt
        have h1 : (2 * T + 1) * (2 * T + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
        nlinarith
      have h4 : 2 * 2 ^ (L + 1) = 2 ^ (L + 2) := by ring
      omega
    have hr_ge2 : 2 ≤ r := hr.two_le
    set j : ℕ := Nat.log 2 (r - 1)
    have hj_mem : j ∈ J_set := by
      rw [Finset.mem_Icc]
      constructor
      · have hpow_le : 2 ^ (L - n - 1) ≤ r - 1 := by
          have h2 : 2 ^ (L - n) = 2 * 2 ^ (L - n - 1) := by
            conv_lhs => rw [show L - n = (L - n - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          have hpos : 0 < 2 ^ (L - n - 1) := Nat.two_pow_pos _
          omega
        exact Nat.le_log_of_pow_le (by decide : 1 < 2) hpow_le
      · have hlt : j < L + 2 :=
          Nat.log_lt_of_lt_pow (by omega) (by omega : r - 1 < 2 ^ (L + 2))
        omega
    have hr_mem : r ∈ R_set j := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, hr⟩
      · have hlo : 2 ^ j ≤ r - 1 := Nat.pow_log_le_self 2 (by omega : r - 1 ≠ 0)
        omega
      · have hhi : r - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r - 1)
        omega
    have ht_mem : t ∈ T_set k r := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hr_lo.trans hrt, ?_⟩, ht⟩
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hk_pos hr.pos)).mpr (by simpa [mul_comm] using hkrt)
    rw [Finset.mem_biUnion]
    refine ⟨k, hk_mem, Finset.mem_biUnion.mpr ⟨j, hj_mem, Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩⟩⟩
    exact Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩

end OMA.P_oeis_a387231_c2_R3_H2

theorem OMA.solution : OMA.R_oeis_a387231_c2_R3.H2 :=
  OMA.P_oeis_a387231_c2_R3_H2.main_proof
