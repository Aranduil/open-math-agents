import OMAStatements.S_mo_59432_c2

namespace OMA.P_mo_59432_c2

open Pointwise Filter Topology OMA.S_mo_59432_c2

/-! ### Part 1: Elementary parent bounds `2|A| - 1 ≤ |A + A| ≤ |A|(|A| + 1)/2` -/

private lemma parent_bounds (A : Finset ℤ) (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  constructor
  · let a0 := A.min' hA
    let am := A.max' hA
    let S1 : Finset ℤ := A.image (a0 + ·)
    let S2 : Finset ℤ := (A.erase a0).image (· + am)
    have hsub1 : S1 ⊆ A + A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact Finset.add_mem_add (Finset.min'_mem A hA) hb
    have hsub2 : S2 ⊆ A + A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.add_mem_add (Finset.mem_of_mem_erase ha) (Finset.max'_mem A hA)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a, ha, heq⟩
      have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
      have hgt : a0 < a := lt_of_le_of_ne (Finset.min'_le A a (Finset.mem_of_mem_erase ha)) hne.symm
      have hle : b ≤ am := Finset.le_max' A b hb
      omega
    have h1 : S1.card = A.card := Finset.card_image_of_injective A (add_right_injective a0)
    have h2 : S2.card = A.card - 1 := by
      rw [Finset.card_image_of_injective _ (add_left_injective am),
        Finset.card_erase_of_mem (Finset.min'_mem A hA)]
    have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj, h1, h2] at hle
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr hA
    omega
  · let U := (A ×ˢ A).filter fun p => p.1 ≤ p.2
    let L := (A ×ˢ A).filter fun p => p.2 < p.1
    have hpart : U.card + L.card = A.card * A.card := by
      have h1 : U ∪ L = A ×ˢ A := by
        ext ⟨a, b⟩; simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt a b with h1 | h1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h1⟩
      have h2 : Disjoint U L := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ hU hL
        simp only [U, L, Finset.mem_filter] at hU hL; omega
      rw [← Finset.card_union_of_disjoint h2, h1, Finset.card_product]
    let D := A.image fun a => (a, a)
    have hDsub : D ⊆ U := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      simp [U, ha]
    have hUD_le : (U \ D).card ≤ L.card := by
      refine Finset.card_le_card_of_injOn Prod.swap (fun ⟨a, b⟩ h => ?_) (fun _ _ _ _ heq => Prod.swap_injective heq)
      simp only [L, U, D, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.swap] at h ⊢
      have hne : a ≠ b := by
        intro hab; subst hab; exact h.2 ⟨a, h.1.1.1, rfl⟩
      exact ⟨⟨h.1.1.2, h.1.1.1⟩, lt_of_le_of_ne h.1.2 hne⟩
    have hDcard : D.card = A.card := Finset.card_image_of_injective A fun _ _ h => congrArg Prod.fst h
    have hUbound : 2 * U.card ≤ A.card * (A.card + 1) := by
      have hsdiff : (U \ D).card = U.card - D.card := Finset.card_sdiff_of_subset hDsub
      have hle : D.card ≤ U.card := Finset.card_le_card hDsub
      have hsub : U.card ≤ L.card + A.card := by omega
      nlinarith
    have hsum_le : (A + A).card ≤ U.card := by
      have hsub : A + A ⊆ U.image fun p => p.1 + p.2 := by
        intro s hs
        rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
        rcases le_total a b with h | h
        · exact Finset.mem_image.mpr ⟨(a, b), by simp [U, ha, hb, h], rfl⟩
        · exact Finset.mem_image.mpr ⟨(b, a), by simp [U, ha, hb, h], add_comm b a⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega

/-! ### Part 2: Divisor bound `d(m) ≤ C_ε * m^ε` -/

private lemma nat_succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    push_cast [pow_succ] at ih ⊢
    linarith

private lemma divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((m.divisors.card : ℕ) : ℝ) ≤ C * (m : ℝ) ^ ε := by
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  let r : ℝ := (2 : ℝ) ^ ε - 1
  have hr : 0 < r := sub_pos.mpr h2gt
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  let K : ℝ := 1 + 1 / r
  have hK_pos : 0 < K := by positivity
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [show (0 : ℝ) < 1 / r by positivity]
  have hsmall : ∀ e : ℕ, (e + 1 : ℝ) / ((2 : ℝ) ^ ε) ^ e ≤ K := by
    intro e
    have hbern : 1 + (e : ℝ) * r ≤ (1 + r) ^ e := by
      exact one_add_mul_le_pow (by linarith) e
    have h2e : (1 + r) ^ e = ((2 : ℝ) ^ ε) ^ e := by dsimp [r]; ring
    rw [h2e] at hbern
    have hden : 0 < ((2 : ℝ) ^ ε) ^ e := by positivity
    rw [div_le_iff₀ hden]
    have h1 : (e + 1 : ℝ) ≤ K * (1 + (e : ℝ) * r) := by
      dsimp [K]
      have hmul : (1 + 1 / r) * (1 + (e : ℝ) * r) = 1 + 1 / r + (e : ℝ) * (r + 1) := by
        field_simp [ne_of_gt hr]
      rw [hmul]
      nlinarith [show (0 : ℝ) ≤ (e : ℝ) by positivity, show (0 : ℝ) < 1 / r by positivity]
    nlinarith
  refine ⟨K ^ (B + 1), by positivity, fun m hm => ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hcard : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Nat.card_divisors hm0
  have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  have hm_rpow : (m : ℝ) ^ ε = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ ε) ^ m.factorization p := by
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (m.factorization p),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)),
      mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)),
      Real.rpow_natCast]
  have hfactor : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ε) ^ m.factorization p ≤
        if p ≤ B then K else 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    split_ifs with hle
    · have hpow_le : ((2 : ℝ) ^ ε) ^ m.factorization p ≤ ((p : ℝ) ^ ε) ^ m.factorization p :=
        pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (le_of_lt hε)) _
      have hdiv_le : ((m.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ε) ^ m.factorization p ≤
          ((m.factorization p + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ε) ^ m.factorization p :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have hcast : ((m.factorization p + 1 : ℕ) : ℝ) = (m.factorization p : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hdiv_le ⊢
      exact hdiv_le.trans (hsmall _)
    · have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hlt : B < p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_of_lt hlt)
      have hp_eps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_ge (le_of_lt hε)
      have hden : 0 < ((p : ℝ) ^ ε) ^ m.factorization p := by positivity
      rw [div_le_one hden]
      have hcast : ((m.factorization p + 1 : ℕ) : ℝ) = (m.factorization p : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact (nat_succ_le_two_pow _).trans (pow_le_pow_left₀ (by norm_num) hp_eps _)
  have hprod_le :
      ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) ^ ε ≤ K ^ (B + 1) := by
    rw [hcard, hm_rpow, Nat.cast_prod, ← Finset.prod_div_distrib]
    calc ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ε) ^ m.factorization p
        ≤ ∏ p ∈ m.primeFactors, (if p ≤ B then K else 1) :=
          Finset.prod_le_prod (fun p _ => by positivity) hfactor
      _ = K ^ (m.primeFactors.filter (· ≤ B)).card := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      _ ≤ K ^ (B + 1) := by
          apply pow_le_pow_right₀ hK_ge1
          have hsub : m.primeFactors.filter (· ≤ B) ⊆ Finset.range (B + 1) := fun p hp => by
            rw [Finset.mem_range]
            have := (Finset.mem_filter.mp hp).2; omega
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ ε := by positivity
  rwa [div_le_iff₀ hm_pos] at hprod_le

/-! ### Part 3: Cases `p = 0` and `p = 1` -/

private lemma powSet_zero_card (n : ℕ) (hn : 1 ≤ n) : (powSet 0 n + powSet 0 n).card = 1 := by
  have h1 : powSet 0 n = {1} := by
    ext x; simp only [powSet, Finset.mem_image, Finset.mem_Icc, pow_zero, Nat.cast_one,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, _, hx⟩ => hx.symm, fun hx => ⟨1, ⟨le_rfl, hn⟩, hx.symm⟩⟩
  rw [h1]; simp

private lemma powSet_one_card (n : ℕ) (hn : 1 ≤ n) : (powSet 1 n + powSet 1 n).card = 2 * n - 1 := by
  have h1 : powSet 1 n + powSet 1 n = (Finset.Icc 2 (2 * n)).image (Nat.cast : ℕ → ℤ) := by
    ext x
    simp only [Finset.mem_add, powSet, Finset.mem_image, Finset.mem_Icc, pow_one]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨by omega, by omega⟩, by push_cast; rfl⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases hle : s ≤ n + 1
      · exact ⟨1, ⟨1, ⟨le_rfl, hn⟩, rfl⟩, (s - 1 : ℕ), ⟨s - 1, ⟨by omega, by omega⟩, rfl⟩, by
          omega⟩
      · exact ⟨(n : ℤ), ⟨n, ⟨hn, le_rfl⟩, rfl⟩, (s - n : ℕ), ⟨s - n, ⟨by omega, by omega⟩, rfl⟩, by
          omega⟩
  rw [h1, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
  omega

private lemma tendsto_log_const_div_log :
    Tendsto (fun n : ℕ => Real.log (1 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) := by
  simp

private lemma tendsto_ge_one :
    Tendsto (fun n : ℕ => Real.log ((powSet 1 n + powSet 1 n).card : ℝ) / Real.log (n : ℝ))
      atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hhi : Tendsto (fun n : ℕ => 1 + Real.log 2 / Real.log (n : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [powSet_one_card n (by omega)]
    rw [one_le_div hln]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ 2 * n - 1))
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [powSet_one_card n (by omega)]
    have hle : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * n - 1 ≤ 2 * n)
    have h1 : Real.log ((2 * n - 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
      calc Real.log ((2 * n - 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * n - 1)) hle
        _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (by positivity)
    have hdiv : (1 + Real.log 2 / Real.log (n : ℝ)) * Real.log (n : ℝ) = Real.log 2 + Real.log (n : ℝ) := by
      field_simp [ne_of_gt hln]; ring
    exact (div_le_iff₀ hln).mpr (by linarith [h1, hdiv])

/-! ### Part 4: Energy bounds and `ge_p = 2` for all `p ≥ 2` -/

private def energy (p n : ℕ) : ℕ :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)).filter
    fun q => q.1.1 ^ p + q.1.2 ^ p = q.2.1 ^ p + q.2.2 ^ p).card

private lemma energy_bound_even (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (energy (2 * k) n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) + (2 * k : ℕ) * δ) := by
  let p := 2 * k
  obtain ⟨Cd, hCd_pos, hCd⟩ := divisor_bound δ hδ
  refine ⟨1 + 2 * Cd, by positivity, fun n hn => ?_⟩
  let I := Finset.Icc 1 n
  let Q := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q => q.1.1 ^ p + q.1.2 ^ p = q.2.1 ^ p + q.2.2 ^ p
  let Qeq := Q.filter fun q => q.1.1 = q.2.1
  let Qgt := Q.filter fun q => q.2.1 < q.1.1
  let Qlt := Q.filter fun q => q.1.1 < q.2.1
  have hQle : Q.card ≤ Qeq.card + Qgt.card + Qlt.card := by
    have hsub : Q ⊆ Qeq ∪ Qgt ∪ Qlt := by
      intro q hq
      simp only [Qeq, Qgt, Qlt, Finset.mem_union, Finset.mem_filter]
      rcases lt_trichotomy q.1.1 q.2.1 with h | h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hQeq : Qeq.card ≤ n * n := by
    have hinj : Set.InjOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.1.2)) Qeq := by
      intro q1 h1 q2 h2 heq
      simp only [Qeq, Q, Finset.mem_coe, Finset.mem_filter] at h1 h2
      have ha : q1.1.1 = q2.1.1 := congrArg Prod.fst heq
      have hb : q1.1.2 = q2.1.2 := congrArg Prod.snd heq
      have hc : q1.2.1 = q2.2.1 := by omega
      have hd_pow : q1.2.2 ^ p = q2.2.2 ^ p := by
        have e1 := h1.1.2; have e2 := h2.1.2; rw [ha, hb, hc] at e1; omega
      have hd : q1.2.2 = q2.2.2 := Nat.pow_left_injective (by omega : p ≠ 0) hd_pow
      exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
    have hmaps : ∀ q ∈ Qeq, (q.1.1, q.1.2) ∈ I ×ˢ I := by
      intro q hq; simp only [Qeq, Q, Finset.mem_filter, Finset.mem_product] at hq
      exact Finset.mem_product.mpr ⟨hq.1.1.1.1, hq.1.1.1.2⟩
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa [I, Nat.card_Icc] using this
  have hsym : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq; simp only [Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.2.1, hq.1.1.2.2⟩, ⟨hq.1.1.1.1, hq.1.1.1.2⟩⟩, hq.1.2.symm⟩, hq.2⟩
    · intro q1 _ q2 _ heq; exact Prod.swap_injective heq
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.2.1, hq.1.1.2.2⟩, ⟨hq.1.1.1.1, hq.1.1.1.2⟩⟩, hq.1.2.symm⟩, hq.2⟩
  let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun q => ((q.1.1, q.2.1), q.2.2 ^ k - q.1.2 ^ k)
  let T : Finset ((ℕ × ℕ) × ℕ) := (I ×ˢ I).biUnion fun ac =>
    (ac.1 ^ p - ac.2 ^ p).divisors.image fun u => (ac, u)
  have hQgt_sub : Qgt.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro q hq
      simp only [Qgt, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      have hKpos : 0 < q.1.1 ^ p - q.2.1 ^ p := by
        have := Nat.pow_lt_pow_left hq.2 (by omega : p ≠ 0); omega
      have hfac : (q.2.2 ^ k - q.1.2 ^ k) * (q.2.2 ^ k + q.1.2 ^ k) = q.1.1 ^ p - q.2.1 ^ p := by
        have hp1 : q.1.1 ^ p = (q.1.1 ^ k) ^ 2 := by dsimp [p]; rw [← pow_mul, mul_comm]
        have hp2 : q.2.1 ^ p = (q.2.1 ^ k) ^ 2 := by dsimp [p]; rw [← pow_mul, mul_comm]
        have hp3 : q.1.2 ^ p = (q.1.2 ^ k) ^ 2 := by dsimp [p]; rw [← pow_mul, mul_comm]
        have hp4 : q.2.2 ^ p = (q.2.2 ^ k) ^ 2 := by dsimp [p]; rw [← pow_mul, mul_comm]
        have hlt_bd : q.1.2 ^ k < q.2.2 ^ k := by
          by_contra hge; push Not at hge
          have h1 := Nat.pow_le_pow_left hge 2
          have h2 := Nat.pow_lt_pow_left hq.2 (by omega : p ≠ 0)
          omega
        have hdiff : q.2.2 ^ p - q.1.2 ^ p = q.1.1 ^ p - q.2.1 ^ p := by omega
        rw [← hdiff, hp3, hp4]
        zify [le_of_lt hlt_bd, Nat.pow_le_pow_left (le_of_lt hlt_bd) 2]
        ring
      have hdvd : q.2.2 ^ k - q.1.2 ^ k ∈ (q.1.1 ^ p - q.2.1 ^ p).divisors :=
        Nat.mem_divisors.mpr ⟨⟨_, hfac.symm⟩, by omega⟩
      simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      exact ⟨(q.1.1, q.2.1), ⟨hq.1.1.1.1, hq.1.1.2.1⟩, q.2.2 ^ k - q.1.2 ^ k, hdvd, rfl⟩
    · intro q1 h1 q2 h2 heq
      simp only [Qgt, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
      have ha : q1.1.1 = q2.1.1 := congrArg (fun x => x.1.1) heq
      have hc : q1.2.1 = q2.2.1 := congrArg (fun x => x.1.2) heq
      have hu : q1.2.2 ^ k - q1.1.2 ^ k = q2.2.2 ^ k - q2.1.2 ^ k := congrArg Prod.snd heq
      have hfac_of : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q.2.1 < q.1.1 →
          q.1.1 ^ p + q.1.2 ^ p = q.2.1 ^ p + q.2.2 ^ p →
          q.1.2 ^ k < q.2.2 ^ k ∧
          (q.2.2 ^ k - q.1.2 ^ k) * (q.2.2 ^ k + q.1.2 ^ k) = q.1.1 ^ p - q.2.1 ^ p := by
        intro q hlt hsum
        have hp3 : q.1.2 ^ p = (q.1.2 ^ k) ^ 2 := by dsimp [p]; rw [← pow_mul, mul_comm]
        have hp4 : q.2.2 ^ p = (q.2.2 ^ k) ^ 2 := by dsimp [p]; rw [← pow_mul, mul_comm]
        have hlt_bd : q.1.2 ^ k < q.2.2 ^ k := by
          by_contra hge; push Not at hge
          have := Nat.pow_le_pow_left hge 2
          have := Nat.pow_lt_pow_left hlt (by omega : p ≠ 0)
          omega
        refine ⟨hlt_bd, ?_⟩
        have hdiff : q.2.2 ^ p - q.1.2 ^ p = q.1.1 ^ p - q.2.1 ^ p := by omega
        rw [← hdiff, hp3, hp4]
        zify [le_of_lt hlt_bd, Nat.pow_le_pow_left (le_of_lt hlt_bd) 2]
        ring
      obtain ⟨hlt1, hf1⟩ := hfac_of q1 h1.2 h1.1.2
      obtain ⟨hlt2, hf2⟩ := hfac_of q2 h2.2 h2.1.2
      have hupos : 0 < q1.2.2 ^ k - q1.1.2 ^ k := by omega
      have hv : q1.2.2 ^ k + q1.1.2 ^ k = q2.2.2 ^ k + q2.1.2 ^ k := by
        apply Nat.eq_of_mul_eq_mul_left hupos
        rw [hf1, ha, hc, ← hf2, hu]
      have hb_pow : q1.1.2 ^ k = q2.1.2 ^ k := by omega
      have hd_pow : q1.2.2 ^ k = q2.2.2 ^ k := by omega
      have hb : q1.1.2 = q2.1.2 := Nat.pow_left_injective (by omega : k ≠ 0) hb_pow
      have hd : q1.2.2 = q2.2.2 := Nat.pow_left_injective (by omega : k ≠ 0) hd_pow
      exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
  have hT_le : (T.card : ℝ) ≤ (n : ℝ) ^ 2 * (Cd * (n : ℝ) ^ ((p : ℝ) * δ)) := by
    have h1 : T.card ≤ ∑ ac ∈ I ×ˢ I, (ac.1 ^ p - ac.2 ^ p).divisors.card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    calc (T.card : ℝ)
        ≤ ∑ ac ∈ I ×ˢ I, ((ac.1 ^ p - ac.2 ^ p).divisors.card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _ac ∈ I ×ˢ I, Cd * (n : ℝ) ^ ((p : ℝ) * δ) := by
          refine Finset.sum_le_sum fun ac hac => ?_
          simp only [I, Finset.mem_product, Finset.mem_Icc] at hac
          by_cases h0 : ac.1 ^ p - ac.2 ^ p = 0
          · rw [h0]; simp; exact mul_nonneg (le_of_lt hCd_pos) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          · have hpos : 1 ≤ ac.1 ^ p - ac.2 ^ p := by omega
            have hle : ((ac.1 ^ p - ac.2 ^ p : ℕ) : ℝ) ≤ (n : ℝ) ^ p := by
              have hnat : ac.1 ^ p - ac.2 ^ p ≤ n ^ p := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hac.1.2 p)
              exact_mod_cast hnat
            calc ((ac.1 ^ p - ac.2 ^ p).divisors.card : ℝ)
                ≤ Cd * ((ac.1 ^ p - ac.2 ^ p : ℕ) : ℝ) ^ δ := hCd _ hpos
              _ ≤ Cd * ((n : ℝ) ^ p) ^ δ :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (le_of_lt hδ)) (le_of_lt hCd_pos)
              _ = Cd * (n : ℝ) ^ ((p : ℝ) * δ) := by
                  rw [← Real.rpow_natCast (n : ℝ) p, ← Real.rpow_mul (by positivity)]
      _ = (n : ℝ) ^ 2 * (Cd * (n : ℝ) ^ ((p : ℝ) * δ)) := by
          rw [Finset.sum_const, Finset.card_product, show I.card = n by simp [I, Nat.card_Icc]]
          simp [sq]
  have hpow_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num; positivity)
  have hpow_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ ((p : ℝ) * δ) = (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
  have heq_cast : (energy p n : ℝ) ≤ (Qeq.card : ℝ) + 2 * (Qgt.card : ℝ) := by
    have : energy p n ≤ Qeq.card + 2 * Qgt.card := by
      change Q.card ≤ _; rw [hsym] at hQle; omega
    exact_mod_cast this
  calc (energy p n : ℝ)
      ≤ (Qeq.card : ℝ) + 2 * (T.card : ℝ) := by
        linarith [show (Qgt.card : ℝ) ≤ (T.card : ℝ) by exact_mod_cast hQgt_sub]
    _ ≤ (n : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * (Cd * (n : ℝ) ^ ((p : ℝ) * δ))) := by
        linarith [show (Qeq.card : ℝ) ≤ (n : ℝ) ^ 2 by rw [sq]; exact_mod_cast hQeq, hT_le]
    _ = (n : ℝ) ^ 2 + 2 * Cd * (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by
        rw [← hpow_eq]; ring
    _ ≤ (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) + 2 * Cd * (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by linarith
    _ = (1 + 2 * Cd) * (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by ring

private lemma energy_bound_odd (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (energy p n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := divisor_bound δ hδ
  refine ⟨2 * Cd * (2 : ℝ) ^ δ, by positivity, fun n hn => ?_⟩
  let I := Finset.Icc 1 n
  let Q := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q => q.1.1 ^ p + q.1.2 ^ p = q.2.1 ^ p + q.2.2 ^ p
  let Qle := Q.filter fun q => q.2.1 ≤ q.2.2
  let Qgt := Q.filter fun q => q.2.2 < q.2.1
  have hQle : Q.card ≤ Qle.card + Qgt.card := by
    have hsub : Q ⊆ Qle ∪ Qgt := by
      intro q hq; simp only [Qle, Qgt, Finset.mem_union, Finset.mem_filter]
      rcases le_or_gt q.2.1 q.2.2 with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hswap : Qgt.card ≤ Qle.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.1, (q.2.2, q.2.1))) ?_ ?_
    · intro q hq; simp only [Qgt, Qle, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.1.1, hq.1.1.1.2⟩, ⟨hq.1.1.2.2, hq.1.1.2.1⟩⟩, by omega⟩, le_of_lt hq.2⟩
    · intro q1 _ q2 _ heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨h1, h23⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact Prod.ext h1 (Prod.ext h3 h2)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun q => (q.1, q.2.1 + q.2.2)
  let T : Finset ((ℕ × ℕ) × ℕ) := (I ×ˢ I).biUnion fun ab =>
    (ab.1 ^ p + ab.2 ^ p).divisors.image fun s => (ab, s)
  have hQle_sub : Qle.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro q hq
      simp only [Qle, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hq
      have hdvd : q.2.1 + q.2.2 ∣ q.1.1 ^ p + q.1.2 ^ p := by
        rw [hq.1.2]; exact hodd.nat_add_dvd_pow_add_pow q.2.1 q.2.2
      have hpos : q.1.1 ^ p + q.1.2 ^ p ≠ 0 := by
        have := Nat.one_le_pow p q.1.1 (by omega); omega
      simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, I,
        Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨q.1, ⟨hq.1.1.1.1, hq.1.1.1.2⟩, q.2.1 + q.2.2, ⟨hdvd, hpos⟩, rfl⟩
    · intro q1 h1 q2 h2 heq
      simp only [Qle, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
      have h1_eq : q1.1 = q2.1 := congrArg (fun x : (ℕ × ℕ) × ℕ => x.1) heq
      have hs : q1.2.1 + q1.2.2 = q2.2.1 + q2.2.2 := congrArg Prod.snd heq
      have hp_eq : q1.2.1 ^ p + q1.2.2 ^ p = q2.2.1 ^ p + q2.2.2 ^ p := by
        rw [← h1.1.2, h1_eq, h2.1.2]
      have hsc : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
        strictConvexOn_pow (by omega : 2 ≤ p)
      have hcd : q1.2.1 = q2.2.1 := by
        by_contra hne
        have hlt_pair : ∀ (x₁ y₁ x₂ y₂ : ℕ), x₁ ≤ y₁ → x₂ ≤ y₂ → x₁ < x₂ →
            x₁ + y₁ = x₂ + y₂ → x₁ ^ p + y₁ ^ p ≠ x₂ ^ p + y₂ ^ p := by
          intro x₁ y₁ x₂ y₂ _ hle2 hlt hsum heqp
          have hlt2 : x₂ < y₁ := by omega
          have hspan : (0 : ℝ) < (y₁ : ℝ) - (x₁ : ℝ) := by
            have : x₁ < y₁ := by omega
            exact_mod_cast (by omega : 0 < y₁ - x₁)
          let t : ℝ := ((x₂ : ℝ) - (x₁ : ℝ)) / ((y₁ : ℝ) - (x₁ : ℝ))
          have ht0 : 0 < t := div_pos (sub_pos.mpr (by exact_mod_cast (by omega : x₁ < x₂))) hspan
          have ht1 : 0 < 1 - t := by
            dsimp [t]; rw [sub_pos, div_lt_one hspan]
            have : (x₂ : ℝ) < (y₁ : ℝ) := by exact_mod_cast hlt2
            linarith
          have hcomb1 : (1 - t) * (x₁ : ℝ) + t * (y₁ : ℝ) = (x₂ : ℝ) := by
            dsimp [t]; field_simp [ne_of_gt hspan]; ring
          have hcomb2 : t * (x₁ : ℝ) + (1 - t) * (y₁ : ℝ) = (y₂ : ℝ) := by
            have hsr : (x₁ : ℝ) + (y₁ : ℝ) = (x₂ : ℝ) + (y₂ : ℝ) := by exact_mod_cast hsum
            linarith [hcomb1, hsr]
          have hc1 : ((x₂ : ℝ)) ^ p < (1 - t) * (x₁ : ℝ) ^ p + t * (y₁ : ℝ) ^ p := by
            rw [← hcomb1]
            exact hsc.2 (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr (Nat.cast_nonneg _))
              (by exact_mod_cast ne_of_lt (by omega : x₁ < y₁)) ht1 ht0 (by ring)
          have hc2 : ((y₂ : ℝ)) ^ p < t * (x₁ : ℝ) ^ p + (1 - t) * (y₁ : ℝ) ^ p := by
            rw [← hcomb2]
            exact hsc.2 (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr (Nat.cast_nonneg _))
              (by exact_mod_cast ne_of_lt (by omega : x₁ < y₁)) ht0 ht1 (by ring)
          have heqr : (x₁ : ℝ) ^ p + (y₁ : ℝ) ^ p = (x₂ : ℝ) ^ p + (y₂ : ℝ) ^ p := by exact_mod_cast heqp
          linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_pair _ _ _ _ h1.2 h2.2 hlt hs hp_eq
        · exact hlt_pair _ _ _ _ h2.2 h1.2 hgt hs.symm hp_eq.symm
      exact Prod.ext h1_eq (Prod.ext hcd (by omega))
  have hT_le : (T.card : ℝ) ≤ (n : ℝ) ^ 2 * (Cd * (2 : ℝ) ^ δ * (n : ℝ) ^ ((p : ℝ) * δ)) := by
    have h1 : T.card ≤ ∑ ab ∈ I ×ˢ I, (ab.1 ^ p + ab.2 ^ p).divisors.card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    calc (T.card : ℝ)
        ≤ ∑ ab ∈ I ×ˢ I, ((ab.1 ^ p + ab.2 ^ p).divisors.card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _ab ∈ I ×ˢ I, Cd * (2 : ℝ) ^ δ * (n : ℝ) ^ ((p : ℝ) * δ) := by
          refine Finset.sum_le_sum fun ab hab => ?_
          simp only [I, Finset.mem_product, Finset.mem_Icc] at hab
          have hpos : 1 ≤ ab.1 ^ p + ab.2 ^ p := by
            have := Nat.one_le_pow p ab.1 (by omega); omega
          have hle : ((ab.1 ^ p + ab.2 ^ p : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ p := by
            have h1' : ab.1 ^ p ≤ n ^ p := Nat.pow_le_pow_left hab.1.2 p
            have h2' : ab.2 ^ p ≤ n ^ p := Nat.pow_le_pow_left hab.2.2 p
            have : ab.1 ^ p + ab.2 ^ p ≤ 2 * n ^ p := by omega
            exact_mod_cast this
          calc ((ab.1 ^ p + ab.2 ^ p).divisors.card : ℝ)
              ≤ Cd * ((ab.1 ^ p + ab.2 ^ p : ℕ) : ℝ) ^ δ := hCd _ hpos
            _ ≤ Cd * (2 * (n : ℝ) ^ p) ^ δ :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (le_of_lt hδ)) (le_of_lt hCd_pos)
            _ = Cd * (2 : ℝ) ^ δ * (n : ℝ) ^ ((p : ℝ) * δ) := by
                rw [Real.mul_rpow (by norm_num) (by positivity),
                  ← Real.rpow_natCast (n : ℝ) p, ← Real.rpow_mul (by positivity), mul_assoc]
      _ = (n : ℝ) ^ 2 * (Cd * (2 : ℝ) ^ δ * (n : ℝ) ^ ((p : ℝ) * δ)) := by
          rw [Finset.sum_const, Finset.card_product, show I.card = n by simp [I, Nat.card_Icc]]
          simp [sq]
  have hpow_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ ((p : ℝ) * δ) = (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
  have hcard_le : (energy p n : ℝ) ≤ 2 * (T.card : ℝ) := by
    have : energy p n ≤ 2 * T.card := by change Q.card ≤ _; omega
    exact_mod_cast this
  calc (energy p n : ℝ)
      ≤ 2 * ((n : ℝ) ^ 2 * (Cd * (2 : ℝ) ^ δ * (n : ℝ) ^ ((p : ℝ) * δ))) := by linarith
    _ = 2 * Cd * (2 : ℝ) ^ δ * (n : ℝ) ^ ((2 : ℝ) + (p : ℝ) * δ) := by rw [← hpow_eq]; ring

private lemma cauchy_schwarz_sumset (p n : ℕ) (_hp : 1 ≤ p) :
    ((n : ℝ) ^ 4) ≤ ((powSet p n + powSet p n).card : ℝ) * (energy p n : ℝ) := by
  let I := Finset.Icc 1 n
  let S := powSet p n + powSet p n
  let r : ℤ → ℕ := fun m => ((I ×ˢ I).filter fun ab => ((ab.1 ^ p + ab.2 ^ p : ℕ) : ℤ) = m).card
  have hsum_r : ∑ m ∈ S, r m = n * n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun ab : ℕ × ℕ => ((ab.1 ^ p + ab.2 ^ p : ℕ) : ℤ))
      (s := I ×ˢ I) (t := S) fun ab hab => by
        simp only [I, S, powSet, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hab ⊢
        exact Finset.mem_add.mpr
          ⟨_, Finset.mem_image.mpr ⟨ab.1, Finset.mem_Icc.mpr hab.1, rfl⟩,
           _, Finset.mem_image.mpr ⟨ab.2, Finset.mem_Icc.mpr hab.2, rfl⟩, by push_cast; rfl⟩
    rw [Finset.card_product, show I.card = n by simp [I, Nat.card_Icc]] at h1
    exact h1.symm
  have hsum_sq : ∑ m ∈ S, r m ^ 2 = energy p n := by
    unfold energy
    let Q := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun q => q.1.1 ^ p + q.1.2 ^ p = q.2.1 ^ p + q.2.2 ^ p
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => ((q.1.1 ^ p + q.1.2 ^ p : ℕ) : ℤ))
      (s := Q) (t := S) fun q hq => by
        simp only [Q, I, S, powSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
        exact Finset.mem_add.mpr
          ⟨_, Finset.mem_image.mpr ⟨q.1.1, Finset.mem_Icc.mpr hq.1.1.1, rfl⟩,
           _, Finset.mem_image.mpr ⟨q.1.2, Finset.mem_Icc.mpr hq.1.1.2, rfl⟩, by push_cast; rfl⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    let Fm := (I ×ˢ I).filter fun ab => ((ab.1 ^ p + ab.2 ^ p : ℕ) : ℤ) = m
    change Fm.card ^ 2 = _
    rw [sq, ← Finset.card_product]
    congr 1; ext ⟨ab1, ab2⟩
    simp only [Fm, Q, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, by exact_mod_cast (hm1.trans hm2.symm)⟩, hm1⟩
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hm1⟩
      exact ⟨⟨h1, hm1⟩, ⟨h2, by rw [← hm1]; exact_mod_cast heq.symm⟩⟩
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun m => (r m : ℝ))
  have hlhs : (∑ m ∈ S, (r m : ℝ)) ^ 2 = (n : ℝ) ^ 4 := by
    have : (∑ m ∈ S, (r m : ℝ)) = (n : ℝ) * (n : ℝ) := by exact_mod_cast hsum_r
    rw [this]; ring
  have hrhs : ∑ m ∈ S, (r m : ℝ) ^ 2 = (energy p n : ℝ) := by exact_mod_cast hsum_sq
  rw [hlhs, hrhs] at hcs
  exact hcs

private lemma ge_p_result (p : ℕ) (hp : 2 ≤ p) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ (2 - ε) ≤ ((powSet p n + powSet p n).card : ℝ)) ∧
    Tendsto (fun n : ℕ => Real.log ((powSet p n + powSet p n).card : ℝ) / Real.log (n : ℝ))
      atTop (nhds 2) := by
  have hquant : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ (2 - ε) ≤ ((powSet p n + powSet p n).card : ℝ) := by
    intro ε hε
    let δ := ε / (p : ℝ)
    have hδ : 0 < δ := div_pos hε (by exact_mod_cast (by omega : 0 < p))
    have hpδ : (p : ℝ) * δ = ε := mul_div_cancel₀ ε (by exact_mod_cast (by omega : p ≠ 0))
    have hE : ∃ Ce : ℝ, 0 < Ce ∧ ∀ n : ℕ, 1 ≤ n →
        (energy p n : ℝ) ≤ Ce * (n : ℝ) ^ ((2 : ℝ) + ε) := by
      rcases Nat.even_or_odd p with ⟨k, hk⟩ | hodd
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨Ce, hCe_pos, hCe⟩ := energy_bound_even k hk1 δ hδ
        refine ⟨Ce, hCe_pos, fun n hn => ?_⟩
        have hpeq : p = 2 * k := by omega
        rw [hpeq]
        simpa [← hpeq, hpδ] using hCe n hn
      · obtain ⟨Ce, hCe_pos, hCe⟩ := energy_bound_odd p (by rcases hodd with ⟨m, hm⟩; omega) hodd δ hδ
        exact ⟨Ce, hCe_pos, fun n hn => by simpa [hpδ] using hCe n hn⟩
    obtain ⟨Ce, hCe_pos, hCe⟩ := hE
    refine ⟨1 / Ce, by positivity, fun n hn => ?_⟩
    have hcs := cauchy_schwarz_sumset p n (by omega)
    have hEb := hCe n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hprod_le : (n : ℝ) ^ 4 ≤ ((powSet p n + powSet p n).card : ℝ) * (Ce * (n : ℝ) ^ ((2 : ℝ) + ε)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hEb (by positivity))
    have hden_pos : 0 < Ce * (n : ℝ) ^ ((2 : ℝ) + ε) := by positivity
    have hdiv : (n : ℝ) ^ 4 / (Ce * (n : ℝ) ^ ((2 : ℝ) + ε)) ≤ ((powSet p n + powSet p n).card : ℝ) :=
      (div_le_iff₀ hden_pos).mpr hprod_le
    have hrew : (1 / Ce) * (n : ℝ) ^ (2 - ε) = (n : ℝ) ^ 4 / (Ce * (n : ℝ) ^ ((2 : ℝ) + ε)) := by
      rw [← Real.rpow_natCast (n : ℝ) 4]
      rw [show (1 / Ce) * (n : ℝ) ^ (2 - ε) = (n : ℝ) ^ (2 - ε) / Ce by ring]
      rw [eq_div_iff (by positivity)]
      calc (n : ℝ) ^ (2 - ε) / Ce * (Ce * (n : ℝ) ^ ((2 : ℝ) + ε))
          = (n : ℝ) ^ (2 - ε) * (n : ℝ) ^ ((2 : ℝ) + ε) := by field_simp [ne_of_gt hCe_pos]
        _ = (n : ℝ) ^ ((2 - ε) + (2 + ε)) := (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ ((4 : ℕ) : ℝ) := by norm_num
    rwa [hrew]
  refine ⟨hquant, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := hquant (ε / 2) (by linarith)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC0 : Tendsto (fun n : ℕ => |Real.log C| / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  rw [Metric.tendsto_atTop] at hC0
  obtain ⟨N0, hN0⟩ := hC0 (ε / 2) (by linarith)
  refine ⟨max N0 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N0 2).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hupper : ((powSet p n + powSet p n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hcard_p : (powSet p n).card ≤ n := by
      exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
    have hcard_s : (powSet p n + powSet p n).card ≤ (powSet p n).card * (powSet p n).card := by
      rw [← Finset.card_product]
      exact (Finset.card_le_card (Finset.Subset.refl _)).trans (by
        have hsub : powSet p n + powSet p n ⊆ (powSet p n ×ˢ powSet p n).image fun q => q.1 + q.2 := by
          intro x hx; rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le)
    rw [sq]
    exact_mod_cast hcard_s.trans (Nat.mul_le_mul hcard_p hcard_p)
  have hcard_pos : (0 : ℝ) < ((powSet p n + powSet p n).card : ℝ) := by
    have hne : (powSet p n + powSet p n).Nonempty := by
      refine ⟨1 + 1, Finset.mem_add.mpr ⟨1, ?_, 1, ?_, rfl⟩⟩ <;>
        exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hhi : Real.log ((powSet p n + powSet p n).card : ℝ) / Real.log (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hln]
    have := Real.log_le_log hcard_pos hupper
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlow_raw := hC n (by omega)
  have hlow_log : Real.log C + (2 - ε / 2) * Real.log (n : ℝ) ≤
      Real.log ((powSet p n + powSet p n).card : ℝ) := by
    have h := Real.log_le_log (by positivity) hlow_raw
    rw [Real.log_mul (ne_of_gt hC_pos) (by positivity), Real.log_rpow hnpos] at h
    exact h
  have hCsmall : |Real.log C| / Real.log (n : ℝ) < ε / 2 := by
    have hd := hN0 n ((le_max_left N0 2).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have hlo : 2 - ε < Real.log ((powSet p n + powSet p n).card : ℝ) / Real.log (n : ℝ) := by
    have h1 : Real.log C / Real.log (n : ℝ) + (2 - ε / 2) ≤
        Real.log ((powSet p n + powSet p n).card : ℝ) / Real.log (n : ℝ) := by
      rw [← mul_div_cancel_right₀ (2 - ε / 2) (ne_of_gt hln), ← add_div]
      exact div_le_div_of_nonneg_right hlow_log (le_of_lt hln)
    have h2 : -(|Real.log C| / Real.log (n : ℝ)) ≤ Real.log C / Real.log (n : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_abs_le _) (le_of_lt hln)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.P_mo_59432_c2

theorem OMA.solution : type_of% @OMA.S_mo_59432_c2.main :=
  ⟨OMA.P_mo_59432_c2.parent_bounds,
   OMA.P_mo_59432_c2.powSet_zero_card,
   by simpa [OMA.P_mo_59432_c2.powSet_zero_card] using
     (Filter.Tendsto.congr' (by
       filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
       simp [OMA.P_mo_59432_c2.powSet_zero_card n hn])
       OMA.P_mo_59432_c2.tendsto_log_const_div_log),
   OMA.P_mo_59432_c2.powSet_one_card,
   OMA.P_mo_59432_c2.tendsto_ge_one,
   OMA.P_mo_59432_c2.ge_p_result⟩
