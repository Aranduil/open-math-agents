import OMAReductions.R_oeis_a131280_R2_H2_R1_H4_R1

-- Credit: @ordinarybob

open Finset

private def oct (x : ℕ) : ℕ := x * (2 * x ^ 2 + 1) / 3

private lemma three_mul_oct (x : ℕ) : 3 * oct x = x * (2 * x ^ 2 + 1) := by
  have h3 : 3 ∣ x * (2 * x ^ 2 + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, h]
  exact Nat.mul_div_cancel' h3

private lemma oct_mod_two (x : ℕ) : oct x % 2 = x % 2 := by
  have h : 3 * oct x = 2 * (x * x ^ 2) + x := by
    rw [three_mul_oct]
    ring
  omega

private lemma three_mul_oct_sum_dvd {y z : ℕ} (hyz : y ≤ z) :
    y + z ∣ 3 * (oct y + oct z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyz
  refine ⟨2 * d ^ 2 + 2 * y * (y + d) + 1, ?_⟩
  rw [mul_add, three_mul_oct, three_mul_oct]
  ring

private lemma oct_sum_le_cube {y p : ℕ} (hp : 1 ≤ p) (hy : y ≤ p) :
    oct y + oct (p - y) ≤ p ^ 3 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  rw [Nat.add_sub_cancel_left]
  have h1 : 3 * (oct y + oct z) ≤ (y + z) * (2 * (y + z) ^ 2 + 1) := by
    rw [mul_add, three_mul_oct, three_mul_oct]
    nlinarith
  have h2 : (y + z) * (2 * (y + z) ^ 2 + 1) ≤ 3 * (y + z) ^ 3 := by
    have : 1 ≤ (y + z) ^ 2 := by nlinarith
    nlinarith
  omega

private lemma oct_sum_strict_anti {p y₁ y₂ : ℕ} (h12 : y₁ < y₂) (h2p : 2 * y₂ < p) :
    oct y₂ + oct (p - y₂) < oct y₁ + oct (p - y₁) := by
  have h1p : y₁ ≤ p := by omega
  have h2p' : y₂ ≤ p := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show y₁ + 1 ≤ y₂ by omega)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 2 * (y₁ + 1 + d) + 1 ≤ p by omega)
  have hsub1 : p - y₁ = y₁ + 2 + 2 * d + r + 1 := by omega
  have hsub2 : p - (y₁ + 1 + d) = y₁ + 1 + d + r + 1 := by omega
  have hlt : 3 * (oct (y₁ + 1 + d) + oct (p - (y₁ + 1 + d))) <
      3 * (oct y₁ + oct (p - y₁)) := by
    rw [mul_add, mul_add, three_mul_oct, three_mul_oct, three_mul_oct, three_mul_oct,
      hsub1, hsub2]
    have hdiff : y₁ * (2 * y₁ ^ 2 + 1) +
        (y₁ + 2 + 2 * d + r + 1) * (2 * (y₁ + 2 + 2 * d + r + 1) ^ 2 + 1) =
        (y₁ + 1 + d) * (2 * (y₁ + 1 + d) ^ 2 + 1) +
        (y₁ + 1 + d + r + 1) * (2 * (y₁ + 1 + d + r + 1) ^ 2 + 1) +
        6 * (2 * y₁ + 2 * d + r + 3) * (d + 1) * (d + r + 2) := by ring
    have hpos : 0 < 6 * (2 * y₁ + 2 * d + r + 3) * (d + 1) * (d + r + 2) := by positivity
    omega
  omega

private lemma four_pow_le_centralBinom (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := by
  have hsum : ∑ k ∈ range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose, show 2 ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num]
  calc 4 ^ n = ∑ k ∈ range (2 * n + 1), (2 * n).choose k := hsum.symm
    _ ≤ ∑ _k ∈ range (2 * n + 1), (2 * n).choose n := by
      refine sum_le_sum fun k _ => ?_
      simpa using Nat.choose_le_middle k (2 * n)
    _ = (2 * n + 1) * Nat.centralBinom n := by
      rw [sum_const, card_range, smul_eq_mul, Nat.centralBinom_eq_two_mul_choose]

private lemma quad_lt_two_pow : ∀ k : ℕ, 16 ≤ k → (4 * k + 3) ^ 2 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    calc (4 * (k + 1) + 3) ^ 2 < (4 * k + 3) ^ 2 * 2 := by nlinarith
      _ < 2 ^ k * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)

private lemma four_mul_log_le {m : ℕ} (hm : 200 ≤ m) :
    4 * (Nat.log 2 (m ^ 2) + 1) ≤ m := by
  set k := m / 4
  have hk : 16 ≤ k := by omega
  have hlt : m ^ 2 < 2 ^ k := by
    have hmle : m ≤ 4 * k + 3 := by omega
    calc m ^ 2 ≤ (4 * k + 3) ^ 2 := Nat.pow_le_pow_left hmle 2
      _ < 2 ^ k := quad_lt_two_pow k hk
  have hlog : Nat.log 2 (m ^ 2) < k :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity)).mpr hlt
  omega

private lemma prime_count_interval {m : ℕ} (hm : 200 ≤ m) :
    let M := m ^ 2
    let P := (Ioc (M / 8) M).filter Nat.Prime
    M ≤ 4 * (Nat.log 2 M + 1) * P.card := by
  intro M P
  set n := M / 2
  set N := Nat.centralBinom n
  set L := Nat.log 2 M + 1
  have hM : 40000 ≤ M := by dsimp [M]; nlinarith
  have hn_pos : 0 < 2 * n := by omega
  have hN_ne : N ≠ 0 := Nat.ne_of_gt (Nat.centralBinom_pos n)
  have hM_lt : M < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have h2n1_le : 2 * n + 1 ≤ 2 ^ L := by omega
  have hpf_le : ∀ p ∈ N.primeFactors, p ≤ 2 * n := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ (2 * n).choose n := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.dvd_of_mem_primeFactors hp
    have hfac : p ∣ (2 * n).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [mul_assoc] at hmul
      exact hdvd.trans ⟨n.factorial * (2 * n - n).factorial, hmul.symm⟩
    exact hprime.dvd_factorial.mp hfac
  have hpow_le : ∀ p ∈ N.primeFactors, p ^ (N.factorization p) ≤ 2 * n := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlog_le : N.factorization p ≤ Nat.log p (2 * n) := by
      rw [show N = (2 * n).choose n from Nat.centralBinom_eq_two_mul_choose n]
      exact Nat.factorization_choose_le_log
    calc p ^ (N.factorization p) ≤ p ^ (Nat.log p (2 * n)) :=
          Nat.pow_le_pow_right hprime.pos hlog_le
      _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
  let P1 := N.primeFactors.filter (fun p => p ≤ m)
  let P2 := N.primeFactors.filter (fun p => m < p ∧ p ≤ M / 8)
  let P3 := N.primeFactors.filter (fun p => M / 8 < p)
  have hsplit : N = (∏ p ∈ P1, p ^ (N.factorization p)) *
      (∏ p ∈ P2, p ^ (N.factorization p)) *
      (∏ p ∈ P3, p ^ (N.factorization p)) := by
    have hm_le : m ≤ M / 8 := by
      have : 8 * m ≤ M := by dsimp [M]; nlinarith
      omega
    have hNprod : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
      have h := Nat.prod_factorization_pow_eq_self hN_ne
      rwa [Finsupp.prod, Nat.support_factorization] at h
    have hdisj12 : Disjoint P1 P2 := by
      rw [disjoint_left]
      intro p h1 h2
      simp only [P1, P2, mem_filter] at h1 h2
      omega
    have hdisj123 : Disjoint (P1 ∪ P2) P3 := by
      rw [disjoint_left]
      intro p h12 h3
      simp only [P1, P2, P3, mem_union, mem_filter] at h12 h3
      rcases h12 with h1 | h2 <;> omega
    have hunion : P1 ∪ P2 ∪ P3 = N.primeFactors := by
      ext p
      simp only [P1, P2, P3, mem_union, mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hp
        by_cases h1 : p ≤ m
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : p ≤ M / 8
          · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
          · exact Or.inr ⟨hp, by omega⟩
    calc N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := hNprod.symm
      _ = ∏ p ∈ P1 ∪ P2 ∪ P3, p ^ (N.factorization p) := by rw [hunion]
      _ = (∏ p ∈ P1, p ^ (N.factorization p)) * (∏ p ∈ P2, p ^ (N.factorization p)) *
            (∏ p ∈ P3, p ^ (N.factorization p)) := by
        rw [prod_union hdisj123, prod_union hdisj12]
  have hP1 : ∏ p ∈ P1, p ^ (N.factorization p) ≤ (2 ^ L) ^ m := by
    have hcard : P1.card ≤ m := by
      have hsub : P1 ⊆ Icc 1 m := by
        intro p hp
        simp only [P1, mem_filter] at hp
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        exact mem_Icc.mpr ⟨hpr.pos, hp.2⟩
      exact (card_le_card hsub).trans (by simp)
    calc ∏ p ∈ P1, p ^ (N.factorization p) ≤ ∏ _p ∈ P1, 2 ^ L := by
          refine prod_le_prod' fun p hp => ?_
          have h1 := hpow_le p (mem_filter.mp hp).1
          omega
      _ = (2 ^ L) ^ P1.card := prod_const _
      _ ≤ (2 ^ L) ^ m := Nat.pow_le_pow_right (by positivity) hcard
  have hP2 : ∏ p ∈ P2, p ^ (N.factorization p) ≤ 4 ^ (M / 8) := by
    have hle1 : ∀ p ∈ P2, N.factorization p ≤ 1 := by
      intro p hp
      simp only [P2, mem_filter] at hp
      have h1 := hpow_le p hp.1
      by_contra! hge
      have hsq : p ^ 2 ≤ p ^ (N.factorization p) :=
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp.1).pos hge
      have hgt : M < p ^ 2 := by dsimp [M]; nlinarith [hp.2.1]
      omega
    have hsub : P2 ⊆ (range (M / 8 + 1)).filter Nat.Prime := by
      intro p hp
      simp only [P2, mem_filter] at hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp.1⟩
    calc ∏ p ∈ P2, p ^ (N.factorization p) ≤ ∏ p ∈ P2, p := by
          refine prod_le_prod' fun p hp => ?_
          have := hle1 p hp
          calc p ^ (N.factorization p) ≤ p ^ 1 :=
                Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos this
            _ = p := pow_one p
      _ ≤ ∏ p ∈ (range (M / 8 + 1)).filter Nat.Prime, p :=
          prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            (mem_filter.mp hp).2.pos
      _ = primorial (M / 8) := rfl
      _ ≤ 4 ^ (M / 8) := primorial_le_four_pow (M / 8)
  have hP3 : ∏ p ∈ P3, p ^ (N.factorization p) ≤ (2 ^ L) ^ P.card := by
    have hsub : P3 ⊆ P := by
      intro p hp
      simp only [P3, mem_filter] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      have hle := hpf_le p hp.1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.2, by omega⟩, hpr⟩
    have hcard : P3.card ≤ P.card := card_le_card hsub
    calc ∏ p ∈ P3, p ^ (N.factorization p) ≤ ∏ _p ∈ P3, 2 ^ L := by
          refine prod_le_prod' fun p hp => ?_
          have h1 := hpow_le p (mem_filter.mp hp).1
          omega
      _ = (2 ^ L) ^ P3.card := prod_const _
      _ ≤ (2 ^ L) ^ P.card := Nat.pow_le_pow_right (by positivity) hcard
  have hpow_ineq : 2 ^ (2 * n) ≤ 2 ^ (L + L * m + 2 * (M / 8) + L * P.card) := by
    calc 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      _ ≤ (2 * n + 1) * N := four_pow_le_centralBinom n
      _ ≤ 2 ^ L * ((2 ^ L) ^ m * 4 ^ (M / 8) * (2 ^ L) ^ P.card) := by
        rw [hsplit]
        exact Nat.mul_le_mul h2n1_le (Nat.mul_le_mul (Nat.mul_le_mul hP1 hP2) hP3)
      _ = 2 ^ (L + L * m + 2 * (M / 8) + L * P.card) := by
        rw [show (4 : ℕ) ^ (M / 8) = 2 ^ (2 * (M / 8)) by rw [pow_mul]; norm_num]
        simp only [← pow_mul, ← pow_add]
        ring_nf
  have hexp : 2 * n ≤ L + L * m + 2 * (M / 8) + L * P.card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_ineq
  have h4L : 4 * L ≤ m := four_mul_log_le hm
  have hLm : 4 * (L + L * m) ≤ M + m := by
    have : 4 * (L + L * m) = (4 * L) * (m + 1) := by ring
    rw [this]
    calc (4 * L) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ h4L
      _ = M + m := by dsimp [M]; ring
  have h2n : M ≤ 2 * n + 1 := by omega
  have hM8 : 8 * (M / 8) ≤ M := by omega
  have hmM : m + 4 ≤ M := by dsimp [M]; nlinarith
  rw [show 4 * (Nat.log 2 M + 1) * P.card = 4 * (L * P.card) by dsimp [L]; ring]
  omega

theorem OMA.solution : OMA.R_oeis_a131280_R2_H2_R1_H4_R1.H1 := by
  intro m hm
  dsimp only
  set M := m ^ 2
  have hM : 40000 ≤ M := by dsimp [M]; nlinarith
  let P := (Ioc (M / 8) M).filter Nat.Prime
  let S := P.sigma (fun p => range ((p + 1) / 2))
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun x => oct x.2 + oct (x.1 - x.2)
  let A := S.image g
  refine ⟨A, ?_, ?_⟩
  · have hP := prime_count_interval hm
    have hS_lb : M * P.card ≤ 16 * S.card := by
      have hcardS : S.card = ∑ p ∈ P, (p + 1) / 2 := by
        simp [S]
      rw [hcardS, mul_sum]
      calc M * P.card = ∑ _p ∈ P, M := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P, 16 * ((p + 1) / 2) := by
          refine sum_le_sum fun p hp => ?_
          have hmem := mem_filter.mp hp
          have hgt : M / 8 < p := (mem_Ioc.mp hmem.1).1
          have hodd : p % 2 = 1 :=
            Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hmem.2 (by omega))
          omega
    have hS_ub : S.card ≤ 3 * A.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := A) (fun x hx => mem_image_of_mem g hx)]
      calc ∑ a ∈ A, (S.filter (fun x => g x = a)).card
          ≤ ∑ _a ∈ A, 3 := by
            refine sum_le_sum fun a ha => ?_
            obtain ⟨x0, hx0, rfl⟩ := mem_image.mp ha
            let Q := P.filter (fun p => p ∣ g x0)
            have hfib_le : (S.filter (fun x => g x = g x0)).card ≤ Q.card := by
              refine card_le_card_of_injOn (fun x => x.1) ?_ ?_
              · intro x hx
                simp only [mem_coe, mem_filter] at hx
                have hxS := mem_sigma.mp hx.1
                have hpP := mem_filter.mp hxS.1
                have hpgt3 : 3 < x.1 := by
                  have := (mem_Ioc.mp hpP.1).1
                  omega
                have hy_le : x.2 ≤ x.1 - x.2 := by
                  have hlt := mem_range.mp hxS.2
                  omega
                have hdvd3 : x.1 ∣ 3 * g x := by
                  have h := three_mul_oct_sum_dvd hy_le
                  rwa [show x.2 + (x.1 - x.2) = x.1 by omega] at h
                have hdvd : x.1 ∣ g x := by
                  have hcop : Nat.Coprime x.1 3 :=
                    (hpP.2.coprime_iff_not_dvd).mpr
                      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hpgt3)
                  exact hcop.dvd_of_dvd_mul_left hdvd3
                rw [hx.2] at hdvd
                exact mem_coe.mpr (mem_filter.mpr ⟨hxS.1, hdvd⟩)
              · intro x1 hx1 x2 hx2 heq
                simp only [mem_coe, mem_filter] at hx1 hx2
                have hs1 := mem_sigma.mp hx1.1
                have hs2 := mem_sigma.mp hx2.1
                rcases x1 with ⟨p1, y1⟩
                rcases x2 with ⟨p2, y2⟩
                dsimp only at heq hs1 hs2
                subst heq
                have hpP := mem_filter.mp hs1.1
                have hodd : p1 % 2 = 1 :=
                  Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hpP.2 (by have := (mem_Ioc.mp hpP.1).1; omega))
                have hlt1 := mem_range.mp hs1.2
                have hlt2 := mem_range.mp hs2.2
                have h2y1 : 2 * y1 < p1 := by omega
                have h2y2 : 2 * y2 < p1 := by omega
                have hy_eq : y1 = y2 := by
                  rcases lt_trichotomy y1 y2 with hlt | heq | hgt
                  · exfalso
                    have := oct_sum_strict_anti hlt h2y2
                    have hgx : g ⟨p1, y1⟩ = g ⟨p1, y2⟩ := hx1.2.trans hx2.2.symm
                    dsimp [g] at hgx
                    omega
                  · exact heq
                  · exfalso
                    have := oct_sum_strict_anti hgt h2y1
                    have hgx : g ⟨p1, y1⟩ = g ⟨p1, y2⟩ := hx1.2.trans hx2.2.symm
                    dsimp [g] at hgx
                    omega
                subst hy_eq
                rfl
            have hQ_le : Q.card ≤ 3 := by
              by_contra! hQ4
              have hprod_dvd : ∏ p ∈ Q, p ∣ g x0 := by
                refine Finset.prod_primes_dvd (g x0) (fun p hp => ?_) (fun p hp => ?_)
                · exact (mem_filter.mp (mem_filter.mp hp).1).2.prime
                · exact (mem_filter.mp hp).2
              have hx0S := mem_sigma.mp hx0
              have hp0 := mem_filter.mp hx0S.1
              have hp0_gt : M / 8 < x0.1 := (mem_Ioc.mp hp0.1).1
              have hp0_le : x0.1 ≤ M := (mem_Ioc.mp hp0.1).2
              have hodd0 : x0.1 % 2 = 1 :=
                Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hp0.2 (by omega))
              have hg_odd : g x0 % 2 = 1 := by
                have hy0 : x0.2 ≤ x0.1 := by have := mem_range.mp hx0S.2; omega
                dsimp [g]
                rw [Nat.add_mod, oct_mod_two, oct_mod_two]
                omega
              have hg_pos : 0 < g x0 := by omega
              have hg_le : g x0 ≤ M ^ 3 := by
                have hy0 : x0.2 ≤ x0.1 := by have := mem_range.mp hx0S.2; omega
                calc g x0 ≤ x0.1 ^ 3 := oct_sum_le_cube (by omega) hy0
                  _ ≤ M ^ 3 := Nat.pow_le_pow_left hp0_le 3
              have hprod_le : ∏ p ∈ Q, p ≤ g x0 := Nat.le_of_dvd hg_pos hprod_dvd
              have hprod_ge : (M / 8 + 1) ^ 4 ≤ ∏ p ∈ Q, p := by
                calc (M / 8 + 1) ^ 4 ≤ (M / 8 + 1) ^ Q.card :=
                      Nat.pow_le_pow_right (by omega) hQ4
                  _ = ∏ _p ∈ Q, (M / 8 + 1) := (prod_const _).symm
                  _ ≤ ∏ p ∈ Q, p := by
                    refine prod_le_prod' fun p hp => ?_
                    have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
                    omega
              have hbig : M ^ 3 < (M / 8 + 1) ^ 4 := by
                have h8 : M < 8 * (M / 8 + 1) := by omega
                have h4 : M ^ 4 < (8 * (M / 8 + 1)) ^ 4 := Nat.pow_lt_pow_left h8 (by decide)
                have h4096 : (8 * (M / 8 + 1)) ^ 4 = 4096 * (M / 8 + 1) ^ 4 := by ring
                rw [h4096] at h4
                have hM4 : 4096 * M ^ 3 < M ^ 4 := by
                  have : M ^ 4 = M * M ^ 3 := by ring
                  rw [this]
                  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
                omega
              omega
            exact hfib_le.trans hQ_le
        _ = 3 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h48 : M * P.card ≤ 48 * A.card := by omega
    have hM2 : m ^ 4 = M * M := by dsimp [M]; ring
    rw [hM2]
    have hstep := Nat.mul_le_mul_left M hP
    calc M * M ≤ M * (4 * (Nat.log 2 M + 1) * P.card) := hstep
      _ = 4 * (Nat.log 2 M + 1) * (M * P.card) := by ring
      _ ≤ 4 * (Nat.log 2 M + 1) * (48 * A.card) := Nat.mul_le_mul_left _ h48
      _ = 192 * (Nat.log 2 M + 1) * A.card := by ring
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have hxS := mem_sigma.mp hx
    have hpP := mem_filter.mp hxS.1
    have hp_gt : M / 8 < x.1 := (mem_Ioc.mp hpP.1).1
    have hp_le : x.1 ≤ M := (mem_Ioc.mp hpP.1).2
    have hy_le : x.2 ≤ x.1 := by have := mem_range.mp hxS.2; omega
    have hodd : x.1 % 2 = 1 :=
      Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hpP.2 (by omega))
    refine ⟨?_, ?_, x.2, x.1 - x.2, rfl⟩
    · calc g x ≤ x.1 ^ 3 := oct_sum_le_cube (by omega) hy_le
        _ ≤ M ^ 3 := Nat.pow_le_pow_left hp_le 3
        _ = m ^ 6 := by dsimp [M]; ring
    · dsimp [g]
      rw [Nat.add_mod, oct_mod_two, oct_mod_two]
      omega
