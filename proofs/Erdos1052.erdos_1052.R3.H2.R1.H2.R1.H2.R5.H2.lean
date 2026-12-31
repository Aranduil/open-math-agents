import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R5

/-! The product of the prime powers left after removing the odd exponent-one factors
preserves the dyadic valuation and determines the remaining unitary-divisor product. -/


-- The following unitary-divisor product proof is adapted from @adammcarter's
-- `reductions/Erdos1052.erdos_1052.R1.lean`, formalizing the product formula of
-- M. V. Subbarao and L. J. Warren, "Unitary perfect numbers", Canad. Math. Bull. 9 (1966).
private theorem mem_udiv {n d : ℕ} :
    d ∈ n.divisors.filter (fun d => d.Coprime (n / d)) ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hsum := Finset.sum_erase_add
    (n.divisors.filter (fun d => d.Coprime (n / d))) (fun d => d) (self_mem_udiv hn.ne')
  rw [← proper_eq_erase, hs, sum_udiv_eq_prod hn.ne'] at hsum
  simpa only [Nat.add_comm, two_mul] using hsum.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R5.H2 := by
  intro n hn
  let P := n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1
  let T := n.primeFactors \ P
  let c := ∏ p ∈ T, p ^ n.factorization p
  have hP : ∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    fun _ hp => Finset.mem_filter.mp hp
  have hPsub : P ⊆ n.primeFactors := fun p hp => (hP p hp).1
  have hTsub : T ⊆ n.primeFactors := Finset.sdiff_subset
  have hc : c ≠ 0 := ppart_ne_zero hTsub
  have hprimes : c.primeFactors = T := primeFactors_ppart hTsub
  have hfac (p : ℕ) : c.factorization p = if p ∈ T then n.factorization p else 0 :=
    factorization_ppart hTsub p
  have hsplit : n = c * ∏ p ∈ P, p := by
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Nat.prod_factorization_pow_eq_self hn.2.ne').symm
      _ = c * ∏ p ∈ P, p ^ n.factorization p :=
        (Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hPsub).symm
      _ = c * ∏ p ∈ P, p := by
        congr 1
        exact Finset.prod_congr rfl fun p hp => by rw [(hP p hp).2.2, pow_one]
  refine ⟨c, P, hc, ?_, fun p hp => ⟨Nat.prime_of_mem_primeFactors (hP p hp).1,
    (hP p hp).2.1⟩, hsplit, ?_, ?_⟩
  · intro p hp hp2
    rw [hprimes] at hp
    obtain ⟨hpn, hpP⟩ := Finset.mem_sdiff.mp hp
    have hpos := (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hpn)
    have hne : n.factorization p ≠ 1 := fun h => hpP (Finset.mem_filter.mpr ⟨hpn, hp2, h⟩)
    rw [hfac, if_pos hp]
    omega
  · rw [← Nat.factorization_def n Nat.prime_two, ← Nat.factorization_def c Nat.prime_two, hfac]
    by_cases h : 2 ∈ n.primeFactors
    · have h2P : 2 ∉ P := fun hp => (hP 2 hp).2.1 rfl
      rw [if_pos (Finset.mem_sdiff.mpr ⟨h, h2P⟩ : 2 ∈ T)]
    · rw [if_neg (fun hp : 2 ∈ T => h (hTsub hp))]
      exact Finsupp.notMem_support_iff.mp h
  · calc
      (∏ q ∈ c.primeFactors, (q ^ c.factorization q + 1)) * (∏ p ∈ P, (p + 1)) =
          (∏ q ∈ T, (q ^ n.factorization q + 1)) * (∏ p ∈ P, (p ^ n.factorization p + 1)) := by
        rw [hprimes]
        congr 1
        · exact Finset.prod_congr rfl fun p hp => by rw [hfac, if_pos hp]
        · exact Finset.prod_congr rfl fun p hp => by rw [(hP p hp).2.2, pow_one]
      _ = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := Finset.prod_sdiff hPsub
      _ = 2 * n := prod_eq_two_mul hn
      _ = (2 * c) * (∏ p ∈ P, p) := by rw [hsplit, Nat.mul_assoc]

