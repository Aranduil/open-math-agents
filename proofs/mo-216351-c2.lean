import OMAStatements.S_mo_216351_c2

open scoped BigOperators

private theorem choose_cross (m j : ℕ) (hj : 0 < j) :
    j * m.choose j = m * (m - 1).choose (j - 1) := by
  cases m with
  | zero => simp [Nat.choose_eq_zero_of_lt hj]
  | succ m =>
    cases j with
    | zero => omega
    | succ j => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m j).symm

private theorem choose_other (m p j : ℕ) (hj : 0 < j)
    (hc : Nat.Coprime (p ^ m.factorization p) j) :
    p ^ m.factorization p ∣ m.choose j := by
  apply hc.dvd_of_dvd_mul_left
  rw [choose_cross m j hj]
  exact dvd_mul_of_dvd_left (Nat.ordProj_dvd m p) _

private theorem gcd_middle (m : ℕ) (hm : 2 ≤ m) :
    (((Finset.Ico 1 m).gcd m.choose : ℕ) : ℝ) =
      Real.exp (ArithmeticFunction.vonMangoldt m) := by
  have hs : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hs, ArithmeticFunction.vonMangoldt_apply]
  split_ifs with h
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow h, Real.exp_log]
    exact_mod_cast Nat.minFac_pos m
  · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) h]
    simp

private theorem prime_power_bezout (p k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) :
    ∃ a b : ℤ,
      a * ((p ^ k).choose (p ^ (k - 1)) : ℤ) ≡ (p : ℤ) [ZMOD (p ^ k : ℤ)] ∧
      a * ((p ^ k).choose (p ^ (k - 1)) : ℤ) +
        b * ((p ^ k).choose 1 : ℤ) = (p : ℤ) := by
  let n := p ^ k
  let j := p ^ (k - 1)
  let c := n.choose j
  have hj : j ≤ n := Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)
  have hj0 : j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hc : c ≠ 0 := Nat.choose_ne_zero hj
  have hv : c.factorization p = 1 := by
    change ((p ^ k).choose j).factorization p = 1
    rw [Nat.factorization_choose_prime_pow hp hj hj0]
    dsimp [j]
    rw [Nat.factorization_pow_self hp]
    omega
  have hg : c.gcd n = p := by
    apply Nat.dvd_antisymm
    · obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right c n)
      have hd := Nat.gcd_dvd_left c n
      rw [hl] at hd
      have hl1 := (hp.pow_dvd_iff_le_factorization hc).mp hd
      rw [hv] at hl1
      rw [hl]
      simpa using pow_dvd_pow p hl1
    · apply Nat.dvd_gcd
      · exact (hp.dvd_iff_one_le_factorization hc).mpr (by rw [hv])
      · exact dvd_pow_self p (by omega)
  have hmod := Int.gcd_a_modEq c n
  have hab := Nat.gcd_eq_gcd_ab c n
  rw [hg] at hmod hab
  refine ⟨Nat.gcdA c n, Nat.gcdB c n, ?_, ?_⟩
  · simpa [mul_comm, n, c, j] using hmod
  · simpa [Nat.choose_one_right, mul_comm, n, c, j] using hab.symm

private theorem choose_coprime (m p : ℕ) (hm : m ≠ 0) (hp : Nat.Prime p) :
    Nat.Coprime (m.choose (p ^ m.factorization p)) (p ^ m.factorization p) := by
  let d := p ^ m.factorization p
  let c := m / d
  have hc : Nat.Coprime p c := Nat.coprime_ordCompl hp hm
  have he : d * c = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  letI : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    (p := p) (k := m.factorization p) (a := c) (b := 1)
  change (d * c).choose (d * 1) ≡ c.choose 1 [MOD p] at h
  rw [he, mul_one, Nat.choose_one_right] at h
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  refine hp.coprime_iff_not_dvd.mpr fun hd => (hp.coprime_iff_not_dvd.mp hc) ?_
  rw [← Nat.modEq_zero_iff_dvd] at hd ⊢
  exact h.symm.trans hd

theorem OMA.solution : type_of% @OMA.S_mo_216351_c2.main := by
  classical
  refine ⟨gcd_middle, prime_power_bezout, ?_⟩
  intro m hm _
  dsimp only
  let F := fun p => p ^ m.factorization p
  let S := m.primeFactors.image F
  have hm0 : m ≠ 0 := by omega
  have cross : ∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q →
      F q ∣ m.choose (F p) := by
    intro p hp q hq hpq
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    apply choose_other
    · exact pow_pos pp.pos _
    · exact (((Nat.coprime_primes pq pp).2 (Ne.symm hpq)).pow_left _).pow_right _
  refine ⟨cross, ?_⟩
  have localInv (d : ℕ) (hd : d ∈ S) :
      ∃ a : ℤ, a * (m.choose d : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a, ha⟩ := Int.mod_coprime (choose_coprime m p hm0 (Nat.prime_of_mem_primeFactors hp))
    exact ⟨a, by simpa [F, mul_comm] using ha⟩
  have inv (d : ℕ) : ∃ a : ℤ, d ∈ S → a * (m.choose d : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by
    by_cases hd : d ∈ S
    · obtain ⟨a, ha⟩ := localInv d hd
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose lam hlam using inv
  let f := fun d => lam d * (m.choose d : ℤ)
  have hsum (p : ℕ) (hp : p ∈ m.primeFactors) :
      (∑ e ∈ S, f e) ≡ 1 [ZMOD (F p : ℤ)] := by
    have hpS : F p ∈ S := Finset.mem_image_of_mem F hp
    rw [← Finset.sum_erase_add S f hpS, ← zero_add (1 : ℤ)]
    apply Int.ModEq.add _ (hlam _ hpS)
    apply Int.modEq_zero_iff_dvd.mpr
    apply Finset.dvd_sum
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase he)
    have hne : q ≠ p := fun h => (Finset.ne_of_mem_erase he) (congrArg F h)
    exact dvd_mul_of_dvd_right (by exact_mod_cast cross q hq p hp hne) _
  have hdiv : (m : ℤ) ∣ 1 - ∑ e ∈ S, f e := by
    rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k =>
      have hpm : p ∣ m := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hk
      have hmem := hp.mem_primeFactors hpm hm0
      have hd : F p ∣ (1 - ∑ e ∈ S, f e : ℤ).natAbs :=
        Int.natCast_dvd.mp (hsum p hmem).dvd
      exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm0).mp hk)).trans hd
  obtain ⟨b, hb⟩ := hdiv
  refine ⟨lam, b, hlam, ?_⟩
  simp only [Nat.choose_one_right]
  change (∑ e ∈ S, f e) + b * (m : ℤ) = 1
  rw [mul_comm b]
  omega
