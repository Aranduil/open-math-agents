import OMAReductions.R_oeis_a347391_R1_H2_R1_H1_R1_H2_R1

/-
Finiteness for odd solutions with only a bounded number of exceptions.

For a prime p with exponent e in d, write Q for its shifted prime
power. The Q are pairwise coprime. Since the divisor sum is strictly
smaller than the shift, some Q fails to divide the divisor sum.
Its base prime divides C, so both p and e have finite ranges.

If Q divides C, remove p and replace C by C / Q times the divisor sum
of p ^ e. This decreases C strictly. Otherwise p must belong to the
exceptional set. Remove it from that set and use the outer induction.
Coprimality preserves the divisibilities for every remaining prime.
-/

open OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1
open OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H2_R1
open ArithmeticFunction Finset

private theorem power_bound (a e : ℕ) :
    e * a ^ e ≤ a * (a + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      _ = a * (e * a ^ e) + a * a ^ e := by ring
      _ ≤ a * (a * (a + 1) ^ e) + a * (a + 1) ^ e :=
        Nat.add_le_add (Nat.mul_le_mul_left a ih)
          (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ a) _))
      _ = _ := by ring

private theorem exponent_bound {m C M p : ℕ} (ho : Odd m) (hM : 0 < M)
    (h : C * sigma 1 m = M * A003961 m) (hp : p ∈ m.primeFactors) :
    m.factorization p ≤ (p + 1) * C := by
  obtain ⟨hprime, hd, hm⟩ := Nat.mem_primeFactors.mp hp
  have hgap := prime_gap hprime (ho.of_dvd_nat hd)
  let e := m.factorization p
  have hr := local_ratio_bound hm hprime h
  rw [sigma_apply_prime_pow hprime] at hr
  simp only [Nat.mul_one] at hr
  have hpw : (p + 2) ^ e ≤ C * (p + 1) ^ e := calc
    _ ≤ (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ e :=
      Nat.pow_le_pow_left hgap _
    _ ≤ M * (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ e :=
      Nat.le_mul_of_pos_left _ hM
    _ ≤ _ := hr.trans (Nat.mul_le_mul_left _ (geom_le_shifted_pow p e))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p+1)^e by positivity)
  exact (power_bound (p + 1) e).trans
    ((Nat.mul_le_mul_left (p + 1) hpw).trans_eq (mul_assoc _ _ _).symm)

private def covers (C d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ d.primeFactors, p ∉ S →
    A003961 (p ^ d.factorization p) ∣ C ∨
      ∃ r ∈ d.primeFactors, A003961 (p ^ d.factorization p) ∣ sigma 1 (r ^ d.factorization r)

private def solutions (k C M : ℕ) : Set ℕ :=
  {d | Odd d ∧ C * sigma 1 d = M * A003961 d ∧
    ∃ S : Finset ℕ, S.card ≤ k ∧ covers C d S}

private theorem shift_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (e f : ℕ) : (A003961 (p^e)).Coprime (A003961 (q^f)) := by
  rw [primeShift_prime_pow hp, primeShift_prime_pow hq]
  refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (nextPrime_prime p) (nextPrime_prime q)).mpr ?_)
  intro he
  have hec := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have hcount : Nat.count Nat.Prime p = Nat.count Nat.Prime q := Nat.add_right_cancel hec
  exact hne ((Nat.nth_count hp).symm.trans (hcount ▸ Nat.nth_count hq))

private theorem sigma_prime_strict {d p : ℕ} (ho : Odd d) (hp : p ∈ d.primeFactors) :
    sigma 1 (p ^ d.factorization p) < A003961 (p ^ d.factorization p) := by
  obtain ⟨hprime, hdvd, hd⟩ := Nat.mem_primeFactors.mp hp
  have hgap := prime_gap hprime (ho.of_dvd_nat hdvd)
  have he := hprime.factorization_pos_of_dvd hd hdvd
  rw [primeShift_prime_pow hprime, sigma_apply_prime_pow hprime]
  simp only [Nat.mul_one]
  exact (geom_le_shifted_pow p _).trans_lt (Nat.pow_lt_pow_left hgap he.ne')

private theorem scarce_power {d C M : ℕ} (ho : Odd d) (hne : d ≠ 1) (hM : 0 < M)
    (h : C * sigma 1 d = M * A003961 d) :
    ∃ p ∈ d.primeFactors, p ≤ C ∧ ¬ A003961 (p ^ d.factorization p) ∣ sigma 1 d := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  have hC : 0 < C := Nat.pos_of_mul_pos_right (h.symm ▸ Nat.mul_pos hM (shift_pos d))
  have hlt : sigma 1 d < A003961 d := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp' := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hd⟩
    obtain ⟨hs, ht⟩ := split_prime hd hp
    rw [hs, ht]
    exact (Nat.mul_le_mul_left _ (sigma_le_shift (Nat.ordCompl_pos p hd).ne')).trans_lt
      (Nat.mul_lt_mul_of_pos_right (sigma_prime_strict ho hp') (shift_pos _))
  by_contra! he
  apply (not_le_of_gt hlt)
  apply Nat.le_of_dvd (sigma_pos 1 d hd)
  have hprod : A003961 d = ∏ p ∈ d.primeFactors, A003961 (p ^ d.factorization p) := by
    rw [shift_prod]
    exact prod_congr rfl fun p hp => (primeShift_prime_pow (Nat.prime_of_mem_primeFactors hp) _).symm
  rw [hprod]
  refine prod_dvd_of_isRelPrime (fun p hp q hq hpq =>
    Nat.coprime_iff_isRelPrime.mp (shift_coprime (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq _ _)) ?_
  intro p hp
  by_cases hle : p ≤ C
  · exact he p hp hle
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hc : (A003961 (p ^ d.factorization p)).Coprime C := by
    rw [primeShift_prime_pow hprime]
    refine Nat.Coprime.pow_left _ ((nextPrime_prime p).coprime_iff_not_dvd.mpr ?_)
    exact fun hv => hle ((lt_nextPrime hprime).le.trans (Nat.le_of_dvd hC hv))
  apply hc.dvd_of_dvd_mul_left
  rw [h, hprod]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _

private theorem covers_remove {d C p u : ℕ} {S : Finset ℕ} (hp : p ∈ d.primeFactors)
    (hC : C ∣ u * A003961 (p ^ d.factorization p))
    (hu : sigma 1 (p ^ d.factorization p) ∣ u) (hs : covers C d S) :
    covers u (ordCompl[p] d) (S.erase p) := by
  have herase : (ordCompl[p] d).primeFactors = d.primeFactors.erase p := by
    change (ordCompl[p] d).factorization.support = d.factorization.support.erase p
    rw [Nat.factorization_ordCompl, Finsupp.support_erase]
  intro q hq hS
  rw [herase, mem_erase] at hq
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq.1]
  rcases hs q hq.2 (fun hh => hS (mem_erase.mpr ⟨hq.1, hh⟩)) with hdiv | ⟨r, hr, hdiv⟩
  · have hc := shift_coprime (Nat.prime_of_mem_primeFactors hq.2)
      (Nat.prime_of_mem_primeFactors hp) hq.1 (d.factorization q) (d.factorization p)
    exact Or.inl (hc.dvd_of_dvd_mul_right (hdiv.trans hC))
  · by_cases hrp : r = p
    · subst r
      exact Or.inl (hdiv.trans hu)
    · right
      refine ⟨r, ?_, ?_⟩
      · rw [herase]
        exact mem_erase.mpr ⟨hrp, hr⟩
      · rwa [Finsupp.erase_ne hrp]

private theorem finite_solutions (k C M : ℕ) (hM : 0 < M) : (solutions k C M).Finite := by
  induction k using Nat.strong_induction_on generalizing C M with
  | h k ihk =>
    induction C using Nat.strong_induction_on with
    | h C ihC =>
      let tails (x : ℕ) :=
        {z | C / A003961 x * sigma 1 x < C ∧
          z ∈ solutions k (C / A003961 x * sigma 1 x) M} ∪
        {z | 0 < k ∧ z ∈ solutions (k - 1) (C * sigma 1 x) (M * A003961 x)}
      have ht : ∀ x : ℕ, (tails x).Finite := by
        intro x
        apply Set.Finite.union
        · by_cases hl : C / A003961 x * sigma 1 x < C
          · exact (ihC _ hl).subset fun _ hz => hz.2
          · simp [hl]
        · by_cases hk : 0 < k
          · exact (ihk (k - 1) (by omega) _ _ (Nat.mul_pos hM (shift_pos x))).subset
              fun _ hz => hz.2
          · simp [hk]
      have hfin : (⋃ p ∈ Set.Iic C, ⋃ e ∈ Set.Iic ((p + 1) * C),
          (fun z => p ^ e * z) '' tails (p ^ e)).Finite :=
        (Set.finite_Iic _).biUnion fun p _ => (Set.finite_Iic _).biUnion fun e _ =>
          (ht (p ^ e)).image _
      refine ((Set.finite_singleton 1).union hfin).subset ?_
      rintro d ⟨ho, h, S, hcard, hcov⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      obtain ⟨p, hp, hpC, hn⟩ := scarce_power ho h1 hM h
      obtain ⟨hprime, _, hd⟩ := Nat.mem_primeFactors.mp hp
      have hbound := exponent_bound ho hM h hp
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨p, hpC, Set.mem_iUnion₂.mpr
        ⟨d.factorization p, hbound, ordCompl[p] d, ?_, Nat.ordProj_mul_ordCompl_eq_self d p⟩⟩)
      have hos := ho.of_dvd_nat (Nat.ordCompl_dvd d p)
      obtain ⟨hs, ht'⟩ := split_prime hd hprime
      let x := p ^ d.factorization p
      by_cases hv : A003961 x ∣ C
      · have hC : 0 < C := hprime.pos.trans_le hpC
        have hv' := Nat.div_mul_cancel hv
        have hpos : 0 < C / A003961 x := Nat.div_pos (Nat.le_of_dvd hC hv) (shift_pos _)
        have hdec : C / A003961 x * sigma 1 x < C :=
          (Nat.mul_lt_mul_of_pos_left (sigma_prime_strict ho hp) hpos).trans_eq hv'
        refine Or.inl ⟨hdec, hos, ?_, S.erase p, (card_erase_le ..).trans hcard,
          covers_remove hp ?_ (dvd_mul_left _ _) hcov⟩
        · apply Nat.eq_of_mul_eq_mul_left (shift_pos x)
          rw [hs, ht'] at h
          calc
            _ = (C / A003961 x * A003961 x) * (sigma 1 x * sigma 1 (ordCompl[p] d)) := by ring
            _ = C * (sigma 1 x * sigma 1 (ordCompl[p] d)) := by rw [hv']
            _ = M * (A003961 x * A003961 (ordCompl[p] d)) := h
            _ = _ := by ring
        · rw [mul_right_comm, hv']
          exact dvd_mul_right _ _
      · have hmem : p ∈ S := by
          by_contra hnot
          obtain ⟨r, hr, hdv⟩ := (hcov p hp hnot).resolve_left hv
          exact hn (hdv.trans (sigma_power_dvd hd (Nat.prime_of_mem_primeFactors hr)))
        have hk : 0 < k := (card_pos.mpr ⟨p, hmem⟩).trans_le hcard
        refine Or.inr ⟨hk, hos, ?_, S.erase p, ?_,
          covers_remove hp ?_ (dvd_mul_left _ _) hcov⟩
        · rwa [hs, ht', ← mul_assoc, ← mul_assoc] at h
        · rw [card_erase_of_mem hmem]
          omega
        · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem OMA.solution : OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k C M hM
  exact finite_solutions k C M hM
