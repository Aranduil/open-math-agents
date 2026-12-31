import OMAStatements.S_oeis_a174031

-- Reduction oeis-a174031.R1 of A174031: The smallest integer k>0 such that the double-concatenation prime(n) // prime(n+1) // k is a prime number.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a174031_R1

open OMA.S_oeis_a174031 ArithmeticFunction

/- On the first k * 2^k indices, the three estimates use the same scale 2^k.
   Multiplicities count throughout, including factors equal to the square root.
   Only the second estimate is needed along a subsequence. -/

/-- An unsigned sieve estimate. Keep values with no prime factor at most their
    sixth root. Charge twice for each factor at most their square root. -/
def H1 : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀,
    (2 : ℤ) ^ k ≤ ∑ n ∈ Finset.Icc 1 (k * 2 ^ k),
      let m := 10 * cat (nthPrime n) (nthPrime (n + 1)) + 1
      if m < m.minFac ^ 6 then
        (3 : ℤ) - 2 * ((m.primeFactorsList.filter fun p => p ≤ m.sqrt).length : ℤ)
      else 0

/-- A one-sided Liouville estimate with no sieving or gap restriction. -/
def H2 : Prop :=
  ∀ k₀ : ℕ, ∃ k ≥ k₀,
    4 * (∑ n ∈ Finset.Icc 1 (k * 2 ^ k),
      liouville (10 * cat (nthPrime n) (nthPrime (n + 1)) + 1)) ≤ (2 : ℤ) ^ k

/-- A cofactor estimate supported entirely on values with a small prime divisor. -/
def H3 : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀,
    4 * (∑ n ∈ Finset.Icc 1 (k * 2 ^ k),
      let m := 10 * cat (nthPrime n) (nthPrime (n + 1)) + 1
      if m.minFac ^ 6 ≤ m then liouville (m / m.minFac) else 0) ≤ (2 : ℤ) ^ k

lemma suffix_one (n : ℕ) :
    a n = 1 ↔ Nat.Prime (10 * cat (nthPrime n) (nthPrime (n + 1)) + 1) := by
  let S := {k : ℕ | 0 < k ∧ Nat.Prime (cat (cat (nthPrime n) (nthPrime (n + 1))) k)}
  have hcat (x : ℕ) : cat x 1 = 10 * x + 1 := by
    unfold cat
    rw [show (Nat.digits 10 1).length = 1 by decide, pow_one, mul_comm]
  rw [← hcat]
  change sInf S = 1 ↔ _
  constructor
  · intro h
    have hs : S.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty.mp h0, Nat.sInf_empty] at h
      contradiction
    have hmem := Nat.sInf_mem hs
    rw [h] at hmem
    exact hmem.2
  · intro hp
    have hmem : 1 ∈ S := ⟨Nat.zero_lt_one, hp⟩
    exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

lemma value_gt_one (n : ℕ) : 1 < 10 * cat (nthPrime n) (nthPrime (n + 1)) + 1 := by
  have hp : 2 ≤ nthPrime (n + 1) := (Nat.prime_nth_prime _).two_le
  unfold cat
  omega

lemma sign_cases {m : ℕ} (hm : m ≠ 0) : liouville m = 1 ∨ liouville m = -1 := by
  rw [liouville_apply hm]
  rcases Nat.even_or_odd (cardFactors m) with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- Two factors strictly larger than the square root would already have
    product larger than the entire value. -/
lemma small_factor_count {m : ℕ} (hm : 0 < m) :
    cardFactors m ≤ (m.primeFactorsList.filter fun p => p ≤ m.sqrt).length + 1 := by
  let f := fun p : ℕ => decide (p ≤ m.sqrt)
  let big := m.primeFactorsList.filter fun p => !(f p)
  have hbig : big.length ≤ 1 := by
    by_contra! h
    have hdiv : big.prod ∣ m.primeFactorsList.prod :=
      List.Sublist.prod_dvd_prod List.filter_sublist
    rw [Nat.prod_primeFactorsList hm.ne'] at hdiv
    have hlarge : ∀ x ∈ big, m.sqrt.succ ≤ x := by
      intro x hx
      have ht := (List.mem_filter.mp hx).2
      simp [f] at ht
      exact ht
    exact (Nat.lt_succ_sqrt' m).not_ge <| calc
      m.sqrt.succ ^ 2 ≤ m.sqrt.succ ^ big.length := Nat.pow_le_pow_right (Nat.succ_pos _) h
      _ ≤ big.prod := List.pow_card_le_prod _ _ hlarge
      _ ≤ m := Nat.le_of_dvd hm hdiv
  rw [cardFactors_apply, List.length_eq_length_filter_add f]
  exact Nat.add_le_add_left hbig _

/-- An even number of prime factors for a composite costs at least one
    small factor. An odd number costs at least two. -/
lemma sieve_point {m : ℕ} (hm : 1 < m) :
    (3 : ℤ) - 2 * ((m.primeFactorsList.filter fun p => p ≤ m.sqrt).length : ℤ)
        - liouville m ≤ if m.Prime then 4 else 0 := by
  have h0 : m ≠ 0 := by omega
  have hlen := small_factor_count (show 0 < m by omega)
  have hpos := cardFactors_pos_iff_one_lt.mpr hm
  have hsgn := sign_cases h0
  split_ifs with hp
  · omega
  · have hne : cardFactors m ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hp
    by_cases he : cardFactors m = 2
    · rw [liouville_apply h0, he]
      norm_num
      omega
    · omega

lemma least_factor_cancel {m : ℕ} (hm : 1 < m) :
    liouville m + liouville (m / m.minFac) = 0 := by
  have hp := Nat.minFac_prime hm.ne'
  have hl : liouville m.minFac = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]
  have h := liouville_apply_mul m.minFac (m / m.minFac)
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd m), hl] at h
  rw [h]
  ring

lemma sifted_bound {m : ℕ} (hm : 1 < m) :
    (if m < m.minFac ^ 6 then
        (3 : ℤ) - 2 * ((m.primeFactorsList.filter fun p => p ≤ m.sqrt).length : ℤ)
      else 0)
      - liouville m - (if m.minFac ^ 6 ≤ m then liouville (m / m.minFac) else 0)
        ≤ if m.Prime then 4 else 0 := by
  rcases lt_or_ge m (m.minFac ^ 6) with h | h
  · rw [if_pos h, if_neg h.not_ge, sub_zero]
    exact sieve_point hm
  · rw [if_neg (not_lt.mpr h), if_pos h]
    have hc := least_factor_cancel hm
    split <;> omega

/-- A lower bound for the prime count, valid for every finite family.
    The cofactor term cancels the Liouville term on every discarded value. -/
lemma finite_sieve (s : Finset ℕ) (v : ℕ → ℕ) (hv : ∀ n ∈ s, 1 < v n) :
    (∑ n ∈ s,
       let m := v n
       if m < m.minFac ^ 6 then
         (3 : ℤ) - 2 * ((m.primeFactorsList.filter fun p => p ≤ m.sqrt).length : ℤ)
       else 0) -
      (∑ n ∈ s, liouville (v n)) -
      (∑ n ∈ s,
        let m := v n
        if m.minFac ^ 6 ≤ m then liouville (m / m.minFac) else 0) ≤
      4 * (↑(s.filter fun n => Nat.Prime (v n)).card : ℤ) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ s, (if (v n).Prime then (4 : ℤ) else 0) :=
      Finset.sum_le_sum fun n hn => sifted_bound (hv n hn)
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a174031.main := by
  rintro ⟨k₁, h₁⟩ h₂ ⟨k₃, h₃⟩
  intro hf
  -- On a common prefix the estimates force at least 2^k / 8 prime values.
  let t := hf.toFinset
  obtain ⟨k, hk, hL⟩ := h₂ (max (max k₁ k₃) (8 * t.card))
  have hk₁ : k₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk₃ : k₃ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hsize : 8 * t.card < 2 ^ k :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) hk) Nat.lt_two_pow_self
  let s := Finset.Icc 1 (k * 2 ^ k)
  let v := fun n => 10 * cat (nthPrime n) (nthPrime (n + 1)) + 1
  have hsub : (s.filter fun n => (v n).Prime) ⊆ t := by
    intro n hn
    obtain ⟨hns, hnprime⟩ := Finset.mem_filter.mp hn
    exact hf.mem_toFinset.mpr ⟨(Finset.mem_Icc.mp hns).1, (suffix_one n).mpr hnprime⟩
  have hbound : (↑(s.filter fun n => (v n).Prime).card : ℤ) ≤ (t.card : ℤ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsmall : (8 : ℤ) * (t.card : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hsize
  have hsieve := finite_sieve s v (fun n _ => value_gt_one n)
  have hU := h₁ k hk₁
  have hQ := h₃ k hk₃
  dsimp only [s, v] at hsieve hbound
  linarith only [hsmall, hbound, hsieve, hU, hQ, hL]

end OMA.R_oeis_a174031_R1
