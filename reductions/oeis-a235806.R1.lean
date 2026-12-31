import OMAStatements.S_oeis_a235806

namespace OMA.R_oeis_a235806_R1

open OMA.S_oeis_a235806

private theorem center (k : ℕ) : ((2 * k + 1) ^ 2 - 1) / 4 = k * (k + 1) := by
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  omega

private theorem indexed_term (k : ℕ) : 2 * k + 1 ∈ S ↔
    (2 * k + 1).Prime ∧ (k * (k + 1) - prime k).Prime ∧
      (k * (k + 1) - prime (k + 1)).Prime := by
  change ((2 * k + 1).Prime ∧ Odd (2 * k + 1) ∧ _ ∧ _) ↔ _
  rw [center, show (2 * k + 1 - 1) / 2 = k by omega,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  simp [show Odd (2 * k + 1) from ⟨k, rfl⟩]

/-- The shifts exclude 3 and 5, and admit 7. -/
theorem initial_indices : 3 ∉ S ∧ 5 ∉ S ∧ 7 ∈ S := by
  have h₁ := indexed_term 1
  have h₂ := indexed_term 2
  have h₃ := indexed_term 3
  norm_num [prime, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- When the second shift is positive, their difference is the prime gap at index `k`. -/
theorem shift_gap {k : ℕ} (hk : 0 < k) (h : prime (k + 1) ≤ k * (k + 1)) :
    k * (k + 1) - prime k =
      (k * (k + 1) - prime (k + 1)) + (prime (k + 1) - prime k) := by
  have hp : prime k ≤ prime (k + 1) := by
    unfold prime
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  omega

/-- Past the initial indices, the outer prime excludes one residue at each of 3, 5 and 7. -/
theorem index_residues {k : ℕ} (hk : 3 < k) (hp : (2 * k + 1).Prime) :
    k % 3 ≠ 1 ∧ k % 5 ≠ 2 ∧ k % 7 ≠ 3 := by
  have h₃ := Nat.prime_def_lt'.mp hp |>.2 3 (by decide) (by omega)
  have h₅ := Nat.prime_def_lt'.mp hp |>.2 5 (by decide) (by omega)
  have h₇ := Nat.prime_def_lt'.mp hp |>.2 7 (by decide) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at h₃ h₅ h₇
  exact ⟨by omega, by omega, by omega⟩

private theorem prime_no_small_factor {n r : ℕ} (hn : n.Prime) (hr : r.Prime)
    (hsq : r ^ 2 ≤ n) : ¬ r ∣ n := by
  have hlt : r < r ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hr.pos
  exact (Nat.prime_def_lt'.mp hn).2 r hr.two_le (hlt.trans_le hsq)

private theorem small_screen {k : ℕ} (h : (k * (k + 1) - prime (k + 1)).Prime) :
    ∀ r : ℕ, r.Prime → r ≤ 7 → r ^ 2 ≤ k * (k + 1) - prime (k + 1) →
      prime (k + 1) % r ≠ k * (k + 1) % r := by
  intro r hr _ hsq he
  have hle : prime (k + 1) ≤ k * (k + 1) := by have := h.two_le; omega
  exact prime_no_small_factor h hr hsq ((Nat.modEq_iff_dvd' hle).mp he)

private theorem sifted_prime {t q : ℕ} (h : 1 < t - q)
    (hsmall : ∀ r : ℕ, r.Prime → r ≤ 7 → r ^ 2 ≤ t - q → q % r ≠ t % r)
    (hlarge : ∀ r : ℕ, r.Prime → 7 < r → r ^ 2 ≤ t - q → ¬ r ∣ t - q) :
    (t - q).Prime := by
  by_contra hp
  let r := (t - q).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ t - q := Nat.minFac_dvd _
  have hsq : r ^ 2 ≤ t - q := Nat.minFac_sq_le_self (by omega) hp
  by_cases h7 : r ≤ 7
  · exact hsmall r hr h7 hsq ((Nat.modEq_iff_dvd' (by omega : q ≤ t)).mpr hd)
  · exact hlarge r hr (by omega) hsq hd

/-- Arbitrarily large half-indices have a prime outer value and first shift, and their
second shift passes all trial divisions by primes up to seven. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > max B 3,
  (2 * k + 1).Prime ∧ (k * (k + 1) - prime k).Prime ∧
    let t := k * (k + 1)
    let q := prime (k + 1)
    1 < t - q ∧ (∀ r : ℕ, r.Prime → r ≤ 7 → r ^ 2 ≤ t - q → q % r ≠ t % r)

/-- After arbitrarily late cutoffs, the least surviving half-index also passes trial
divisions by primes greater than seven through the square root of the second shift. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ max B 3,
  let good := fun k : ℕ => C < k ∧ (2 * k + 1).Prime ∧ (k * (k + 1) - prime k).Prime ∧
    let t := k * (k + 1)
    let q := prime (k + 1)
    1 < t - q ∧ (∀ r : ℕ, r.Prime → r ≤ 7 → r ^ 2 ≤ t - q → q % r ≠ t % r)
  ∀ k : ℕ, good k → (∀ j, good j → k ≤ j) →
    ∀ r : ℕ, r.Prime → 7 < r → r ^ 2 ≤ k * (k + 1) - prime (k + 1) →
      ¬ r ∣ k * (k + 1) - prime (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235806.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hC, htail⟩ := h₂ B
  have hcan : ∃ k > C, (2 * k + 1).Prime ∧ (k * (k + 1) - prime k).Prime ∧
      let t := k * (k + 1)
      let q := prime (k + 1)
      1 < t - q ∧ (∀ r : ℕ, r.Prime → r ≤ 7 → r ^ 2 ≤ t - q → q % r ≠ t % r) := by
    obtain ⟨k, hk, hs⟩ := h₁ C
    exact ⟨k, (le_max_left C 3).trans_lt hk, hs⟩
  let k := Nat.find hcan
  have hk := Nat.find_spec hcan
  have hp := sifted_prime hk.2.2.2.1 hk.2.2.2.2 (htail k hk (fun j hj => Nat.find_min' hcan hj))
  have hBC := (le_max_left B 3).trans hC
  exact ⟨2 * k + 1, (indexed_term k).mpr ⟨hk.2.1, hk.2.2.1, hp⟩, by have := hk.1; omega⟩

/-- The original infinitude also supplies both of the split trial-division obligations. -/
theorem target_iff_sieves : (type_of% @OMA.S_oeis_a235806.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have tail (B : ℕ) : ∃ k > max B 3, (2 * k + 1).Prime ∧
      (k * (k + 1) - prime k).Prime ∧ (k * (k + 1) - prime (k + 1)).Prime := by
    obtain ⟨p, hp, hB⟩ := h.exists_gt (2 * max B 3 + 1)
    have hpodd : Odd p := hp.2.1
    obtain ⟨k, rfl⟩ := hpodd
    exact ⟨k, by omega, (indexed_term k).mp hp⟩
  constructor
  · intro B
    obtain ⟨k, hk, hp, hfirst, hsecond⟩ := tail B
    exact ⟨k, hk, hp, hfirst, hsecond.two_le, small_screen hsecond⟩
  · intro B
    obtain ⟨k, hk, hp, hfirst, hsecond⟩ := tail B
    refine ⟨k - 1, by omega, ?_⟩
    dsimp only
    intro j hj hmin r hr _ hsq
    have hjlt : k - 1 < j := hj.1
    have hjle := hmin k ⟨by omega, hp, hfirst, hsecond.two_le, small_screen hsecond⟩
    have hje : j = k := by omega
    subst j
    exact prime_no_small_factor hsecond hr hsq

end OMA.R_oeis_a235806_R1
