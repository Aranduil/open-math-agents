import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1

/-!
Erdős 269, quadratic growth step. The Formal Conjectures Authors supplied the
definitions, @timlantin and @Alewawa the reductions. We use @ysanatomic's
enumeration (#1542). @leandromusser proved a bound with constant 30 in
#202523. We retain the sharp constant and the optimality argument
of @ANaka (receipt 47409).
Codex for @seanm27lol replaces the two monotonicity arguments by counting
the divisors on either side of a cut, adapting Sean's earlier proof.
-/
open Erdos269 Finset

private theorem optimal_bound (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime) (card : 3 ≤ P.card) :
    IsLeast {C : ℕ | ∀ n : ℕ, (n+1)*(n+2) ≤ C * partialLcm P n} 6 := by
  constructor
  swap
  · intro C hC
    have one : IsLeast (Set.ofPred (HasPrimeFactorsIn (P : Set ℕ))) 1 := by
      refine ⟨⟨by decide, fun p hp hd ↦ ?_⟩, fun k hk ↦ hk.1⟩
      exact (hp.not_dvd_one hd).elim
    have first : a P 0 = 1 := by rw [a, Nat.nth_zero, one.csInf_eq]
    simpa [partialLcm, first] using hC 1
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have prime := primes p hp
  have inf : (Set.ofPred (HasPrimeFactorsIn (P : Set ℕ))).Infinite := by
    apply (Set.infinite_range_of_injective (Nat.pow_right_injective prime.two_le)).mono
    rintro _ ⟨k, rfl⟩
    refine ⟨pow_pos prime.pos _, fun q hq hd ↦ ?_⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow hd)]
  intro n
  let D := partialLcm P n
  have pos (i : ℕ) : 0 < a P i := (Nat.nth_mem_of_infinite inf i).1
  have hd : D ≠ 0 := lcm_ne_zero_iff.mpr fun i _ ↦ (pos i).ne'
  change (n+1)*(n+2) ≤ 6*D
  by_cases hn : n = 0
  · subst n
    omega
  let k := (n-1)/2
  -- Each term x either fits in [1,k] or has D/x in [1,n-k).
  have lower : (k+1)*(n-k) ≤ D := by
    by_contra! h
    let t := (Ioo 0 (n-k)).image (D / ·)
    have cover : Set.MapsTo (a P) (range n) (Ioc 0 k ∪ t : Finset ℕ) := by
      intro i hi
      have dvd : a P i ∣ D := dvd_lcm hi
      by_cases small : a P i ≤ k
      · exact mem_union_left _ (mem_Ioc.mpr ⟨pos i, small⟩)
      apply mem_union_right
      refine mem_image.mpr ⟨D / a P i, mem_Ioo.mpr ⟨?_, ?_⟩, Nat.div_div_self dvd hd⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) dvd) (pos i)
      · rw [Nat.div_lt_iff_lt_mul (pos i), Nat.mul_comm]
        exact h.trans_le (Nat.mul_le_mul_right _ (by omega))
    have hc := (card_le_card_of_injOn _ cover (Nat.nth_injective inf).injOn).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    simp at hc
    omega
  rcases (show n-k = k+1 ∨ n-k = k+2 by omega) with e | e
  · rw [e] at lower
    rw [show n = 2*k+1 by omega]
    nlinarith
  · rw [e] at lower
    rw [show n = 2*k+2 by omega]
    nlinarith

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1.H1 := by
  intro P primes card
  exact ⟨6, (optimal_bound P primes card).1⟩
