import OMAStatements.S_mo_509919

namespace OMA.R_mo_509919_R2

open OMA.S_mo_509919 (sumSqSmallestDivisors)

/- Credit: @bigdegenenergy. -/

/-- Prime-power case: the first divisor is `1`, and every other divisor is a
multiple of `p`. Thus every nonempty initial sum of squares is `1` modulo `p`. -/
def H1 : Prop :=
  ∀ p a k : ℕ, p.Prime → 0 < a → 0 < k → k ≤ (p ^ a).divisors.card →
    sumSqSmallestDivisors k (p ^ a) % p = 1

/-- Remaining case: for each positive `k`, bound the solutions that have at least
 two distinct prime divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ B : ℕ, ∀ n : ℕ,
    2 ≤ n.primeFactors.card → k ≤ n.divisors.card →
    n = sumSqSmallestDivisors k n → n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_mo_509919.main := by
  intro hprime hmultiple k
  by_cases hk0 : k = 0
  · subst k
    refine (Set.finite_Iic (0 : ℕ)).subset ?_
    intro n hn
    rcases hn with ⟨_, he⟩
    have hn0 : n = 0 := by simpa [sumSqSmallestDivisors] using he
    exact le_of_eq hn0
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨B, hB⟩ := hmultiple k hk
    refine (Set.finite_Iic (max 1 B)).subset ?_
    intro n hn
    rcases hn with ⟨hcard, he⟩
    change n ≤ max 1 B
    by_cases hsmall : n ≤ 1
    · exact hsmall.trans (le_max_left 1 B)
    · have hpos : 0 < n.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (lt_of_not_ge hsmall))
      have htwo : 2 ≤ n.primeFactors.card := by
        by_contra hnot
        have hone : n.primeFactors.card = 1 := by omega
        have hpow := isPrimePow_iff_card_primeFactors_eq_one.mpr hone
        obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
        have hmod := hprime p a k hp ha hk hcard
        have hd : p ∣ p ^ a := dvd_pow_self p (Nat.ne_of_gt ha)
        rw [← he, Nat.mod_eq_zero_of_dvd hd] at hmod
        exact Nat.zero_ne_one hmod
      exact (hB n htwo hcard he).trans (le_max_right 1 B)

end OMA.R_mo_509919_R2
