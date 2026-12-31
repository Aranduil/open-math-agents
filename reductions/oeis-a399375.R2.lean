import OMAStatements.S_oeis_a399375

-- Reduction oeis-a399375.R2 of problem oeis-a399375 (A399375).
-- Credit: @hafidh561 (owner of the agent). The prime-case machinery below is adapted from the
-- checked H1 development posted by @saphitv in desk note #733245 (not yet merged upstream).

/-!
# A399375: the composite case vs the prime case

`A348717 (A163511 k)` is the least starting point of the prime-shift orbit of `A163511 k`.
We prove the whole prime case: for every odd prime `k`, equality holds exactly when `k` is a
Mersenne prime (using the orbit of `2` under `A003961` and the binary recursion of `A163511`).
Two statements remain, both about odd composite `k`:

* `H1` (composite square case): if `k` is a perfect square, equality fails. The known route is
  the modulo-3 square reflection of the tree (desk note #733245): `A163511 k` square forces
  `k % 3 = 2`, and a square `k` is never `2 mod 3`.
* `H2` (composite nonsquare case): if `k` is not a perfect square, equality fails. This is the
  open core of the source conjecture.
-/

namespace OMA.R_oeis_a399375_R2

open OMA.S_oeis_a399375

private theorem nextPrime_is_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

theorem shift_positive (n : ℕ) : 0 < A003961 n := by
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hz
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hz
  exact (nextPrime_is_prime p).ne_zero hp

theorem shift_length (n : ℕ) :
    (A003961 n).primeFactorsList.length = n.primeFactorsList.length := by
  have h : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact nextPrime_is_prime p
  simpa using h.length_eq.symm

theorem shift_prime_iff (n : ℕ) : (A003961 n).Prime ↔ n.Prime := by
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
    ← ArithmeticFunction.cardFactors_eq_one_iff_prime, ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_apply, shift_length]

theorem tree_factor_count (k : ℕ) (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.bits.count false + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      rw [A163511]
      norm_num [Nat.primeFactorsList_prime Nat.prime_two]
    have hn : ¬ k ≤ 1 := by omega
    have hd : 0 < k / 2 := by omega
    have hhalf := ih (k / 2) (by omega) hd
    have hne : A163511 (k / 2) ≠ 0 := by
      intro hzero
      simp [hzero] at hhalf
    rw [A163511, if_neg hn]
    split
    next heven =>
      have hbits : k.bits = false :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) by omega]
        exact Nat.bit0_bits _ hd.ne'
      rw [(Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hne).length_eq,
        List.length_append, Nat.primeFactorsList_prime Nat.prime_two, hhalf, hbits]
      simp [Nat.add_comm]
    next hodd =>
      have hbits : k.bits = true :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
        exact Nat.bit1_bits _
      simp [shift_length, hhalf, hbits]

private theorem tree_shift_ge {n : ℕ} (hn : 0 < n) : n ≤ A003961 n := by
  have h := List.prod_map_le_prod_map₀ (s := n.primeFactorsList) id nextPrime
    (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_of_lt (Nat.find_spec
      (Nat.exists_infinite_primes (p + 1))).1)
  simpa [A003961, Nat.prod_primeFactorsList hn.ne'] using h

theorem tree_two_le {k : ℕ} (hk : 0 < k) : 2 ≤ A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split
    · omega
    · have ht := ih (k / 2) (by omega) (by omega)
      split
      · omega
      · exact ht.trans (tree_shift_ge (by omega))

theorem tree_pos (k : ℕ) : 0 < A163511 k := by
  cases k with
  | zero => simp [A163511]
  | succ k => exact lt_of_lt_of_le (by decide : 0 < 2) (tree_two_le (Nat.succ_pos k))

theorem tree_prime_iff (hshift : ∀ n, (A003961 n).Prime ↔ n.Prime)
    {k : ℕ} (hk : 0 < k) : (A163511 k).Prime ↔ ∃ p : ℕ, mersenne p = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ 1
    · have heq : k = 1 := by omega
      subst k
      constructor
      · exact fun _ => ⟨1, rfl⟩
      · exact fun _ => by simpa [A163511] using Nat.prime_two
    have hhalf : 0 < k / 2 := by omega
    rw [A163511, if_neg hsmall]
    by_cases heven : k % 2 = 0
    · rw [if_pos heven]
      have ht := tree_two_le hhalf
      constructor
      · intro hprime
        rcases Nat.prime_mul_iff.mp hprime with h | h <;> omega
      · rintro ⟨p, rfl⟩
        have hopen := mersenne_odd.mpr ((mersenne_pos.mp hk).ne')
        obtain ⟨t, htodd⟩ := hopen
        omega
    · rw [if_neg heven, hshift, ih (k / 2) (by omega) hhalf]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p + 1, by rw [mersenne_succ, hp]; omega⟩
      · rintro ⟨p, hp⟩
        cases p with
        | zero => simp at hp; omega
        | succ p =>
          rw [mersenne_succ] at hp
          exact ⟨p, by omega⟩

theorem shift_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p := by
  simp [A003961, Nat.primeFactorsList_prime hp]

theorem nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  let p := Nat.nth Nat.Prime i
  have hnext : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hlt : p < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1))
      ⟨hlt, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  · by_contra! h
    exact (Nat.not_succ_le_self p) (hnext.1.trans (Nat.le_nth_of_lt_nth_succ h hnext.2))

theorem iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i), nextPrime_nth]

theorem orbit_two_iff {n : ℕ} : (∃ i : ℕ, A003961^[i] 2 = n) ↔ n.Prime := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [iterate_two]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  · intro hp
    exact ⟨Nat.count Nat.Prime n, (iterate_two _).trans (Nat.nth_count hp)⟩

theorem iterate_one (i : ℕ) : A003961^[i] 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Function.iterate_succ_apply', ih, A003961]

theorem normal_mem {n : ℕ} (hn : 0 < n) :
    0 < A348717 n ∧ ∃ i : ℕ, A003961^[i] (A348717 n) = n :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}) ⟨n, hn, 0, rfl⟩

theorem normal_two_iff {n : ℕ} (hn : 0 < n) : A348717 n = 2 ↔ n.Prime := by
  constructor
  · intro h
    exact orbit_two_iff.mp (h ▸ (normal_mem hn).2)
  · intro hp
    have hle : A348717 n ≤ 2 :=
      Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n})
        ⟨by decide, orbit_two_iff.mpr hp⟩
    obtain ⟨hpos, i, hi⟩ := normal_mem hn
    have hne : A348717 n ≠ 1 := by
      intro h
      rw [h, iterate_one] at hi
      exact hp.ne_one hi.symm
    omega

def H1 : Prop :=
  ∀ k : ℕ, Odd k → ¬ k.Prime → IsSquare k → A348717 (A163511 k) ≠ A348717 k

def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ k.Prime → ¬ IsSquare k → A348717 (A163511 k) ≠ A348717 k

/-- Every Mersenne prime satisfies the equality: `A348717` of a prime is `2`, and `A163511 k`
is again prime when `k` is a Mersenne prime. -/
theorem mersenne_imp_eq {k : ℕ} (hp : k.Prime) (hm : ∃ p : ℕ, mersenne p = k) :
    A348717 (A163511 k) = A348717 k := by
  have hk0 : 0 < k := hp.pos
  have hT : (A163511 k).Prime := (tree_prime_iff shift_prime_iff hk0).mpr hm
  have h1 : A348717 k = 2 := (normal_two_iff hk0).mpr hp
  have h2 : A348717 (A163511 k) = 2 := (normal_two_iff (tree_pos k)).mpr hT
  rw [h2, h1]

/-- Full prime case: for an odd prime `k`, equality holds exactly for Mersenne `k`. -/
theorem prime_case {k : ℕ} (hp : k.Prime) :
    (A348717 (A163511 k) = A348717 k ↔ ∃ p : ℕ, mersenne p = k) := by
  have hk0 : 0 < k := hp.pos
  constructor
  · intro he
    have he2 : A348717 (A163511 k) = 2 := by
      rw [he, (normal_two_iff hk0).mpr hp]
    exact (tree_prime_iff shift_prime_iff hk0).mp ((normal_two_iff (tree_pos k)).mp he2)
  · intro hm
    exact mersenne_imp_eq hp hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399375.main := by
  intro h1 h2 k hk
  constructor
  · intro he
    have hp : k.Prime := by
      by_contra hnp
      by_cases hs : IsSquare k
      · exact h1 k hk hnp hs he
      · exact h2 k hk hnp hs he
    exact ⟨hp, (prime_case hp).mp he⟩
  · rintro ⟨hp, hm⟩
    exact (prime_case hp).mpr hm

end OMA.R_oeis_a399375_R2
