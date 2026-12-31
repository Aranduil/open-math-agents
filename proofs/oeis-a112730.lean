import OMAStatements.S_oeis_a112730

/-! A shorter proof of Luke Pebody's bound for Farideh Firoozbakht's sequence.
The original Lean statement and proof were contributed by xor2k. -/

open OMA.S_oeis_a112730 Finset

private lemma sp {p : ℕ} (hp : p.Prime) : Sol 2 p :=
  ⟨hp.pos, by rw [sigma, hp.sum_divisors, Nat.totient_prime hp]; have := hp.two_le; omega⟩

private lemma bnd {n x : ℕ} (h : Sol n x) : (x = 1 ∧ n = 0) ∨ n = 2 ∨ 4 * x ≤ (n - 1) ^ 2 := by
  have ⟨hx, he⟩ := h
  by_cases h1 : x = 1
  · subst x; simp [sigma] at he; exact Or.inl ⟨rfl, by omega⟩
  by_cases hp : x.Prime
  · have := (sp hp).2; exact Or.inr (Or.inl (by omega))
  obtain ⟨p, ⟨q, rfl⟩, hp', hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  have ps : n = (∑ d ∈ (p * q).properDivisors, d) + ∑ d ∈ (p * q).properDivisors, d.totient := by
    rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
    have ht := Nat.sum_totient (p * q)
    rw [← Nat.insert_self_properDivisors hx.ne', sum_insert Nat.self_notMem_properDivisors] at ht
    omega
  have s1 := sum_le_sum_of_subset (f := id) (insert_subset_iff.mpr
    ⟨Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega),
     singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨dvd_mul_right p q, hlt⟩)⟩)
  simp [show (1 : ℕ) ≠ p by omega] at s1
  have s2 := sum_le_sum_of_subset (f := Nat.totient)
    (Nat.divisors_subset_properDivisors hx.ne' (dvd_mul_left q p) (by nlinarith))
  rw [Nat.sum_totient] at s2
  exact Or.inr (Or.inr (by
    simpa only [mul_assoc] using (four_mul_le_sq_add p q).trans (Nat.pow_le_pow_left (by omega : p + q ≤ n - 1) 2)))

theorem OMA.solution : type_of% @OMA.S_oeis_a112730.main := by
  have sq : ∀ {p : ℕ}, p.Prime → Sol (2 * p + 1) (p ^ 2) := fun hp =>
    ⟨pow_pos hp.pos _, by
      rw [sigma, Nat.sum_divisors_prime_pow hp, Nat.totient_prime_pow_succ hp 1]
      simp [sum_range_succ, Nat.cast_sub hp.one_le]; ring⟩
  have pw : ∀ n, Sol (3 * 2 ^ n - 1) (2 ^ (n + 1)) := fun n => ⟨by positivity, by
    have g : sigma (2 ^ (n + 1)) + 1 = 4 * 2 ^ n := by
      rw [sigma, Nat.sum_divisors_prime_pow Nat.prime_two, show 4 * 2 ^ n = 2 ^ (n + 2) by ring]
      simpa using geom_sum_mul_add (1 : ℕ) (n + 2)
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [Nat.reduceSub, mul_one]; have := Nat.one_le_two_pow (n := n); omega⟩
  refine ⟨fun n x hn hx => ?_, Nat.infinite_setOfPred_prime.mono fun _ hp => sp hp,
    fun n hn => (Set.finite_Iic ((n - 1) ^ 2 + 1)).subset fun x hx => by
      change x ≤ _; rcases bnd hx with ⟨rfl, _⟩ | h | h <;> omega,
    fun _ hp => sp hp, fun p hp => ⟨sq hp, by omega, _, sq hp⟩,
    fun n => by have := Nat.one_le_two_pow (n := n); exact ⟨pw n, by omega, _, pw n⟩⟩
  obtain h | h | h := bnd hx
  · omega
  · omega
  rw [le_div_iff₀ (by norm_num)]
  have h' : 4 * (x : ℚ) ≤ ((n - 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at h'
  simpa only [Nat.cast_one, mul_comm] using h'
