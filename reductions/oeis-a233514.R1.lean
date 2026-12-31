import OMAStatements.S_oeis_a233514

-- Reduction oeis-a233514.R1 of A233514: Numbers n such that all numbers of the form Fib(n)/d + d are prime (or nonexistent), where Fib(n) is the n-th Fibonacci number and
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a233514_R1

/-- Only finitely many Fibonacci numbers are prime, counted by their indices. -/
def H1 : Prop := Set.Finite {n : ℕ | (Nat.fib n).Prime}

/-- On the composite progression, it suffices to test divisors of half the Fibonacci
number. The index `6 * k + 3` must be congruent to `9` or `15` modulo `24`. -/
def H2 : Prop := Set.Finite {k : ℕ |
  let u := Nat.fib (6 * k + 3) / 2
  (k % 4 = 1 ∨ k % 4 = 2) ∧ 1 < u ∧
    ∀ d : ℕ, d ∣ u → 1 < d → (2 * (u / d) + d).Prime}

/-- Any composite number with all nontrivial complementary divisor sums prime is twice an
odd number. The parity obstruction uses `minFac` for the odd case and `2` for the case
divisible by four. See Damir, Faye, Luca and Tall, Integers 14 (2014), A5, Section 3. -/
theorem twice_odd_of_prime_divisor_sums {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (hs : ∀ d : ℕ, d ∣ m → 1 < d → d < m → (m / d + d).Prime) :
    2 ∣ m ∧ ¬ 4 ∣ m := by
  have heven : 2 ∣ m := by
    by_contra hodd
    let d := m.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdm : d ∣ m := Nat.minFac_dvd m
    have hlt : d < m := by
      have hle := Nat.le_of_dvd (by omega : 0 < m) hdm
      by_contra! hge
      have heq : d = m := le_antisymm hle hge
      exact hc (heq ▸ hd)
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have hdo : ¬ 2 ∣ d := fun h => hodd (h.trans hdm)
    have hqo : ¬ 2 ∣ m / d := by
      intro h
      exact hodd (hmul ▸ h.trans (dvd_mul_left (m / d) d))
    have hp := hs d hdm hd.one_lt hlt
    have h2 : 2 ∣ m / d + d := by omega
    have hq : 0 < m / d := Nat.div_pos (Nat.le_of_lt hlt) hd.pos
    have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp h2
    have := hd.two_le
    omega
  refine ⟨heven, ?_⟩
  rintro ⟨t, rfl⟩
  have hp := hs 2 (by omega) (by decide) (by omega)
  have h2 : 2 ∣ 4 * t / 2 + 2 := by omega
  have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp h2
  omega

/-- The indices of the Fibonacci values surviving the parity obstruction lie in the single
residue class `3 mod 6`. -/
theorem index_mod_six_of_twice_odd_fib {n : ℕ} (he : 2 ∣ Nat.fib n)
    (hfour : ¬ 4 ∣ Nat.fib n) : n % 6 = 3 := by
  have hthree : 3 ∣ n := by
    have hg : Nat.fib (Nat.gcd 3 n) = 2 := by
      rw [Nat.fib_gcd, show Nat.fib 3 = 2 by decide, Nat.gcd_eq_left he]
    have hgle : Nat.gcd 3 n ≤ 3 := Nat.gcd_le_left n (by decide)
    have hge : Nat.gcd 3 n = 3 := by
      by_contra! hne
      have hle : Nat.gcd 3 n ≤ 2 := by omega
      have hlefib := Nat.fib_mono hle
      rw [hg, show Nat.fib 2 = 1 by decide] at hlefib
      omega
    exact hge ▸ Nat.gcd_dvd_right 3 n
  have hsix : ¬ 6 ∣ n := by
    intro h
    have hd : Nat.fib 6 ∣ Nat.fib n := Nat.fib_dvd 6 n h
    exact hfour ((by decide : 4 ∣ Nat.fib 6).trans hd)
  omega

private theorem fib_mod_three (n : ℕ) : Nat.fib n % 3 = Nat.fib (n % 8) % 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · rw [Nat.mod_eq_of_lt hn]
    · calc
        Nat.fib n % 3 = Nat.fib (n - 8) % 3 := by
          have heq : n = n - 8 + 7 + 1 := by omega
          conv_lhs => rw [heq, Nat.fib_add]
          simp only [show Nat.fib 7 = 13 by decide, show Nat.fib (7 + 1) = 21 by decide]
          omega
        _ = Nat.fib ((n - 8) % 8) % 3 := ih _ (by omega)
        _ = Nat.fib (n % 8) % 3 := by rw [show (n - 8) % 8 = n % 8 by omega]

/-- Testing the divisor `2` rules out two further residue classes of composite indices. -/
theorem index_mod_twenty_four_of_prime_half_add_two {n : ℕ} (hmod : n % 6 = 3)
    (heven : 2 ∣ Nat.fib n) (hbig : 2 < Nat.fib n)
    (hp : (Nat.fib n / 2 + 2).Prime) : n % 24 = 9 ∨ n % 24 = 15 := by
  by_contra! h
  have hres : n % 8 = 3 ∨ n % 8 = 5 := by omega
  have hfib : Nat.fib n % 3 = 2 := by
    rw [fib_mod_three]
    rcases hres with hthree | hfive
    · rw [hthree]
      decide
    · rw [hfive]
      decide
  have hdiv : 3 ∣ Nat.fib n / 2 + 2 := by omega
  have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hdiv
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233514.main := by
  intro hprime hcomposite
  apply (hprime.union (hcomposite.image (fun k : ℕ => 6 * k + 3))).subset
  rintro n ⟨hn, hs⟩
  by_cases hp : (Nat.fib n).Prime
  · exact Or.inl hp
  obtain ⟨he, hfour⟩ := twice_odd_of_prime_divisor_sums hn hp hs
  have hmod := index_mod_six_of_twice_odd_fib he hfour
  have hnform : 6 * (n / 6) + 3 = n := by omega
  have hnlarge : 2 < Nat.fib n := by
    have hne : Nat.fib n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    omega
  have hnres := index_mod_twenty_four_of_prime_half_add_two hmod he hnlarge
    (hs 2 he (by decide) hnlarge)
  right
  refine ⟨n / 6, ?_, hnform⟩
  change (let u := Nat.fib (6 * (n / 6) + 3) / 2
    (n / 6 % 4 = 1 ∨ n / 6 % 4 = 2) ∧ 1 < u ∧
      ∀ d : ℕ, d ∣ u → 1 < d → (2 * (u / d) + d).Prime)
  rw [hnform]
  dsimp only
  have hpair : 2 * (Nat.fib n / 2) = Nat.fib n := Nat.mul_div_cancel' he
  refine ⟨by omega, by omega, ?_⟩
  · intro d hd hgt
    have hle := Nat.le_of_dvd (by omega : 0 < Nat.fib n / 2) hd
    have hdprod : d * (Nat.fib n / 2 / d) = Nat.fib n / 2 := Nat.mul_div_cancel' hd
    have hmul : d * (2 * (Nat.fib n / 2 / d)) = Nat.fib n := by
      rw [← mul_left_comm, hdprod, hpair]
    have hdn : d ∣ Nat.fib n := ⟨_, hmul.symm⟩
    have hquot : Nat.fib n / d = 2 * (Nat.fib n / 2 / d) := calc
      Nat.fib n / d = (d * (2 * (Nat.fib n / 2 / d))) / d :=
        congrArg (fun m : ℕ => m / d) hmul.symm
      _ = 2 * (Nat.fib n / 2 / d) := Nat.mul_div_cancel_left _ (by omega)
    simpa only [hquot] using hs d hdn hgt (by omega)

end OMA.R_oeis_a233514_R1
