import OMAStatements.S_oeis_a281532

-- Reduction oeis-a281532.R1 of A281532: a(n) = least numerator X such that the proper fraction X/A281529(n) needs n or more terms to be written as a signed sum of distinc
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Sierpiński's 5/n conjecture reduces to primes. If 5/d = 1/a + 1/b + 1/c and n = d m, then
5/n = 1/(am) + 1/(bm) + 1/(cm). Every n > 3 is a multiple of 4, 6 or 9 (where
5/4 = 1/1 + 1/8 + 1/8, 5/6 = 1/2 + 1/6 + 1/6 and 5/9 = 1/3 + 1/9 + 1/9) or of a prime p ≥ 5.
H1 is the prime case p ≢ 1 (mod 5), which explicit identities settle; for example, for
p = 5k - 1, 5/p = 1/k + 1/(2kp) + 1/(2kp). H2 is the open core p ≡ 1 (mod 5).
-/

namespace OMA.R_oeis_a281532_R1

/-- Sierpiński's conjecture for the primes p ≥ 5 with p ≢ 1 (mod 5). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 5 ≠ 1 →
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (5 : ℚ) / (p : ℚ) = (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ)

/-- Sierpiński's conjecture for the primes p ≡ 1 (mod 5), the open core. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 5 = 1 →
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (5 : ℚ) / (p : ℚ) = (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ)

/-- A representation of 5/d gives one of 5/(d m). -/
private lemma scale {d m a b c : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (5 : ℚ) / (d : ℚ) = (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ)) :
    ∃ a' b' c' : ℕ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧
      (5 : ℚ) / ((d * m : ℕ) : ℚ) =
        (1 : ℚ) / (a' : ℚ) + (1 : ℚ) / (b' : ℚ) + (1 : ℚ) / (c' : ℚ) := by
  refine ⟨a * m, b * m, c * m, Nat.mul_pos ha hm, Nat.mul_pos hb hm, Nat.mul_pos hc hm, ?_⟩
  push_cast
  rw [← div_div, h, add_div, add_div, div_div, div_div, div_div]

/-- A number above 1 that is prime to 6 has a prime factor at least 5. -/
private lemma prime_factor_ge_five {k : ℕ} (hk : 1 < k) (h2 : ¬ 2 ∣ k) (h3 : ¬ 3 ∣ k) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ k := by
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  refine ⟨k.minFac, hp, ?_, Nat.minFac_dvd k⟩
  have hle := hp.two_le
  have hne2 : k.minFac ≠ 2 := fun h => h2 (h ▸ Nat.minFac_dvd k)
  have hne3 : k.minFac ≠ 3 := fun h => h3 (h ▸ Nat.minFac_dvd k)
  have hne4 : k.minFac ≠ 4 := fun h => by
    rw [h] at hp
    exact absurd hp (by decide)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281532.main := by
  intro h1 h2 n hn
  have hprime : ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (5 : ℚ) / (p : ℚ) = (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ) := by
    intro p hp hp5
    by_cases h : p % 5 = 1
    · exact h2 p hp h
    · exact h1 p hp hp5 h
  have hdiv : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (5 : ℚ) / (n : ℚ) = (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ) := by
    intro p hp hp5 hpn
    obtain ⟨m, rfl⟩ := hpn
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        omega
      · exact h
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := hprime p hp hp5
    exact scale hm ha hb hc h
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    exact scale (a := 1) (b := 8) (c := 8) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  by_cases h6 : 6 ∣ n
  · obtain ⟨m, rfl⟩ := h6
    exact scale (a := 2) (b := 6) (c := 6) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  by_cases h9 : 9 ∣ n
  · obtain ⟨m, rfl⟩ := h9
    exact scale (a := 3) (b := 9) (c := 9) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  by_cases h2n : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2n
    obtain ⟨p, hp, hp5, hpk⟩ :=
      prime_factor_ge_five (k := k) (by omega) (fun h => h4 (by omega)) (fun h => h6 (by omega))
    exact hdiv p hp hp5 (Dvd.dvd.mul_left hpk 2)
  by_cases h3n : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3n
    obtain ⟨p, hp, hp5, hpk⟩ :=
      prime_factor_ge_five (k := k) (by omega) (fun h => h6 (by omega)) (fun h => h9 (by omega))
    exact hdiv p hp hp5 (Dvd.dvd.mul_left hpk 3)
  obtain ⟨p, hp, hp5, hpk⟩ := prime_factor_ge_five (k := n) (by omega) h2n h3n
  exact hdiv p hp hp5 hpk

end OMA.R_oeis_a281532_R1
