import OMAStatements.S_oeis_a065376

-- Reduction of the prime-plus-square conjecture to two residue classes modulo three.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a065376_R1

/-- Above the checked range, the class 1 modulo 3 needs only roots divisible by 6. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 8000 < q → q % 3 = 1 →
  (∀ k : ℕ, 0 < k → q ≠ 2 + k ^ 2 ∧ q ≠ 3 + k ^ 2) →
  ∃ j : ℕ, 0 < j ∧ (q - (6 * j) ^ 2).Prime

/-- Above the checked range, the class 2 modulo 3 needs only even roots. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 8000 < q → q % 3 = 2 →
  (∀ k : ℕ, 0 < k → q ≠ 2 + k ^ 2) →
  ∃ j : ℕ, 0 < j ∧ (q - (2 * j) ^ 2).Prime

open OMA.S_oeis_a065376

private theorem term_of_remainder {q k : ℕ} (hq : q.Prime) (hk : 0 < k)
    (hp : (q - k ^ 2).Prime) : IsTerm q := by
  have hp2 := hp.two_le
  exact ⟨hq, q - k ^ 2, k, hp, hk, by omega⟩

set_option maxHeartbeats 4000000 in
private theorem initial_interval (q : ℕ) (hq : q.Prime) (hlo : 7549 < q) (hhi : q ≤ 8000) :
    IsTerm q := by
  interval_cases q <;> first
    | (norm_num1 at hq; done)
    | (refine term_of_remainder (k := 6) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 2) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 12) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 18) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 4) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 10) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 8) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 30) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 36) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 42) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 54) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 84) hq (by decide) ?_; norm_num1; done)
    | (refine term_of_remainder (k := 48) hq (by decide) ?_; norm_num1; done)

private theorem root_even {q p k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : q = p + k ^ 2) : k % 2 = 0 := by
  have hqo := hq.eq_two_or_odd.resolve_left hq2
  have hpo := hp.eq_two_or_odd.resolve_left hp2
  have hsquare : k ^ 2 % 2 = 0 := by omega
  by_contra h
  have hk : k % 2 = 1 := by omega
  rw [pow_two, Nat.mul_mod, hk] at hsquare
  omega

private theorem root_multiple_three {q p k : ℕ} (hq3 : q % 3 = 1)
    (hp : p.Prime) (hp3 : p ≠ 3) (he : q = p + k ^ 2) : k % 3 = 0 := by
  have hpnz : p % 3 ≠ 0 := by
    intro hpmod
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hpmod
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hres : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hres with hk | hk | hk
  · exact hk
  all_goals
    exfalso
    have hsquare : k ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hk]
    omega

private theorem prime_residue_three {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) :
    q % 3 = 1 ∨ q % 3 = 2 := by
  have hn : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
  omega

theorem split_iff : (type_of% @OMA.S_oeis_a065376.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro q hq hlarge hq3 hsmall
      obtain ⟨_, p, k, hp, hk, he⟩ := h q hq (by omega)
      have hp2 : p ≠ 2 := by intro h2; exact (hsmall k hk).1 (h2 ▸ he)
      have hp3 : p ≠ 3 := by intro h3; exact (hsmall k hk).2 (h3 ▸ he)
      have heven := root_even hq (by omega) hp hp2 he
      have hthree := root_multiple_three hq3 hp hp3 he
      have hk6 : k = 6 * (k / 6) := by omega
      have hr : q - k ^ 2 = p := by omega
      exact ⟨k / 6, by omega, by rwa [← hk6, hr]⟩
    · intro q hq hlarge _ hsmall
      obtain ⟨_, p, k, hp, hk, he⟩ := h q hq (by omega)
      have hp2 : p ≠ 2 := by intro h2; exact hsmall k hk (h2 ▸ he)
      have heven := root_even hq (by omega) hp hp2 he
      have hk2 : k = 2 * (k / 2) := by omega
      have hr : q - k ^ 2 = p := by omega
      exact ⟨k / 2, by omega, by rwa [← hk2, hr]⟩
  · rintro ⟨h1, h2⟩ q hq hlo
    by_cases hhi : q ≤ 8000
    · exact initial_interval q hq hlo hhi
    by_cases htwo : ∃ k : ℕ, 0 < k ∧ q = 2 + k ^ 2
    · obtain ⟨k, hk, he⟩ := htwo
      exact ⟨hq, 2, k, Nat.prime_two, hk, he⟩
    have hn2 (k : ℕ) (hk : 0 < k) : q ≠ 2 + k ^ 2 := fun h => htwo ⟨k, hk, h⟩
    rcases prime_residue_three hq (by omega) with hq1 | hq2
    · by_cases hthree : ∃ k : ℕ, 0 < k ∧ q = 3 + k ^ 2
      · obtain ⟨k, hk, he⟩ := hthree
        exact ⟨hq, 3, k, Nat.prime_three, hk, he⟩
      obtain ⟨j, hj, hp⟩ := h1 q hq (by omega) hq1
        (fun k hk => ⟨hn2 k hk, fun he => hthree ⟨k, hk, he⟩⟩)
      exact term_of_remainder hq (by omega) hp
    · obtain ⟨j, hj, hp⟩ := h2 q hq (by omega) hq2 hn2
      exact term_of_remainder hq (by omega) hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065376.main := by
  intro h1 h2
  exact split_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a065376_R1
