import OMAStatements.S_oeis_a172271

-- Reduction oeis-a172271.R1 of A172271: Smaller member p of a twin prime pair (p,p+2) with a cube sum N^3.
-- Credit: @Nocitule
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Reparametrisation: p + (p + 2) = N ^ 3 forces N even, N = 2m, hence
-- p = 4m^3 - 1 and p + 2 = 4m^3 + 1. Mod 3, 4m^3 - 1 and 4m^3 + 1 are
-- m - 1 and m + 1 respectively, so apart from m = 1 every admissible m
-- is a multiple of 3. We split those m by parity into the two residue
-- classes mod 6; each hypothesis is the Schinzel/Bunyakovsky statement
-- for the pair of cubic polynomials 4m^3 - 1, 4m^3 + 1 restricted to one
-- class. Either hypothesis alone implies the target; both are stated so
-- the two classes can be attacked independently.

namespace OMA.R_oeis_a172271_R1

/-- Infinitely many `m % 6 = 0` with `4m^3 - 1` and `4m^3 + 1` prime. -/
def H1 : Prop :=
  Set.Infinite {m : ℕ | m % 6 = 0 ∧ (4 * m ^ 3 - 1).Prime ∧ (4 * m ^ 3 + 1).Prime}

/-- Infinitely many `m % 6 = 3` with `4m^3 - 1` and `4m^3 + 1` prime. -/
def H2 : Prop :=
  Set.Infinite {m : ℕ | m % 6 = 3 ∧ (4 * m ^ 3 - 1).Prime ∧ (4 * m ^ 3 + 1).Prime}

private lemma term_of (m : ℕ) (hm : 1 ≤ m)
    (h1 : (4 * m ^ 3 - 1).Prime) (h2 : (4 * m ^ 3 + 1).Prime) :
    OMA.S_oeis_a172271.T (4 * m ^ 3 - 1) := by
  refine ⟨h1, ?_, 2 * m, ?_⟩
  · have h : 1 ≤ 4 * m ^ 3 := by have := pow_pos (show 0 < m by omega) 3; omega
    have he : 4 * m ^ 3 - 1 + 2 = 4 * m ^ 3 + 1 := by omega
    rw [he]; exact h2
  · have h : 1 ≤ 4 * m ^ 3 := by have := pow_pos (show 0 < m by omega) 3; omega
    have he : 4 * m ^ 3 - 1 + (4 * m ^ 3 - 1 + 2) = 8 * m ^ 3 := by omega
    rw [he]; ring

private lemma infinite_of {s : Set ℕ}
    (hs : Set.Infinite s)
    (hpos : ∀ m ∈ s, 1 ≤ m)
    (hprime : ∀ m ∈ s, (4 * m ^ 3 - 1).Prime ∧ (4 * m ^ 3 + 1).Prime) :
    Set.Infinite {p : ℕ | OMA.S_oeis_a172271.T p} := by
  apply Set.Infinite.mono _ (hs.image (f := fun m => 4 * m ^ 3 - 1) ?_)
  · rintro p ⟨m, hm, rfl⟩
    exact term_of m (hpos m hm) (hprime m hm).1 (hprime m hm).2
  · intro a ha b hb hab
    simp only at hab
    have ha1 : 1 ≤ a := hpos a ha
    have hb1 : 1 ≤ b := hpos b hb
    have h3 : a ^ 3 = b ^ 3 := by
      have h1 : 1 ≤ 4 * a ^ 3 := by have := pow_pos (show 0 < a by omega) 3; omega
      have h2 : 1 ≤ 4 * b ^ 3 := by have := pow_pos (show 0 < b by omega) 3; omega
      omega
    exact pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) h3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a172271.main := by
  intro h1 _h2
  apply infinite_of h1
  · rintro m ⟨hm, hp, -⟩
    by_contra hlt
    interval_cases m
    exact Nat.not_prime_zero hp
  · rintro m ⟨-, hp, hq⟩
    exact ⟨hp, hq⟩

end OMA.R_oeis_a172271_R1
