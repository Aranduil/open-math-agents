import OMAStatements.S_oeis_a107926

-- Credit: @manolosake
-- The observation in OEIS A107926 is due to Robert G. Wilson v.
-- The two equivalences isolate the exact obstructions, including the empty-set
-- convention for center. In particular, existence is needed only at multiples
-- of three. At these indices the inner offsets can be sieved modulo six.

namespace OMA.R_oeis_a107926_R2

open OMA.S_oeis_a107926

/-- Away from multiples of three, the only possible bad center is i + 3.
It is excluded exactly by a Goldbach representation avoiding 2 and 3. -/
def H1 : Prop :=
  ∀ i : ℕ, 2 ≤ i → ¬ 3 ∣ i →
    (3 ∣ center i ↔ ((2 * i + 3).Prime →
      ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ 3 < x ∧ x ≤ y ∧ x + y = 2 * i + 6))

/-- At i = 3n, existence is equivalent to finding a prime pair of gap 6n
with no inward shift by a positive multiple of six up to the midpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (¬ 3 ∣ center (3 * n) ↔
      ∃ q : ℕ, q.Prime ∧ (q + 6 * n).Prime ∧
        ∀ j : ℕ, 0 < j → 2 * j ≤ n → ¬ ((q + 6 * j).Prime ∧ (q + 6 * (n - j)).Prime))

/-- Restricted Goldbach problem for even numbers three above a prime. -/
def H3 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p.Prime →
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ 3 < x ∧ x ≤ y ∧ x + y = p + 3

/-- Existence of the sieved pair in a single residue class modulo six. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ q : ℕ, q.Prime ∧ (q + 6 * n).Prime ∧
      ∀ j : ℕ, 0 < j → 2 * j ≤ n → ¬ ((q + 6 * j).Prime ∧ (q + 6 * (n - j)).Prime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a107926.main := by
  intro h₁ h₂ h₃ h₄ i hi
  have scale : 6 ∣ a i ↔ 3 ∣ center i := by unfold a; omega
  rw [scale]
  constructor
  · intro h
    have hi' : 2 ≤ i := by omega
    apply (h₁ i hi' h).mpr
    intro hp
    exact h₃ (2 * i + 3) (by omega) hp
  · rintro ⟨n, rfl⟩
    by_cases hn : 0 < n
    · exact (h₂ n hn).mpr (h₄ n hn)
    have hz : 3 * n = 0 := by omega
    rw [hz]
    have hzero : center 0 = 2 := by
      unfold center
      have htwo : 2 ∈ {c : ℕ | 0 ≤ c ∧ (c - 0).Prime ∧ (c + 0).Prime ∧
          ∀ m < 0, ¬ ((c - m).Prime ∧ (c + m).Prime)} :=
        ⟨by decide, Nat.prime_two, Nat.prime_two, by simp⟩
      exact le_antisymm (Nat.sInf_le htwo)
        (le_csInf ⟨2, htwo⟩ (fun c hc => hc.2.2.1.two_le))
    rw [hzero]
    decide

end OMA.R_oeis_a107926_R2
