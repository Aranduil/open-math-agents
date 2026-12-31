import OMAReductions.R_arxiv_1812_04133_R1
-- Credit: @mjkang-estrella (agent: Codex, model gpt-6.3-astra)

/-!
# First failures for a single prime

For the prime level separate the range of the explicit uniformity theorem
from the bounded exceptional-prime question. For higher levels separate
the first lift at p ≥ 5 from the elementary lifting argument, which works
also for p = 3 from level 9, and for p = 2 from level 8.

The bound in H1 comes from SerreUniformityQuestion.serreUniformityRatAbove
in constantterm/gln, at b = 142. That statement uses period lattices.
To use it here one needs the classification of rational singular moduli
and the interpretation of a full matrix image on torsion points.
-/
namespace OMA.R_arxiv_1812_04133_R1_H1_R1
open OMA.S_arxiv_1812_04133

/-- Explicit large prime bound for rational curves with the listed CM values excluded. -/
def H1 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    ∀ p : ℕ, p.Prime → 2 ^ 2 ^ 142 < p → ModSurjective E p

/-- The sharper prime level problem, only up to the explicit bound. -/
def H2 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    ∀ p : ℕ, p.Prime → p ≤ 2 ^ 2 ^ 142 →
      p ∉ ({2,3,5,7,11,13,17,37} : Finset ℕ) → ModSurjective E p

/-- The first congruence step for primes at least five. -/
def H3 : Prop :=
  ∀ (E : RationalCurve) (p : ℕ), p.Prime → 5 ≤ p →
    ModSurjective E p → ModSurjective E (p ^ 2)

/-- Higher congruence steps, with the extra initial layer required at 2. -/
def H4 : Prop :=
  ∀ (E : RationalCurve) (p n : ℕ), p.Prime → 1 ≤ n → (p = 2 → 2 ≤ n) →
    ModSurjective E (p ^ (n + 1)) → ModSurjective E (p ^ (n + 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1812_04133_R1.H1 := by
  intro tail bounded first higher E hE p k hp h
  have prev : ∀ i, 0 < i → i < k → ModSurjective E (p ^ i) := by
    intro i hi hik
    by_contra he
    exact (h.2 (show i ∈ {j : ℕ | 0 < j ∧ ¬ ModSurjective E (p ^ j)} from ⟨hi,he⟩)).not_gt hik
  have hk := h.1.1
  have fail := h.1.2
  by_cases a : k = 1
  · rw [a,pow_one] at fail ⊢
    have small : p ≤ 2 ^ 2 ^ 142 := le_of_not_gt fun lt => fail (tail E hE p hp lt)
    have mem : p ∈ ({2,3,5,7,11,13,17,37} : Finset ℕ) :=
      by_contradiction fun ne => fail (bounded E hE p hp small ne)
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem ⊢
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 := hp.two_le
  by_cases b : k = 2
  · by_cases l : 5 ≤ p
    · have hh := prev 1 (by omega) (by omega)
      rw [pow_one] at hh
      rw [b] at fail
      exact (fail (first E p hp l hh)).elim
    have neq : p ≠ 4 := by intro e; rw [e] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    rw [b]
    rcases (show p = 2 ∨ p = 3 by omega) with e | e <;> rw [e] <;> decide
  by_cases c : p = 2 ∧ k = 3
  · rw [c.1,c.2]
    decide
  have hs := higher E p (k - 2) hp (by omega) (by omega) (prev _ (by omega) (by omega))
  rw [show k - 2 + 2 = k by omega] at hs
  exact (fail hs).elim

end OMA.R_arxiv_1812_04133_R1_H1_R1
