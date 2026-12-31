import OMAStatements.S_arxiv_2408_13477

-- Reduction arxiv-2408.13477.R1 of On the set of stable primes for postcritically infinite maps over number fields
-- Credit: @adavidzh

namespace OMA.R_arxiv_2408_13477_R1
open OMA.S_arxiv_2408_13477
open Filter NumberField
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Polynomial K), Nonempty K → HasWanderingCriticalPoint f →
      ∃ (c : 𝓞 K) (g : Polynomial (𝓞 K)), c ≠ 0 ∧
        g.map (algebraMap (𝓞 K) K) = Polynomial.C (algebraMap (𝓞 K) K c) * f ∧
        Tendsto (fun X : ℕ =>
          (Nat.card {P : primeIdealsBelow K X // IsStableAt f c g P.val} : ℝ) /
          (Nat.card (primeIdealsBelow K X) : ℝ)) atTop (𝓝 0)

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Polynomial K), ¬ Nonempty K → HasWanderingCriticalPoint f →
      ∃ (c : 𝓞 K) (g : Polynomial (𝓞 K)), c ≠ 0 ∧
        g.map (algebraMap (𝓞 K) K) = Polynomial.C (algebraMap (𝓞 K) K c) * f ∧
        Tendsto (fun X : ℕ =>
          (Nat.card {P : primeIdealsBelow K X // IsStableAt f c g P.val} : ℝ) /
          (Nat.card (primeIdealsBelow K X) : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2408_13477.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 f
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 f hc
  · exact @h2 K _inst1 _inst2 f hc

end OMA.R_arxiv_2408_13477_R1
