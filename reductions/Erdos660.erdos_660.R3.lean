import FormalConjectures.ErdosProblems.«660»

/-!
# Reduction for Erdős Problem 660

We unconditionally discharge the trivial parameter range `ε ≥ 1` (since `(1 - ε) * (n / 2) ≤ 0`
while `distinctDistances P ≥ 0`). For the non-trivial regime `0 < ε < 1`, we split the
asymptotic vertex count `n` by parity:
* `H1`: even vertex counts `n`,
* `H2`: odd vertex counts `n`.
-/

namespace OMA.R_Erdos660_erdos_660_R3

open scoped EuclideanGeometry

private lemma case_eps_ge_one {ε : ℝ} (hε : 1 ≤ ε) :
    ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → Erdos660.IsPolyhedronVertices P →
      (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ) := by
  refine Filter.Eventually.of_forall fun n P _ _ => ?_
  have h1 : (1 - ε) * ((n : ℝ) / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h2 : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
  linarith

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in Filter.atTop, Even n → ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in Filter.atTop, Odd n → ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

theorem main : H1 → H2 → type_of% @Erdos660.erdos_660 := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · exact case_eps_ge_one hε1
  · have hlt : ε < 1 := lt_of_not_ge hε1
    filter_upwards [h1 ε hε hlt, h2 ε hε hlt] with n hev hodd P hcard hpoly
    rcases Nat.even_or_odd n with hE | hO
    · exact hev hE P hcard hpoly
    · exact hodd hO P hcard hpoly

end OMA.R_Erdos660_erdos_660_R3
