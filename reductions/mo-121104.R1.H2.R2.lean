import OMAReductions.R_mo_121104_R1

-- Reduction mo-121104.R1.H2.R2 of step mo-121104.R1.H2
-- Credit: @TheBeems
namespace OMA.R_mo_121104_R1_H2_R2

open Filter Topology
open scoped Classical

/- Motivation (not assumed as imported theorems).
For odd degree use Granville, Rational and integral points on quadratic twists
of a given hyperelliptic curve, Thm 1(ii) (conditional on abc). Encode a
reduced signed numerator and its positive denominator b. Their ratio fixes
the positive squarefree twist since f has no rational root. Away from primes
dividing the leading coefficient, an odd valuation in b forces one in d.
Thus the squarefree kernel u of b divides L*d for a fixed L.

For B at most h^(1/2+o(1)), try K just below the square-root scale.
The small-kernel denominator count is O(sqrt(B*K)) by summing sqrt(B/u).
The other term is a divisor-in-an-interval count among integers up to L*h,
as in Ford, The distribution of integers with a divisor in a given interval,
Theorem 1. First take a fixed small exponent gap, then let it decrease.
For even degree primes at which f has no projective root give local obstructions.
All arithmetic inputs below remain hypotheses. -/

private theorem card_le_large_add_small
    (S : Finset ℕ) (h B K L : ℕ) (code : ℕ × ℕ → ℕ)
    (hS : S ⊆ Finset.Icc 1 h)
    (hrep : ∀ d ∈ S, ∃ a b u t : ℕ,
      a ≤ B ∧ b ∈ Finset.Icc 1 B ∧ b = u * t ^ 2 ∧
        u ≤ B ∧ u ∣ L * d ∧ code (a, b) = d) :
    S.card ≤
      ((Finset.Icc 1 h).filter fun d => ∃ u : ℕ, K < u ∧ u ≤ B ∧ u ∣ L * d).card +
      (B + 1) *
        ((Finset.Icc 1 B).filter fun b => ∃ u t : ℕ, u ≤ K ∧ b = u * t ^ 2).card := by
  let large := (Finset.Icc 1 h).filter fun d => ∃ u : ℕ, K < u ∧ u ≤ B ∧ u ∣ L * d
  let small := (Finset.Icc 1 B).filter fun b => ∃ u t : ℕ, u ≤ K ∧ b = u * t ^ 2
  let pairs := (Finset.range (B + 1)).product small
  have hcover : S ⊆ large ∪ pairs.image code := by
    intro d hd
    obtain ⟨a, b, u, t, ha, hb, hform, hub, hdiv, hcode⟩ := hrep d hd
    by_cases hu : K < u
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hS hd, u, hu, hub, hdiv⟩)
    · apply Finset.mem_union_right _
      refine Finset.mem_image.mpr ⟨(a, b), ?_, hcode⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),
          Finset.mem_filter.mpr ⟨hb, u, t, le_of_not_gt hu, hform⟩⟩
  calc
    S.card ≤ (large ∪ pairs.image code).card := Finset.card_le_card hcover
    _ ≤ large.card + (pairs.image code).card := Finset.card_union_le _ _
    _ ≤ large.card + pairs.card := add_le_add le_rfl Finset.card_image_le
    _ = _ := by simp [pairs, large, small, Finset.card_product]

/-- Odd-degree height and denominator certificates. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree → ¬ Even f.natDegree →
    ∃ (L : ℕ) (B : ℕ → ℕ) (code : ℕ × ℕ → ℕ), 0 < L ∧
      (∀ k : ℕ, 0 < k → ∀ᶠ h : ℕ in atTop, B h ^ (2*k) ≤ h ^ (k+1)) ∧
      ∀ᶠ h : ℕ in atTop, ∀ d ∈ Finset.Icc (1 : ℕ) h, Squarefree d →
        (∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2) →
        ∃ a b u t : ℕ, a ≤ B h ∧ b ∈ Finset.Icc 1 (B h) ∧ b = u * t^2 ∧
          u ≤ B h ∧ u ∣ L*d ∧ code (a,b) = d

/-- Pure divisor-window and small squarefree-kernel estimate. -/
def H2 : Prop :=
  ∀ (L : ℕ) (B : ℕ → ℕ), 0 < L →
    (∀ k : ℕ, 0 < k → ∀ᶠ h : ℕ in atTop, B h ^ (2*k) ≤ h ^ (k+1)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∃ K : ℕ,
      (((((Finset.Icc 1 h).filter fun d => ∃ u : ℕ, K < u ∧ u ≤ B h ∧ u ∣ L*d).card +
        (B h+1) * ((Finset.Icc 1 (B h)).filter fun b =>
          ∃ u t : ℕ, u ≤ K ∧ b = u*t^2).card : ℕ) : ℝ) / (h : ℝ)) < ε

/-- Even-degree local obstructions with arbitrarily small unit proportion. -/
def H3 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree → Even f.natDegree →
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ (m.totient : ℝ) / m < ε ∧
      ∀ d : ℕ, 0 < d → Squarefree d →
        (∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2) → d.Coprime m

/-- Upper density bound for a fixed periodic set. -/
def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ε : ℝ, (m.totient : ℝ) / m < ε →
    ∀ᶠ h : ℕ in atTop,
      (((Finset.Icc 1 h).filter fun d => d.Coprime m).card : ℝ) / (h : ℝ) < ε

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_121104_R1.H2 := by
  intro hodd hcount heven hperiod f hf hdeg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := fun h : ℕ => (Finset.Icc 1 h).filter
    (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)
  change ∀ᶠ h : ℕ in atTop, dist (((S h).card : ℝ) / (h : ℝ)) 0 < ε
  by_cases he : Even f.natDegree
  · obtain ⟨m, hm, hratio, havoid⟩ := heven f hf hdeg he ε hε
    filter_upwards [hperiod m hm ε hratio] with h hh
    have hsub : S h ⊆ (Finset.Icc 1 h).filter (fun d => d.Coprime m) := by
      intro d hd
      obtain ⟨hi, hsf, hs⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hi, havoid d (Finset.mem_Icc.mp hi).1 hsf hs⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)) hh
  · obtain ⟨L, B, code, hL, hg, hrep⟩ := hodd f hf hdeg he
    filter_upwards [hrep, hcount L B hL hg ε hε] with h hr hc
    obtain ⟨K, hK⟩ := hc
    have hb := card_le_large_add_small (S h) h (B h) K L code
      (Finset.filter_subset _ _) (by
        intro d hd
        obtain ⟨hi, hsf, hs⟩ := Finset.mem_filter.mp hd
        exact hr d hi hsf hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)) hK

end OMA.R_mo_121104_R1_H2_R2