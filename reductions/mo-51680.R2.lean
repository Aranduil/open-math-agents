import OMAStatements.S_mo_51680

namespace OMA.R_mo_51680_R2
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMapWOT

def H1 : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) [Nontrivial M]
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ), (∀ a b : M.toStarSubalgebra, τ (a*b) = τ (b*a)) →
    (∀ C : ℝ, Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
      τ ⟨a.val.toCLM,a.property.1⟩)) →
    (∀ a : M.toStarSubalgebra, τ (star a*a) = 0 → a = 0) → τ 1 = 1 →
    (∀ z∈M, z∈Set.centralizer (M : Set (H →L[ℂ] H)) → ∃ c : ℂ, z=c • (1 : H →L[ℂ] H)) →
    (∀ p∈M, IsStarProjection p → p≠0 →
      ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≠p ∧ q≤p) →
    ∀ (h : ℕ), 1 ≤ h → ∀ (Y : H →L[ℂ] H) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)),
    (∀ i j, X i j ∈ M) →
    let f := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => H)).symm.toContinuousLinearMap
    let π := PiLp.proj 2 (fun _ : Fin h => H) (𝕜 := ℂ)
    let D := f.comp (ContinuousLinearMap.pi (fun i => Y.comp (π i)))
    let B := f.comp (ContinuousLinearMap.pi (fun i => ∑ j : Fin h, (X i j).comp (π j)))
    ‖D*B-B*D‖ ≤ (3122 * sSup {r : ℝ | ∃ a : H →L[ℂ] H, a ∈ M ∧ ‖a‖ ≤ 1 ∧ r = ‖Y*a-a*Y‖}) * ‖B‖

def H2 : Prop :=
  (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) [Nontrivial M]
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ), (∀ a b : M.toStarSubalgebra, τ (a*b) = τ (b*a)) →
    (∀ C : ℝ, Continuous (fun a : {T : H →WOT[ℂ] H // T.toCLM∈M ∧ ‖T.toCLM‖≤C} =>
      τ ⟨a.val.toCLM,a.property.1⟩)) →
    (∀ a : M.toStarSubalgebra, τ (star a*a) = 0 → a = 0) → τ 1 = 1 →
    (∀ z∈M, z∈Set.centralizer (M : Set (H →L[ℂ] H)) → ∃ c : ℂ, z=c • (1 : H →L[ℂ] H)) →
    (∀ p∈M, IsStarProjection p → p≠0 →
      ∃ q∈M, IsStarProjection q ∧ q≠0 ∧ q≠p ∧ q≤p) →
    ∀ (h : ℕ), 1 ≤ h → ∀ (Y : H →L[ℂ] H) (X : Matrix (Fin h) (Fin h) (H →L[ℂ] H)),
    (∀ i j, X i j ∈ M) →
    let f := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => H)).symm.toContinuousLinearMap
    let π := PiLp.proj 2 (fun _ : Fin h => H) (𝕜 := ℂ)
    let D := f.comp (ContinuousLinearMap.pi (fun i => Y.comp (π i)))
    let B := f.comp (ContinuousLinearMap.pi (fun i => ∑ j : Fin h, (X i j).comp (π j)))
    ‖D*B-B*D‖ ≤ (3122 * sSup {r : ℝ | ∃ a : H →L[ℂ] H, a ∈ M ∧ ‖a‖ ≤ 1 ∧ r = ‖Y*a-a*Y‖}) * ‖B‖) →
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H),
    ∃ T : H →L[ℂ] H, T ∈ M.commutant ∧ ‖Y-T‖ ≤ 9368 * sSup {r : ℝ | ∃ a : H →L[ℂ] H, a ∈ M ∧ ‖a‖ ≤ 1 ∧ r = ‖Y*a-a*Y‖}

def H3 : Prop :=
  (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Y : H →L[ℂ] H),
    ∃ T : H →L[ℂ] H, T ∈ M.commutant ∧ ‖Y-T‖ ≤ 9368 * sSup {r : ℝ | ∃ a : H →L[ℂ] H, a ∈ M ∧ ‖a‖ ≤ 1 ∧ r = ‖Y*a-a*Y‖}) →
  ∀ (G : Type) [Group G] [Countable G]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H), (∀ g x, lam g (b x) = b (g * x)) →
    (∃ C : ℝ, 0 < C ∧ ∀ T : H →L[ℂ] H,
      Metric.infDist T {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} ≤
        C * ⨆ g, ‖lam g * T - T * lam g‖) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ), 0 < k →
    let E := lp (fun _ : G => EuclideanSpace ℂ (Fin k)) 2
    ∀ U : G →* (E →L[ℂ] E), (∀ g ξ x, U g ξ x = ξ (g⁻¹*x)) →
    ∀ T : E →L[ℂ] E, (∀ g, ‖T - U g * T * U g⁻¹‖ ≤ 100) →
      ∃ S : E →L[ℂ] E, (∀ g, Commute S (U g)) ∧ ‖T-S‖ ≤ c

def H4 : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
  (∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ), 0 < k →
    let E := lp (fun _ : G => EuclideanSpace ℂ (Fin k)) 2
    ∀ U : G →* (E →L[ℂ] E), (∀ g ξ x, U g ξ x = ξ (g⁻¹*x)) →
    ∀ T : E →L[ℂ] E, (∀ g, ‖T - U g * T * U g⁻¹‖ ≤ 100) →
      ∃ S : E →L[ℂ] E, (∀ g, Commute S (U g)) ∧ ‖T-S‖ ≤ c) → OMA.S_mo_51680.Amenable G

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_51680.main := by
  rintro h₁ h₂ h₃ h₄ G _ _ H _ _ _ b lam hl bd
  exact h₄ G (h₃ (h₂ h₁) G H b lam hl bd)
end OMA.R_mo_51680_R2
