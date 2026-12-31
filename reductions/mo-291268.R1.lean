import OMAStatements.S_mo_291268

/-! Construct a tower which stabilizes the rational points of successively more curves.
The remaining arithmetic questions only involve number fields. -/
namespace OMA.R_mo_291268_R1
open Classical

/-- Diagonalize simultaneous finite-family stability to an infinite field. -/
def H1 : Prop :=
  (∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ L →
    ∀ Ws : Finset (WeierstrassCurve (AlgebraicClosure ℚ)),
      ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ), L < M ∧ FiniteDimensional ℚ M ∧
        ∀ W ∈ Ws, W.IsElliptic → (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) →
          ∀ ⦃x y : AlgebraicClosure ℚ⦄, x ∈ M → y ∈ M →
        W.toAffine.Equation x y → x ∈ L ∧ y ∈ L) →
  ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), ¬ FiniteDimensional ℚ K ∧
    ∀ W : WeierstrassCurve (AlgebraicClosure ℚ), (W.a₁ ∈ K ∧ W.a₂ ∈ K ∧ W.a₃ ∈ K ∧ W.a₄ ∈ K ∧ W.a₆ ∈ K) → W.IsElliptic →
      ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ K ∧ FiniteDimensional ℚ L ∧
        (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) ∧ ∀ ⦃x y : AlgebraicClosure ℚ⦄, x ∈ K → y ∈ K →
        W.toAffine.Equation x y → x ∈ L ∧ y ∈ L

/-- Finite generation descends from a finite field of definition capturing all points. -/
def H2 : Prop :=
  (∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ L →
    ∀ D : WeierstrassCurve L, D.IsElliptic → AddGroup.FG D.toAffine.Point) →
  ∀ K L : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ K → FiniteDimensional ℚ L →
    ∀ E : WeierstrassCurve K, E.IsElliptic →
    let W := E.baseChange (AlgebraicClosure ℚ)
    (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) → (∀ ⦃x y : AlgebraicClosure ℚ⦄, x ∈ K → y ∈ K →
        W.toAffine.Equation x y → x ∈ L ∧ y ∈ L) → AddGroup.FG E.toAffine.Point

/-- Ordinary Mordell–Weil over the number fields in the fixed algebraic closure. -/
def H3 : Prop :=
  ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ L →
    ∀ D : WeierstrassCurve L, D.IsElliptic → AddGroup.FG D.toAffine.Point

/-- Simultaneous Diophantine stability for a finite family in a proper finite extension. -/
def H4 : Prop :=
  ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ L →
    ∀ Ws : Finset (WeierstrassCurve (AlgebraicClosure ℚ)),
      ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ), L < M ∧ FiniteDimensional ℚ M ∧
        ∀ W ∈ Ws, W.IsElliptic → (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) →
          ∀ ⦃x y : AlgebraicClosure ℚ⦄, x ∈ M → y ∈ M →
        W.toAffine.Equation x y → x ∈ L ∧ y ∈ L

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_291268.main := by
  intro diagonal descend mw step
  obtain ⟨K, hInfinite, hK⟩ := diagonal step
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  refine ⟨K, inferInstance, inferInstance, Algebra.IsAlgebraic.tower_bot ℚ K (AlgebraicClosure ℚ), hInfinite, ?_⟩
  intro E hE
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hW : W.IsElliptic := show (E.map (algebraMap K (AlgebraicClosure ℚ))).IsElliptic from inferInstance
  obtain ⟨L, hLK, hL, hc, hp⟩ := hK W
    ⟨E.a₁.property, E.a₂.property, E.a₃.property, E.a₄.property, E.a₆.property⟩ hW
  have heq : (fun a b : K => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq K) := Subsingleton.elim _ _
  rw [heq]
  exact descend mw K L hLK hL E hE hc hp

end OMA.R_mo_291268_R1
