import OMAReductions.R_mo_291268_R1


namespace StableTower

open WeierstrassCurve (Affine)
open Classical

private abbrev Ω := AlgebraicClosure ℚ
private abbrev SubfieldQ := IntermediateField ℚ Ω

/-- All five Weierstrass coefficients are in the given intermediate field. -/
def coefficientsIn (W : WeierstrassCurve Ω) (L : SubfieldQ) : Prop :=
  W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L

/-- Every affine solution with coordinates in `K` has both coordinates in `L`. -/
def pointsIn (W : WeierstrassCurve Ω) (K L : SubfieldQ) : Prop :=
  ∀ ⦃x y : Ω⦄, x ∈ K → y ∈ K → W.toAffine.Equation x y → x ∈ L ∧ y ∈ L

theorem coefficientsIn_baseChange {K : SubfieldQ} (E : WeierstrassCurve K) :
    coefficientsIn (E.baseChange Ω) K :=
  ⟨E.a₁.property, E.a₂.property, E.a₃.property, E.a₄.property, E.a₆.property⟩

theorem isElliptic_baseChange_closure {K : SubfieldQ} (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.baseChange Ω).IsElliptic :=
  show (E.map (algebraMap K Ω)).IsElliptic from inferInstance

/-- The curve over `L` with the given coefficients in the fixed algebraic closure. -/
def descendCurve (W : WeierstrassCurve Ω) (L : SubfieldQ)
    (hc : coefficientsIn W L) : WeierstrassCurve L :=
  ⟨⟨W.a₁, hc.1⟩, ⟨W.a₂, hc.2.1⟩, ⟨W.a₃, hc.2.2.1⟩, ⟨W.a₄, hc.2.2.2.1⟩,
    ⟨W.a₆, hc.2.2.2.2⟩⟩

@[simp]
theorem descendCurve_baseChange (W : WeierstrassCurve Ω) (L : SubfieldQ)
    (hc : coefficientsIn W L) : (descendCurve W L hc).baseChange Ω = W :=
  rfl

theorem descendCurve_isElliptic (W : WeierstrassCurve Ω) [W.IsElliptic]
    (L : SubfieldQ) (hc : coefficientsIn W L) : (descendCurve W L hc).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  intro hΔ
  have h := W.isUnit_Δ.ne_zero
  rw [← descendCurve_baseChange W L hc, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_Δ, hΔ, map_zero] at h
  exact h rfl

@[simp]
theorem descendCurve_map_of_le {L K : SubfieldQ} (hLK : L ≤ K) (E : WeierstrassCurve K)
    (hc : coefficientsIn (E.baseChange Ω) L) :
    (descendCurve (E.baseChange Ω) L hc).map (IntermediateField.inclusion hLK).toRingHom = E :=
  rfl

/-- The inclusion into the algebraic closure on affine point groups. -/
noncomputable def pointsToClosure {K : SubfieldQ} (E : WeierstrassCurve K) :
    E.toAffine.Point →+ (E.baseChange Ω).toAffine.Point :=
  Affine.Point.baseChange (W' := E.toAffine) K Ω

theorem pointsToClosure_injective {K : SubfieldQ} (E : WeierstrassCurve K) :
    Function.Injective (pointsToClosure E) :=
  Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId K Ω)

theorem equation_baseChange_iff {K : SubfieldQ} (E : WeierstrassCurve K) (x y : K) :
    (E.baseChange Ω).toAffine.Equation (x : Ω) (y : Ω) ↔ E.toAffine.Equation x y :=
  E.toAffine.map_equation K.val.injective x y

/-- The inclusion on affine point groups along an inclusion of intermediate fields. -/
noncomputable def pointsMapOfLE {L K : SubfieldQ} (hLK : L ≤ K) (D : WeierstrassCurve L) :
    D.toAffine.Point →+ (D.map (IntermediateField.inclusion hLK).toRingHom).toAffine.Point :=
  letI : Algebra L K := (IntermediateField.inclusion hLK).toAlgebra
  Affine.Point.baseChange (W' := D.toAffine) L K

theorem pointsMapOfLE_injective {L K : SubfieldQ} (hLK : L ≤ K) (D : WeierstrassCurve L) :
    Function.Injective (pointsMapOfLE hLK D) := by
  let : Algebra L K := (IntermediateField.inclusion hLK).toAlgebra
  exact Affine.Point.map_injective (W' := D.toAffine) (Algebra.ofId L K)

/-- Surjectivity of the map on point groups is equivalent to coordinate descent in `Ω`. -/
theorem pointsMapOfLE_surjective_iff {L K : SubfieldQ} (hLK : L ≤ K)
    (D : WeierstrassCurve L) [D.IsElliptic] :
    Function.Surjective (pointsMapOfLE hLK D) ↔ pointsIn (D.baseChange Ω) K L := by
  let i := IntermediateField.inclusion hLK
  let E := D.map i.toRingHom
  have heq (x y : K) :
      (D.baseChange Ω).toAffine.Equation (x : Ω) (y : Ω) ↔ E.toAffine.Equation x y :=
    equation_baseChange_iff E x y
  constructor
  · intro hs x y hx hy h
    have hn : E.toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      E.toAffine.equation_iff_nonsingular.mp ((heq ⟨x, hx⟩ ⟨y, hy⟩).mp h)
    obtain ⟨P, hP⟩ := hs (.some ⟨x, hx⟩ ⟨y, hy⟩ hn)
    cases P with
    | zero => cases hP
    | some u v huv =>
      have hxy : i u = ⟨x, hx⟩ ∧ i v = ⟨y, hy⟩ := Affine.Point.some.inj hP
      have hxu : (u : Ω) = x := congrArg Subtype.val hxy.1
      have hyv : (v : Ω) = y := congrArg Subtype.val hxy.2
      exact ⟨hxu ▸ u.property, hyv ▸ v.property⟩
  · intro hp P
    cases P with
    | zero => exact ⟨.zero, rfl⟩
    | some x y hn =>
      have hxy := hp x.property y.property ((heq x y).mpr hn.1)
      let u : L := ⟨x, hxy.1⟩
      let v : L := ⟨y, hxy.2⟩
      have huv : D.toAffine.Nonsingular u v :=
        (D.toAffine.map_nonsingular i.injective u v).mp hn
      exact ⟨.some u v huv, rfl⟩

/-- The map from the points of the descended curve over `L` to the original points over `K`. -/
noncomputable def descendedPointsMap {L K : SubfieldQ} (hLK : L ≤ K) (E : WeierstrassCurve K)
    (hc : coefficientsIn (E.baseChange Ω) L) :
    (descendCurve (E.baseChange Ω) L hc).toAffine.Point →+ E.toAffine.Point :=
  pointsMapOfLE hLK (descendCurve (E.baseChange Ω) L hc)

theorem descendedPointsMap_surjective_iff {L K : SubfieldQ} (hLK : L ≤ K)
    (E : WeierstrassCurve K) [E.IsElliptic] (hc : coefficientsIn (E.baseChange Ω) L) :
    Function.Surjective (descendedPointsMap hLK E hc) ↔ pointsIn (E.baseChange Ω) K L := by
  have := isElliptic_baseChange_closure E
  have := descendCurve_isElliptic (E.baseChange Ω) L hc
  exact pointsMapOfLE_surjective_iff hLK (descendCurve (E.baseChange Ω) L hc)

/-- Finite generation descends from the Mordell–Weil theorem for the finite field `L`. -/
theorem fg_of_pointsIn
    (mw : ∀ (L : SubfieldQ), FiniteDimensional ℚ L →
      ∀ (D : WeierstrassCurve L), D.IsElliptic → AddGroup.FG D.toAffine.Point)
    {K L : SubfieldQ} (hLK : L ≤ K) (hL : FiniteDimensional ℚ L)
    (E : WeierstrassCurve K) [E.IsElliptic] (hc : coefficientsIn (E.baseChange Ω) L)
    (hp : pointsIn (E.baseChange Ω) K L) : AddGroup.FG E.toAffine.Point := by
  have := isElliptic_baseChange_closure E
  have : (descendCurve (E.baseChange Ω) L hc).IsElliptic :=
    descendCurve_isElliptic (E.baseChange Ω) L hc
  have : AddGroup.FG (descendCurve (E.baseChange Ω) L hc).toAffine.Point :=
    mw L hL (descendCurve (E.baseChange Ω) L hc) inferInstance
  exact AddGroup.fg_of_surjective ((descendedPointsMap_surjective_iff hLK E hc).mpr hp)

end StableTower

open Classical in
theorem OMA.solution : OMA.R_mo_291268_R1.H2 := by
  intro mw K L hLK hL E hE W hc hp
  exact StableTower.fg_of_pointsIn mw hLK hL E hc hp
