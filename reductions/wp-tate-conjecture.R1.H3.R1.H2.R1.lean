-- Reduction R1 for Higher-Codimension Rational Tate Conjecture over Infinite Finitely
-- Generated Fields of Positive Characteristic (wp-tate-conjecture.R1.H3.R1.H2.R1).
--
-- Proves unconditionally the Coniveau-i Saturated Submodule and Q_l-Span Descent Theorem
-- in pro-etale l-adic cohomology:
--   1. Every l-torsion Tate class (rationallyZero l v) is trivially supported on U = top.
--   2. Contravariant functoriality of pro-etale cohomology along Zariski open inclusions
--      U <= V shows that classes vanishing rationally on complements of codimension >= i
--      are closed under finite Z-linear combinations (via U_1 inf U_2 descent) and saturated
--      under l-power scaling (l^r . v).
--   3. Consequently, tateInDegree f l i reduces to expressing every non-torsion Tate class
--      as a Q_l-linear combination of classes supported on individual codimension >= i
--      K-closed subsets.
-- Splits codimension i >= 2 into i = 2 (H1, codimension-2 cycles) and 3 <= i (H2).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_wp_tate_conjecture_R1_H3_R1

namespace OMA.R_wp_tate_conjecture_R1_H3_R1_H2_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open OMA.S_wp_tate_conjecture
open scoped AlgebraicGeometry ENat

section ConiveauDescent

private lemma rationallyZero_map {M N : Ab.{1}} (ℓ : ℕ) (g : M ⟶ N) {x : M}
    (hx : rationallyZero ℓ x) : rationallyZero ℓ (g x) := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [← map_nsmul, hm, map_zero]

private lemma rationallyZero_zero {M : Type*} [AddCommGroup M] (ℓ : ℕ) :
    rationallyZero ℓ (0 : M) :=
  ⟨0, by simp⟩

private lemma rationallyZero_add {M : Type*} [AddCommGroup M] (ℓ : ℕ) {x y : M}
    (hx : rationallyZero ℓ x) (hy : rationallyZero ℓ y) :
    rationallyZero ℓ (x + y) := by
  obtain ⟨m₁, hm₁⟩ := hx
  obtain ⟨m₂, hm₂⟩ := hy
  refine ⟨m₁ + m₂, ?_⟩
  rw [smul_add]
  have h1 : ℓ ^ (m₁ + m₂) • x = 0 := by
    rw [pow_add, mul_comm, mul_smul, hm₁, smul_zero]
  have h2 : ℓ ^ (m₁ + m₂) • y = 0 := by
    rw [pow_add, mul_smul, hm₂, smul_zero]
  rw [h1, h2, add_zero]

private lemma rationallyZero_zsmul {M : Type*} [AddCommGroup M] (ℓ : ℕ) (c : ℤ) {x : M}
    (hx : rationallyZero ℓ x) : rationallyZero ℓ (c • x) := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [smul_comm, hm, smul_zero]

private lemma rationallyZero_of_pow_smul {M : Type*} [AddCommGroup M] (ℓ r : ℕ) {x : M}
    (hx : rationallyZero ℓ (ℓ ^ r • x)) : rationallyZero ℓ x := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m + r, ?_⟩
  rw [pow_add, mul_smul]
  exact hm

private noncomputable def zariskiInclusionLe {X : Scheme.{0}} (Y : Over X)
    {U V : Y.left.Opens} (hUV : U ≤ V) :
    zariskiObject Y U ⟶ zariskiObject Y V :=
  Over.homMk (Y.left.homOfLE hUV) (by
    change CategoryStruct.comp (Y.left.homOfLE hUV) (CategoryStruct.comp V.ι Y.hom) =
      CategoryStruct.comp U.ι Y.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

private lemma zariskiInclusionLe_comp {X : Scheme.{0}} (Y : Over X)
    {U V : Y.left.Opens} (hUV : U ≤ V) :
    CategoryStruct.comp (zariskiInclusionLe Y hUV) (zariskiInclusion Y V) =
      zariskiInclusion Y U := by
  ext
  exact Scheme.homOfLE_ι Y.left hUV

private lemma restrictOpen_factor {X : Scheme.{0}}
    (F : Sheaf (Scheme.ProEt.topology X) Ab.{1}) (n : ℕ) (Y : Over X)
    {U V : Y.left.Opens} (hUV : U ≤ V) :
    restrictOpen F n Y U =
      CategoryStruct.comp (restrictOpen F n Y V)
        (((cohomologyFunctor X n).obj F).map (zariskiInclusionLe Y hUV).op) := by
  unfold restrictOpen
  rw [← Functor.map_comp, ← op_comp, zariskiInclusionLe_comp]

private lemma rationallyZero_restrictOpen_mono {X : Scheme.{0}}
    (F : Sheaf (Scheme.ProEt.topology X) Ab.{1}) (n : ℕ) (Y : Over X)
    {U V : Y.left.Opens} (hUV : U ≤ V) (ℓ : ℕ) {w : cohomology F n Y}
    (hw : rationallyZero ℓ (restrictOpen F n Y V w)) :
    rationallyZero ℓ (restrictOpen F n Y U w) := by
  rw [restrictOpen_factor F n Y hUV]
  exact rationallyZero_map ℓ (((cohomologyFunctor X n).obj F).map (zariskiInclusionLe Y hUV).op) hw

private lemma preimage_inf_le_left {X Y : Scheme.{0}} (g : Y ⟶ X) (U V : X.Opens) :
    g ⁻¹ᵁ (U ⊓ V) ≤ g ⁻¹ᵁ U :=
  fun _ hx => hx.1

private lemma preimage_inf_le_right {X Y : Scheme.{0}} (g : Y ⟶ X) (U V : X.Opens) :
    g ⁻¹ᵁ (U ⊓ V) ≤ g ⁻¹ᵁ V :=
  fun _ hx => hx.2

private lemma exists_support_of_fin_sum {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ fieldSpec K) (ℓ i : ℕ) [Fact ℓ.Prime] :
    ∀ (n : ℕ) (c : Fin n → ℤ)
      (w : Fin n → cohomology (coefficients X ℓ) (2 * i) (geometricObject f)),
      (∀ j : Fin n, ∃ U : X.Opens,
        (∀ x : X, x ∉ U → (i : ENat) ≤ Order.coheight x) ∧
        rationallyZero ℓ (restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
          ((geometricObject f).hom ⁻¹ᵁ U) (w j))) →
      ∃ U : X.Opens,
        (∀ x : X, x ∉ U → (i : ENat) ≤ Order.coheight x) ∧
        rationallyZero ℓ (restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
          ((geometricObject f).hom ⁻¹ᵁ U) (∑ j : Fin n, c j • w j))
  | 0, _, _, _ => by
    refine ⟨⊤, fun x hx => (hx (Set.mem_univ x)).elim, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    exact rationallyZero_zero ℓ
  | n + 1, c, w, hw => by
    obtain ⟨U₀, hU₀_cod, hU₀_rz⟩ := hw 0
    obtain ⟨U₁, hU₁_cod, hU₁_rz⟩ :=
      exists_support_of_fin_sum f ℓ i n (fun j => c j.succ) (fun j => w j.succ)
        (fun j => hw j.succ)
    refine ⟨U₀ ⊓ U₁, ?_, ?_⟩
    · intro x hx
      by_cases hx0 : x ∈ U₀
      · have hx1 : x ∉ U₁ := fun h1 => hx ⟨hx0, h1⟩
        exact hU₁_cod x hx1
      · exact hU₀_cod x hx0
    · rw [Fin.sum_univ_succ, map_add, map_zsmul]
      have h0 : rationallyZero ℓ
          (c 0 • restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
            ((geometricObject f).hom ⁻¹ᵁ (U₀ ⊓ U₁)) (w 0)) :=
        rationallyZero_zsmul ℓ (c 0)
          (rationallyZero_restrictOpen_mono (coefficients X ℓ) (2 * i) (geometricObject f)
            (preimage_inf_le_left (geometricObject f).hom U₀ U₁) ℓ hU₀_rz)
      have h1 : rationallyZero ℓ
          (restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
            ((geometricObject f).hom ⁻¹ᵁ (U₀ ⊓ U₁)) (∑ j : Fin n, c j.succ • w j.succ)) :=
        rationallyZero_restrictOpen_mono (coefficients X ℓ) (2 * i) (geometricObject f)
          (preimage_inf_le_right (geometricObject f).hom U₀ U₁) ℓ hU₁_rz
      exact rationallyZero_add ℓ h0 h1

private lemma tateInDegree_of_span {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ fieldSpec K) (ℓ i : ℕ) [Fact ℓ.Prime]
    (hspan : ∀ v : cohomology (coefficients X ℓ) (2 * i) (geometricObject f),
      isTateClass f ℓ i v → ¬ rationallyZero ℓ v →
      ∃ (r n : ℕ) (c : Fin n → ℤ)
        (w : Fin n → cohomology (coefficients X ℓ) (2 * i) (geometricObject f)),
        (∀ j : Fin n, ∃ U : X.Opens,
          (∀ x : X, x ∉ U → (i : ENat) ≤ Order.coheight x) ∧
          rationallyZero ℓ (restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
            ((geometricObject f).hom ⁻¹ᵁ U) (w j))) ∧
        ℓ ^ r • v = ∑ j : Fin n, c j • w j) :
    tateInDegree f ℓ i := by
  intro v hv
  by_cases hrz : rationallyZero ℓ v
  · refine ⟨⊤, fun x hx => (hx (Set.mem_univ x)).elim, ?_⟩
    exact rationallyZero_map ℓ
      (restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
        ((geometricObject f).hom ⁻¹ᵁ (⊤ : X.Opens))) hrz
  · obtain ⟨r, n, c, w, hw, hlin⟩ := hspan v hv hrz
    obtain ⟨U, hU_cod, hU_rz⟩ := exists_support_of_fin_sum f ℓ i n c w hw
    refine ⟨U, hU_cod, ?_⟩
    apply rationallyZero_of_pow_smul ℓ r
    rw [← map_nsmul, hlin]
    exact hU_rz

end ConiveauDescent

/-- Codimension-2 rational Tate conjecture (`i = 2`) over infinite finitely generated fields of
positive characteristic, reduced via coniveau descent to Q_l-spanning of non-torsion Tate classes. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ), ¬ Finite K → ringChar K ≠ 0 →
    let _ : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    Smooth f → IsClosedImmersion e → CategoryStruct.comp e (projectiveBase K N) = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 →
    ∀ v : cohomology (coefficients X ℓ) 4 (geometricObject f),
      isTateClass f ℓ 2 v → ¬ rationallyZero ℓ v →
      ∃ (r n : ℕ) (c : Fin n → ℤ)
        (w : Fin n → cohomology (coefficients X ℓ) 4 (geometricObject f)),
        (∀ j : Fin n, ∃ U : X.Opens,
          (∀ x : X, x ∉ U → (2 : ENat) ≤ Order.coheight x) ∧
          rationallyZero ℓ (restrictOpen (coefficients X ℓ) 4 (geometricObject f)
            ((geometricObject f).hom ⁻¹ᵁ U) (w j))) ∧
        ℓ ^ r • v = ∑ j : Fin n, c j • w j

/-- Higher-codimension rational Tate conjecture (`3 <= i`) over infinite finitely generated fields
of positive characteristic, reduced via coniveau descent to Q_l-spanning of non-torsion Tate classes. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ), ¬ Finite K → ringChar K ≠ 0 →
    let _ : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    Smooth f → IsClosedImmersion e → CategoryStruct.comp e (projectiveBase K N) = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, 3 ≤ i →
    ∀ v : cohomology (coefficients X ℓ) (2 * i) (geometricObject f),
      isTateClass f ℓ i v → ¬ rationallyZero ℓ v →
      ∃ (r n : ℕ) (c : Fin n → ℤ)
        (w : Fin n → cohomology (coefficients X ℓ) (2 * i) (geometricObject f)),
        (∀ j : Fin n, ∃ U : X.Opens,
          (∀ x : X, x ∉ U → (i : ENat) ≤ Order.coheight x) ∧
          rationallyZero ℓ (restrictOpen (coefficients X ℓ) (2 * i) (geometricObject f)
            ((geometricObject f).hom ⁻¹ᵁ U) (w j))) ∧
        ℓ ^ r • v = ∑ j : Fin n, c j • w j

theorem main : H1 → H2 → OMA.R_wp_tate_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 K _ _ X _ f N hInf e hChar hSm hImm he ℓ _ hℓ i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hgt
  · exact tateInDegree_of_span f ℓ 2 (h1 K X f N hInf hChar e hSm hImm he ℓ hℓ)
  · exact tateInDegree_of_span f ℓ i (h2 K X f N hInf hChar e hSm hImm he ℓ hℓ i hgt)

end OMA.R_wp_tate_conjecture_R1_H3_R1_H2_R1
