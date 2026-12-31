import OMAStatements.S_mo_294552
import Mathlib

/-!
# Product amplification for Mordell–Weil rank
Source: https://mathoverflow.net/questions/294552
Credit: @kumagi

We prove the geometric product formula H1 and additivity of the rank on
rational points. Taking powers then reduces the entire question to H2.
Conversely, dimension one recovers H2. No unboundedness assumption enters
the geometric or rank calculations.
-/

namespace OMA.R_mo_294552_R1
open OMA.S_mo_294552 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory MonObj GrpObj
open CartesianMonoidalCategory

noncomputable section

/-- Dimension additivity for finite-dimensional abelian varieties over ℚ. -/
def H1 : Prop := ∀ A B : CommGrp RationalSchemes,
    IsAbelianVariety A → IsAbelianVariety B → ∀ m n : ℕ,
    topologicalKrullDim A.X.left = m → topologicalKrullDim B.X.left = n →
    topologicalKrullDim (Limits.pullback A.X.hom B.X.hom : Scheme.{0}) =
      topologicalKrullDim A.X.left + topologicalKrullDim B.X.left

/-- The dimension-one rank question, with an integral threshold. -/
def H2 : Prop := ∀ k : ℕ, ∃ (E : CommGrp RationalSchemes) (r : ℕ),
    IsAbelianVariety E ∧ topologicalKrullDim E.X.left = 1 ∧
    mordellWeilRank E = r ∧ k < r

/-- Rank additivity over the integers does not require the two groups
to be free. This matters because rational points can have torsion. -/
theorem rank_pair (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  have h := rank_quotient_add_rank_of_isDomain (LinearMap.fst ℤ M N).ker
  rw [LinearEquiv.rank_eq (LinearMap.quotKerEquivOfSurjective _ LinearMap.fst_surjective),
    LinearMap.ker_fst,
    ← (LinearEquiv.ofInjective (LinearMap.inr ℤ M N) LinearMap.inr_injective).rank_eq] at h
  exact h.symm

theorem pair_good {A B : CommGrp RationalSchemes}
    (a : IsAbelianVariety A) (b : IsAbelianVariety B) : IsAbelianVariety (CommGrp.mk (A.X ⊗ B.X)) := by
  obtain ⟨a₁,a₂,a₃⟩ := a
  obtain ⟨b₁,b₂,b₃⟩ := b
  change Smooth (pullback.fst A.X.hom B.X.hom ≫ A.X.hom) ∧
    IsProper (pullback.fst A.X.hom B.X.hom ≫ A.X.hom) ∧
    GeometricallyConnected (pullback.fst A.X.hom B.X.hom ≫ A.X.hom)
  exact ⟨inferInstance,inferInstance,GeometricallyConnected.comp _ _⟩

theorem pair_rank (A B : CommGrp RationalSchemes) :
    mordellWeilRank (CommGrp.mk (A.X ⊗ B.X)) = mordellWeilRank A + mordellWeilRank B := by
  let pointEquiv :
      Additive ((𝟙_ RationalSchemes) ⟶ (A.X ⊗ B.X)) ≃+
        Additive ((𝟙_ RationalSchemes) ⟶ A.X) × Additive ((𝟙_ RationalSchemes) ⟶ B.X) := {
    toFun x := (Additive.ofMul (x.toMul ≫ fst A.X B.X), Additive.ofMul (x.toMul ≫ snd A.X B.X))
    invFun x := Additive.ofMul (lift x.1.toMul x.2.toMul)
    left_inv x := by
      apply Additive.toMul.injective
      exact CartesianMonoidalCategory.hom_ext _ x.toMul (lift_fst _ _) (lift_snd _ _)
    right_inv x := by
      apply Prod.ext <;> apply Additive.toMul.injective
      · exact lift_fst x.1.toMul x.2.toMul
      · exact lift_snd x.1.toMul x.2.toMul
    map_add' x y := by
      apply Prod.ext <;> apply Additive.toMul.injective
      · exact MonObj.mul_comp x.toMul y.toMul (fst A.X B.X)
      · exact MonObj.mul_comp x.toMul y.toMul (snd A.X B.X)
  }
  unfold mordellWeilRank
  exact pointEquiv.toIntLinearEquiv.rank_eq.trans (rank_pair _ _)

/-- Lift strict specializations one step at a time using going up. -/
private theorem finite_dim {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hi : Function.Injective f) (hf : f.Finite) :
    ringKrullDim R = ringKrullDim S := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf.to_isIntegral⟩
  let π := PrimeSpectrum.comap (algebraMap R S)
  have hπ : StrictMono π := fun {a b} h =>
    Ideal.IsIntegral.comap_lt_comap (I := a.asIdeal) (J := b.asIdeal) h
  have up (n : ℕ) (x : PrimeSpectrum S) (hx : Order.coheight x ≤ n) :
      Order.coheight (π x) ≤ n := by
    induction n generalizing x <;> (
      refine Order.coheight_le_coe_iff.mpr fun y hy => ?_
      obtain ⟨J,hJ,prime,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
        y.asIdeal x.asIdeal hy.le
      let z : PrimeSpectrum S := ⟨J,prime⟩
      have hz : π z = y := PrimeSpectrum.ext e
      have hl : x < z := lt_of_le_of_ne hJ (fun h => hy.ne ((congrArg π h).trans hz))
      have H := Order.coheight_le_coe_iff.mp hx z hl
      rw [← hz]
      )
    · simp at H
    · rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at H ⊢
      rename_i ih
      exact ih z H
  refine le_antisymm ?_ (Order.krullDim_le_of_strictMono π hπ)
  change Order.krullDim (PrimeSpectrum R) ≤ _
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun y => ?_
  have hbot : Ideal.comap (algebraMap R S) ⊥ ≤ y.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hi]
    exact bot_le
  obtain ⟨J,_,prime,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral y.asIdeal ⊥ hbot
  let x : PrimeSpectrum S := ⟨J,prime⟩
  have he : π x = y := PrimeSpectrum.ext e
  rw [← he]
  refine le_trans (WithBot.coe_le_coe.mpr ?_) (Order.coheight_le_krullDim x)
  generalize hh : Order.coheight x = t
  induction t using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact up n x hh.le

/-- Tensor the two finite injective maps supplied by Noether normalization.
Flatness over ℚ preserves injectivity. -/
private theorem tensor_dim (R S : Type) [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S]
    [Algebra ℚ R] [Algebra ℚ S] [Algebra.FiniteType ℚ R] [Algebra.FiniteType ℚ S] :
    ringKrullDim (TensorProduct ℚ R S) = ringKrullDim R + ringKrullDim S := by
  obtain ⟨n,f,hf,ff⟩ := exists_finite_inj_algHom_of_fg ℚ R
  obtain ⟨m,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg ℚ S
  have he := finite_dim (Algebra.TensorProduct.map f g).toRingHom
    (TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg)
    (RingHom.Finite.tensorProductMap ff fg)
  rw [← he, ← finite_dim f.toRingHom hf ff, ← finite_dim g.toRingHom hg fg,
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.tensorEquivSum ℚ (Fin n) (Fin m) ℚ).toRingEquiv]
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_eq_fintype_card]

private theorem spec_dim {R S : CommRingCat.{0}}
    (f : Spec R ⟶ Spec (CommRingCat.of ℚ)) (g : Spec S ⟶ Spec (CommRingCat.of ℚ))
    (hf : LocallyOfFiniteType f) (hg : LocallyOfFiniteType g)
    (x : Spec R) (y : Spec S) :
    topologicalKrullDim (pullback f g : Scheme) =
      topologicalKrullDim (Spec R) + topologicalKrullDim (Spec S) := by
  obtain ⟨p,rfl⟩ := Spec.map_surjective f
  obtain ⟨q,rfl⟩ := Spec.map_surjective g
  let : Algebra ℚ R := p.hom.toAlgebra
  let : Algebra ℚ S := q.hom.toAlgebra
  have : Algebra.FiniteType ℚ R :=
    (show RingHom.FiniteType p.hom from HasRingHomProperty.Spec_iff.mp hf)
  have : Algebra.FiniteType ℚ S :=
    (show RingHom.FiniteType q.hom from HasRingHomProperty.Spec_iff.mp hg)
  have : Nontrivial R := (show PrimeSpectrum R from x).nontrivial
  have : Nontrivial S := (show PrimeSpectrum S from y).nontrivial
  refine (IsHomeomorph.topologicalKrullDim_eq _
    (pullbackSpecIso ℚ R S).schemeIsoToHomeo.isHomeomorph).trans ?_
  change topologicalKrullDim (PrimeSpectrum (TensorProduct ℚ R S)) =
    topologicalKrullDim (PrimeSpectrum R) + topologicalKrullDim (PrimeSpectrum S)
  simp only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, tensor_dim]

private theorem dim_eq (X : Scheme.{0}) :
    let _ := specializationOrder X
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

private theorem dim_upper {X : Scheme.{0}} (U : X.OpenCover) {d : WithBot ℕ∞}
    (h : ∀ i, U.X i → topologicalKrullDim (U.X i) ≤ d) : topologicalKrullDim X ≤ d := by
  let _ := specializationOrder X
  rw [dim_eq, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨z,hz⟩ := U.covers x
  let _ := specializationOrder (U.X (U.idx x))
  have H := h _ z
  rw [dim_eq] at H
  rw [← hz, (U.f _).isOpenEmbedding.coheight_eq]
  exact le_trans (Order.coheight_le_krullDim z) H

private theorem dim_witness {X : Scheme.{0}} (U : X.OpenCover) {n : ℕ}
    (h : topologicalKrullDim X = n) :
    ∃ i, Nonempty (U.X i) ∧ n ≤ topologicalKrullDim (U.X i) := by
  let _ := specializationOrder X
  rw [dim_eq] at h
  obtain ⟨l,hl⟩ := Order.le_krullDim_iff.mp h.ge
  obtain ⟨z,hz⟩ := U.covers l.head
  let _ := specializationOrder (U.X (U.idx l.head))
  refine ⟨_,⟨z⟩,?_⟩
  rw [dim_eq]
  have H := Order.length_le_coheight_head (p := l)
  rw [hl, ← hz, (U.f _).isOpenEmbedding.coheight_eq] at H
  exact le_trans (WithBot.coe_le_coe.mpr H) (Order.coheight_le_krullDim z)

private theorem chart_le {X : Scheme.{0}} (U : X.OpenCover) (i : U.I₀) :
    topologicalKrullDim (U.X i) ≤ topologicalKrullDim X :=
  (U.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- Compute the dimension of a fibre product by covering both factors.
A chart of maximal dimension exists since a chain of the specified
finite length lies in any open neighbourhood of its head. -/
theorem dim_product {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℚ)) (g : Y ⟶ Spec (CommRingCat.of ℚ))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] {m n : ℕ}
    (hX : topologicalKrullDim X = m) (hY : topologicalKrullDim Y = n) :
    topologicalKrullDim (pullback f g : Scheme) =
      topologicalKrullDim X + topologicalKrullDim Y := by
  let U := X.affineCover
  let V := Y.affineCover
  let W := Scheme.Pullback.openCoverOfLeftRight U V f g
  have local_dim (i : U.I₀) (j : V.I₀) (x : U.X i) (y : V.X j) :
      topologicalKrullDim (W.X (i,j)) =
        topologicalKrullDim (U.X i) + topologicalKrullDim (V.X j) :=
    spec_dim (R := (X.local_affine i).choose_spec.choose)
      (S := (Y.local_affine j).choose_spec.choose)
      (U.f i ≫ f) (V.f j ≫ g) (locallyOfFiniteType_comp (U.f i) f)
      (locallyOfFiniteType_comp (V.f j) g) x y
  apply le_antisymm
  · refine dim_upper W ?_
    rintro ⟨i,j⟩ z
    rw [local_dim i j (pullback.fst (U.f i ≫ f) (V.f j ≫ g) z)
      (pullback.snd (U.f i ≫ f) (V.f j ≫ g) z)]
    exact add_le_add (chart_le U i) (chart_le V j)
  · obtain ⟨i,⟨x⟩,hi⟩ := dim_witness U hX
    obtain ⟨j,⟨y⟩,hj⟩ := dim_witness V hY
    refine le_trans ?_ (chart_le W (i,j))
    rw [local_dim i j x y, hX, hY]
    exact add_le_add hi hj

theorem H1_holds : H1 := by
  intro A B ha hb m n hm hn
  have : Smooth A.X.hom := ha.1
  have : Smooth B.X.hom := hb.1
  exact dim_product A.X.hom B.X.hom hm hn

/-- Positive powers multiply the dimension and the actual group rank
by the same integer. -/
theorem amplify (h₁ : H1) {A : CommGrp RationalSchemes} {m r : ℕ}
    (ha : IsAbelianVariety A) (hd : topologicalKrullDim A.X.left = m)
    (hr : mordellWeilRank A = r) (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : CommGrp RationalSchemes, IsAbelianVariety B ∧
      topologicalKrullDim B.X.left = ↑(n * m) ∧ mordellWeilRank B = ↑(n * r) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨A,ha,by simpa using hd,by simpa using hr⟩
  | succ n _ ih =>
    obtain ⟨B,hb,db,rb⟩ := ih
    refine ⟨CommGrp.mk (B.X ⊗ A.X), pair_good hb ha, ?_, ?_⟩
    · exact (h₁ B A hb ha _ _ db hd).trans (by rw [db, hd, Nat.succ_mul, Nat.cast_add])
    · rw [pair_rank, rb, hr, Nat.succ_mul, Nat.cast_add]

theorem necessary (h : type_of% @OMA.S_mo_294552.main) : H2 := by
  intro k
  obtain ⟨A,r,ha,hd,hr,hgt⟩ := h 1 le_rfl (k + 1) (by positivity)
  refine ⟨A,r,ha,by simpa using hd,hr,?_⟩
  rw [Nat.cast_one, mul_one] at hgt
  exact_mod_cast (show (k : ℝ) < r by linarith)

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_294552.main := by
  intro h₁ h₂ g hg C _
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨A,r,ha,hd,hr,hkr⟩ := h₂ k
  obtain ⟨B,hb,db,rb⟩ := amplify h₁ (m := 1) ha (by simpa using hd) hr g hg
  refine ⟨B,g * r,hb,by simpa using db,rb,?_⟩
  have hCr : C < r := hk.trans (by exact_mod_cast hkr)
  rw [Nat.cast_mul, mul_comm]
  exact mul_lt_mul_of_pos_right hCr (by exact_mod_cast hg)

/-- The single open step is also necessary. -/
theorem iff_one : (type_of% @OMA.S_mo_294552.main) ↔ H2 :=
  ⟨necessary, main H1_holds⟩

end OMA.R_mo_294552_R1
