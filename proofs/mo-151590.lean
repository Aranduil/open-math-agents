import OMAStatements.S_mo_151590

open OMA.S_mo_151590
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace OMA.P_mo_151590

set_option maxHeartbeats 2000000 in
lemma counter : ¬ (∀ (J : GrothendieckTopology Scheme.{u}) {R S : CosimplicialObject CommRingCat.{u}}
    (f : R ⟶ S), IsCocartesian f → CoversInDegreeZero J (specMap f) →
      IsHeightZeroHypercover J (specMap f)) := by
  intro h
  let B := ULift.{u} ℤ
  let r := CommRingCat.of B
  let s := CommRingCat.of (B × B)
  let d : r ⟶ s := CommRingCat.ofHom ((RingHom.id B).prod (RingHom.id B))
  let R : CosimplicialObject CommRingCat := (Functor.const SimplexCategory).obj r
  let S : CosimplicialObject CommRingCat := (Functor.const SimplexCategory).obj s
  let f : R ⟶ S := (Functor.const SimplexCategory).map d
  have hf : IsCocartesian f := by
    intro n m α
    exact IsPushout.id_vert d
  have hc : CoversInDegreeZero ⊤ (specMap f) := GrothendieckTopology.top_covering
  let T := Spec r
  let H := coyoneda.obj (op T)
  let Y : SSet := S.op ⋙ Scheme.Spec ⋙ H
  let X : SSet := R.op ⋙ Scheme.Spec ⋙ H
  let g : Y ⟶ X := Functor.whiskerRight (specMap f) H
  let i := op (SimplexCategory.mk 1)
  let A := SSet.coskAdj 0
  let F := SSet.truncation 0
  let K := SSet.Truncated.cosk 0
  have hp := (h ⊤ f hf hc).2 0 T
  change IsPullback ((A.unit.app Y).app i) (g.app i)
    ((K.map (F.map g)).app i) ((A.unit.app X).app i) at hp
  let p : T ⟶ Spec s := Spec.map (CommRingCat.ofHom (RingHom.fst B B))
  let q : T ⟶ Spec s := Spec.map (CommRingCat.ofHom (RingHom.snd B B))
  have hn : p ≠ q := by
    intro e
    have ee : (CommRingCat.ofHom (RingHom.fst B B) : s ⟶ r) =
        CommRingCat.ofHom (RingHom.snd B B) := by
      apply Quiver.Hom.op_inj
      apply Scheme.Spec.map_injective
      exact e
    have e' := congrArg (fun k : s ⟶ r => k (0, 1)) ee
    change (0 : B) = 1 at e'
    exact zero_ne_one e'
  have hY {j k : SimplexCategoryᵒᵖ} (α : j ⟶ k) (z : T ⟶ Spec s) :
      Y.map α z = z := by
    change z ≫ Spec.map (𝟙 s) = z
    simp
  let D : SSet := SSet.stdSimplex.obj (SimplexCategory.mk 1)
  let v : F.obj D ⟶ F.obj Y :=
    { app := fun j => ↾fun z =>
        if (SSet.stdSimplex.objEquiv z).toOrderHom 0 = 0 then p else q
      naturality := by
        intro j k α
        ext z
        change (if (SSet.stdSimplex.objEquiv (D.map
            ((SimplexCategory.Truncated.inclusion 0).op.map α) z)).toOrderHom 0 = 0
          then p else q) = Y.map ((SimplexCategory.Truncated.inclusion 0).op.map α)
            (if (SSet.stdSimplex.objEquiv z).toOrderHom 0 = 0 then p else q)
        rw [hY]
        have hh : (α.unop.hom.toOrderHom 0) = 0 := by
          apply Fin.ext
          have hj := j.unop.property
          change j.unop.obj.len ≤ 0 at hj
          have hb := (α.unop.hom.toOrderHom 0).isLt
          omega
        change (if (SSet.stdSimplex.objEquiv z).toOrderHom
          (α.unop.hom.toOrderHom 0) = 0 then p else q) = _
        rw [hh] }
  let b : D ⟶ K.obj (F.obj Y) := (A.homEquiv D (F.obj Y)) v
  let x : X.obj i := 𝟙 T
  let a : D ⟶ X := SSet.yonedaEquiv.symm x
  have he : b ≫ K.map (F.map g) = a ≫ A.unit.app X := by
    apply (A.homEquiv D (F.obj X)).symm.injective
    ext j z
    exact specULiftZIsTerminal.hom_ext _ _
  have he' : (K.map (F.map g)).app i (SSet.yonedaEquiv b) =
      (A.unit.app X).app i x := by
    have ee := congrArg (fun k : D ⟶ K.obj (F.obj X) => SSet.yonedaEquiv k) he
    simpa only [SSet.yonedaEquiv_comp, a, Equiv.apply_symm_apply] using ee
  obtain ⟨y, hy, _⟩ := Types.exists_of_isPullback hp (SSet.yonedaEquiv b) x he'
  let c : D ⟶ Y := SSet.yonedaEquiv.symm y
  have hcb : c ≫ A.unit.app Y = b := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, c, Equiv.apply_symm_apply] using hy
  have hv : F.map c = v := by
    apply (A.homEquiv D (F.obj Y)).injective
    calc
      _ = (A.homEquiv D (F.obj Y)) (F.map c ≫ 𝟙 _) := by rw [Category.comp_id]
      _ = c ≫ A.unit.app Y := by rw [A.homEquiv_naturality_left, A.homEquiv_id]
      _ = b := hcb
      _ = _ := rfl
  let j : (SimplexCategory.Truncated 0)ᵒᵖ := op ⟨SimplexCategory.mk 0, by decide⟩
  let u0 : (F.obj D).obj j := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0)
  let u1 : (F.obj D).obj j := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1)
  have h0 := congrArg (fun k : F.obj D ⟶ F.obj Y => k.app j u0) hv
  have h1 := congrArg (fun k : F.obj D ⟶ F.obj Y => k.app j u1) hv
  change c.app _ u0 = p at h0
  change c.app _ u1 = q at h1
  change Y.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0).op y = p at h0
  change Y.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1).op y = q at h1
  rw [hY] at h0 h1
  exact hn (h0.symm.trans h1)

end OMA.P_mo_151590

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151590.main) := OMA.P_mo_151590.counter
