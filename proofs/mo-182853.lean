import OMAStatements.S_mo_182853
import Mathlib

namespace OMA.P_mo_182853

open CategoryTheory Pretriangulated Limits ZeroObject

universe u v w z

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear k D]
    [∀ l : ℤ, (shiftFunctor D l).Additive] [Pretriangulated D]

/-- A property closed under the triangulated operations holds everywhere if it holds on a
generating family. -/
lemma of_gen {n : ℕ} {E : Fin (n + 1) → D}
    (hE : ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (E i)) → P.ι.IsEquivalence)
    (P : ObjectProperty D) (h0 : P 0) (hi : ∀ X Y : D, (X ≅ Y) → P X → P Y)
    (hs : ∀ X (a : ℤ), P X → P (X⟦a⟧))
    (h2 : ∀ T ∈ distTriang D, P T.obj₁ → P T.obj₃ → P T.obj₂) (h : ∀ i, P (E i)) (X : D) :
    P X := by
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero D, h0⟩
      isStableUnderShiftBy := fun a => ⟨fun Y hY => hs Y a hY⟩
      ext₂' := fun T hT h₁ h₃ => P.le_isoClosure _ (h2 T hT h₁ h₃) }
  have := hE P h
  exact hi _ _ (P.ι.objObjPreimageIso X) (P.ι.objPreimage X).property

section Total

variable (G : D ⥤ ModuleCat.{z} k)

/-- The total cohomology of a functor. -/
def V : D ⥤ ModuleCat.{z} k where
  obj X := .of k (∀ a : ℤ, G.obj (X⟦a⟧))
  map f := ModuleCat.ofHom (LinearMap.pi fun a => (G.map (f⟦a⟧')).hom ∘ₗ LinearMap.proj a)

private instance [G.IsHomological] : (V G).IsHomological where
  map_zero X Y := by
    simp [V]
    rfl
  exact T hT := by
    let : G.ShiftSequence ℤ := Functor.ShiftSequence.tautological G ℤ
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    choose x hx using fun a => (ShortComplex.moduleCat_exact_iff _).mp
      (G.homologySequence_exact₂ T hT a) (y a) (congrFun hy a)
    exact ⟨x, funext hx⟩

lemma exact_V [G.IsHomological] {T : Triangle D} (hT : T ∈ distTriang D) :
    LinearMap.range ((V G).map T.mor₁).hom = LinearMap.ker ((V G).map T.mor₂).hom :=
  ((V G).map_distinguished_exact T hT).moduleCat_range_eq_ker

def sh (b : ℤ) (X : D) : (V G).obj X ≃ₗ[k] (V G).obj (X⟦b⟧) :=
  (LinearEquiv.piCongrLeft k (fun c => G.obj (X⟦c⟧)) (Equiv.addLeft b)).symm.trans
    (LinearEquiv.piCongrRight fun a => (G.mapIso ((shiftFunctorAdd D b a).app X)).toLinearEquiv)

end Total

/-- The total dimension in the quotient by the left orthogonal of the tail is odd on its first
object and zero on every other generator. -/
lemma exists_additive_at [IsTriangulated D] {n : ℕ} (E : Fin (n + 1) → D)
    (hE : OMA.S_mo_182853.IsFullExceptionalSequence (k := k) E) (i : Fin (n + 1)) :
    ∃ lam : D → ZMod 2, (∀ X Y : D, (X ≅ Y) → lam X = lam Y) ∧
      (∀ (X : D) (a : ℤ), lam (X⟦a⟧) = lam X) ∧
      (∀ T ∈ distTriang D, lam T.obj₂ = lam T.obj₁ + lam T.obj₃) ∧
      ∀ j, lam (E j) = if i = j then 1 else 0 := by
  classical
  let S := (ObjectProperty.ofObj (fun j : {j // i ≤ j} => E j.1)).shiftClosure ℤ
  let P := S.leftOrthogonal
  let W := P.trW
  let L := W.Q
  let A := L.obj (E i)
  have : ((linearCoyoneda k W.Localization).obj (Opposite.op A)).IsHomological :=
    { exact := fun T hT => (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
        (T.coyoneda_exact₂ hT x hx).imp fun _ => Eq.symm }
  let G := L ⋙ (linearCoyoneda k W.Localization).obj (Opposite.op A)
  have : G.IsHomological := by dsimp [G, L]; infer_instance
  have hp (j : Fin (n + 1)) (hji : j < i) : P (E j) := by
    intro Y f hY
    obtain ⟨Z, a, e, hZ⟩ := hY
    obtain ⟨l, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hZ
    have := hE.1.1 j l.1 (lt_of_lt_of_le hji l.2) a
    apply (cancel_mono e.hom).mp
    exact Subsingleton.elim _ _
  have hon (j : Fin (n + 1)) (hij : i ≤ j) (a : ℤ) :
      (E i ⟶ (E j)⟦a⟧) ≃ₗ[k] G.obj ((E j)⟦a⟧) := by
    have hs : S ((E j)⟦a⟧) :=
      ⟨E j, a, Iso.refl _, (ObjectProperty.ofObj_iff _ _).mpr ⟨⟨j, hij⟩, rfl⟩⟩
    have ho : P.rightOrthogonal ((E j)⟦a⟧) := fun X f hX => hX f hs
    exact LinearEquiv.ofBijective (L.mapLinearMap k)
      (ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated ho L (E i))
  have diag := (hon i le_rfl 0).symm.trans (hE.1.2.2 i).some
  have hvan (j : Fin (n + 1)) (a : ℤ) (h : j ≠ i ∨ a ≠ 0) :
      Subsingleton (G.obj ((E j)⟦a⟧)) := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · have hW : W (0 : 0 ⟶ (E j)⟦a⟧) :=
        ObjectProperty.trW.mk P (contractible_distinguished₁ _) (P.le_shift a _ (hp j hj))
      have := Localization.inverts L W _ hW
      have hzero := (L.map_isZero (isZero_zero D)).of_iso (asIso (L.map (0 : 0 ⟶ (E j)⟦a⟧))).symm
      exact ⟨fun f g => hzero.eq_of_tgt f g⟩
    · have := hE.1.2.1 j a (h.resolve_left (not_not.mpr rfl))
      exact (hon j le_rfl a).symm.injective.subsingleton
    · have := hE.1.1 i j hj a
      exact (hon j hj.le a).symm.injective.subsingleton
  have p (j : Fin (n + 1)) : (V G).obj (E j) ≃ₗ[k] G.obj ((E j)⟦(0 : ℤ)⟧) :=
    LinearEquiv.ofBijective (LinearMap.proj 0) ⟨fun x y h => funext fun a => by
      rcases eq_or_ne a 0 with rfl | ha
      · exact h
      · have := hvan j a (Or.inr ha)
        exact Subsingleton.elim _ _, Function.surjective_eval 0⟩
  have hfinite (j : Fin (n + 1)) : Module.Finite k ((V G).obj (E j)) := by
    by_cases hj : j = i
    · subst j
      exact Module.Finite.equiv (diag.symm.trans (p i).symm)
    · have := hvan j 0 (Or.inl hj)
      exact Module.Finite.equiv (p j).symm
  have (X : D) : Module.Finite k ((V G).obj X) := by
    refine of_gen hE.2 (fun X => Module.Finite k ((V G).obj X)) ?_
      (fun X Y e _ => Module.Finite.equiv ((V G).mapIso e).toLinearEquiv)
      (fun X a _ => Module.Finite.equiv (sh G a X)) (fun T hT _ _ => ?_) hfinite X
    · have := ModuleCat.subsingleton_of_isZero ((V G).map_isZero (isZero_zero D))
      infer_instance
    · exact Module.Finite.of_exact (g := ((V G).map T.mor₂).hom.rangeRestrict)
        (LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, exact_V G hT]))
        (LinearMap.surjective_rangeRestrict _)
  refine ⟨fun X => Module.finrank k ((V G).obj X),
    fun X Y e => congrArg _ ((V G).mapIso e).toLinearEquiv.finrank_eq,
    fun X a => congrArg _ (sh G a X).finrank_eq.symm, fun T hT => ?_, fun j => ?_⟩
  · have d {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
        (hS : Triangle.mk f g h ∈ distTriang D) : Module.finrank k ((V G).obj Y) =
        Module.finrank k (LinearMap.range ((V G).map f).hom) +
        Module.finrank k (LinearMap.range ((V G).map g).hom) := by
      erw [exact_V G hS, add_comm, LinearMap.finrank_range_add_finrank_ker]
    have h1 := d hT
    have h2 := d (f := T.mor₂) (g := T.mor₃) (rot_of_distTriang _ hT)
    have h3 := d (f := T.mor₃) (g := -T.mor₁⟦(1 : ℤ)⟧')
      (rot_of_distTriang _ (rot_of_distTriang _ hT))
    have h4 : Module.finrank k (LinearMap.range ((V G).map (T.mor₁⟦(1 : ℤ)⟧')).hom) =
        Module.finrank k (LinearMap.range ((V G).map T.mor₁).hom) := by
      have h : ((V G).map (T.mor₁⟦(1 : ℤ)⟧')).hom ∘ₗ sh G 1 T.obj₁ =
          sh G 1 T.obj₂ ∘ₗ ((V G).map T.mor₁).hom :=
        LinearMap.ext fun y => funext fun a => by
          have := congrArg (fun g => (G.map g).hom (y (1 + a)))
            ((shiftFunctorAdd D 1 a).hom.naturality T.mor₁)
          simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at this
          exact this.symm
      rw [← (sh G 1 T.obj₁).range_comp, h, LinearMap.range_comp, LinearEquiv.finrank_map_eq]
    rw [Functor.map_neg, ModuleCat.hom_neg, LinearMap.range_neg, h4,
      ← (sh G 1 T.obj₁).finrank_eq] at h3
    simp only [h1, h2, h3, Nat.cast_add]
    grind
  · simp only [(p j).finrank_eq]
    split_ifs with hij
    · subst j
      rw [diag.finrank_eq, Module.finrank_self, Nat.cast_one]
    · have := hvan j 0 (Or.inl (Ne.symm hij))
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

lemma card_le [IsTriangulated D] {n m : ℕ} {E : Fin (n + 1) → D} {F : Fin (m + 1) → D}
    (hE : OMA.S_mo_182853.IsFullExceptionalSequence (k := k) E)
    (hF : OMA.S_mo_182853.IsFullExceptionalSequence (k := k) F) : n ≤ m := by
  choose lam hi hs ht hd using exists_additive_at (k := k) E hE
  have zero i : lam i 0 = 0 := left_eq_add.mp (ht i _ (contractible_distinguished 0))
  have := Fintype.card_le_of_injective (fun c j => ∑ i, c i * lam i (F j)) fun c d h => funext fun l => by
    have := of_gen hF.2 (fun X => ∑ i, c i * lam i X = ∑ i, d i * lam i X) (by simp [zero])
      (fun X Y e h => by simpa only [fun i => hi i X Y e] using h)
      (fun X a h => by simpa only [fun i => hs i X a] using h)
      (fun T hT h₁ h₃ => by simp only [fun i => ht i T hT, mul_add, Finset.sum_add_distrib, h₁, h₃])
      (congrFun h) (E l)
    simpa [hd] using this
  simpa [Nat.pow_le_pow_iff_right] using this

end OMA.P_mo_182853

open OMA.P_mo_182853 in
theorem OMA.solution : type_of% @OMA.S_mo_182853.main := by
  intro k _ D _ _ _ _ _ _ _ _ n m E F hE hF
  exact le_antisymm (card_le hE hF) (card_le hF hE)
