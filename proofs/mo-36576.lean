import OMAStatements.S_mo_36576

open CategoryTheory Simplicial Opposite
open OMA.S_mo_36576

namespace CoveringProof

universe u

private theorem mapComp (Z : SSet.{u}) {a b c : SimplexCategory}
    (g : a ⟶ b) (f : b ⟶ c) (z : Z.obj (op c)) :
    Z.map (g ≫ f).op z = Z.map g.op (Z.map f.op z) := by
  rw [op_comp, Functor.map_comp]
  rfl

private theorem restrictBijective {X Y : SSet.{u}} (p : X ⟶ Y)
    {a b c : SimplexCategory} (g : a ⟶ b) (f : b ⟶ c) (y : Y.obj (op c))
    (hg : Function.Injective (restrict p g (y := Y.map f.op y)))
    (hgf : Function.Bijective (restrict p (g ≫ f) (y := y))) :
    Function.Bijective (restrict p f (y := y)) := by
  constructor
  · intro x x' h
    apply hgf.injective
    apply Subtype.ext
    change X.map (g ≫ f).op x.val = X.map (g ≫ f).op x'.val
    rw [mapComp, mapComp]
    exact congrArg (X.map g.op) (congrArg Subtype.val h)
  · intro z
    let zg := restrict p g z
    let w : Fiber p (Y.map (g ≫ f).op y) :=
      ⟨zg.val, zg.property.trans (mapComp Y g f y).symm⟩
    obtain ⟨x, hx⟩ := hgf.surjective w
    refine ⟨x, hg (Subtype.ext ?_)⟩
    change X.map g.op (X.map f.op x.val) = zg.val
    rw [← mapComp]
    exact congrArg Subtype.val hx

end CoveringProof

theorem OMA.solution : type_of% @OMA.S_mo_36576.main := by
  intro X Y p
  constructor
  · intro h b y i
    exact h (SimplexCategory.const ⦋0⦌ b i) y
  · intro h a b f y
    let i : Fin (a.len + 1) := 0
    apply CoveringProof.restrictBijective p (SimplexCategory.const ⦋0⦌ a i) f y
    · exact (h a (Y.map f.op y) i).injective
    · rw [SimplexCategory.const_comp]
      exact h b y (f.toOrderHom i)
