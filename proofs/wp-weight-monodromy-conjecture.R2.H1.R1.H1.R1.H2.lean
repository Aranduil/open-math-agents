import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Functor CategoryTheory.Functor.IsDenseSubsite Opposite
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section
namespace ScalarEtale

variable (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]

def sections (r : ℤ_[ℓ]) (U : X.ProEt) :
    ULift.{1} C(U.left, ℤ_[ℓ]) →+ ULift.{1} C(U.left, ℤ_[ℓ]) where
  toFun s := ⟨r • s.down⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add]

def mult (r : ℤ_[ℓ]) : IntegralCoefficient X ℓ ⟶ IntegralCoefficient X ℓ where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom (sections X ℓ r U.unop)
      naturality := by
        intro U V f
        ext s
        rfl }

lemma single (r : ℤ_[ℓ]) (U : X.ProEt) (s : ULift.{1} C(U.left, ℤ_[ℓ])) (x : U.left) :
    let out : ULift.{1} C(U.left, ℤ_[ℓ]) := (mult X ℓ r).hom.app (op U) s
    out.down x = r * s.down x := rfl

lemma mult_one : mult X ℓ 1 = 𝟙 _ := by
  ext U s
  let z : ULift.{1} C(U.unop.left, ℤ_[ℓ]) := s
  change ULift.up ((1 : ℤ_[ℓ]) • z.down) = ULift.up z.down
  exact congrArg ULift.up (one_smul ℤ_[ℓ] z.down)

lemma mult_add (r t : ℤ_[ℓ]) : mult X ℓ (r+t) = mult X ℓ r + mult X ℓ t := by
  ext U s
  let z : ULift.{1} C(U.unop.left, ℤ_[ℓ]) := s
  change ULift.up ((r+t) • z.down) = ULift.up (r • z.down + t • z.down)
  exact congrArg ULift.up (add_smul r t z.down)

lemma mult_prod (r t : ℤ_[ℓ]) : mult X ℓ (r*t) = mult X ℓ t ≫ mult X ℓ r := by
  ext U s
  let z : ULift.{1} C(U.unop.left, ℤ_[ℓ]) := s
  change ULift.up ((r*t) • z.down) = ULift.up (r • t • z.down)
  rw [mul_smul]

def action (i : ℕ) : ℤ_[ℓ] →+* AddMonoid.End (X.EllAdicCohomology ℓ i) where
  toFun r := Sheaf.H.map (mult X ℓ r) i
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    rw [mult_one, Sheaf.H.map_id_apply]
    rfl
  map_mul' r t := by
    apply AddMonoidHom.ext
    intro x
    rw [mult_prod, Sheaf.H.map_comp_apply]
    rfl
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    have eq := Sheaf.H.map_add_apply (mult X ℓ 0) (mult X ℓ 0) x
    rw [← mult_add, zero_add] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  map_add' r t := by
    apply AddMonoidHom.ext
    intro x
    rw [mult_add, Sheaf.H.map_add_apply]
    rfl

theorem right_action (i : ℕ) : IsCohomologyScalarAction X ℓ i (action X ℓ i) := by
  intro r
  exact ⟨mult X ℓ r, single X ℓ r, fun _ => rfl⟩

theorem unique (i : ℕ) : ∃! S, IsCohomologyScalarAction X ℓ i S := by
  refine ⟨action X ℓ i, right_action X ℓ i, ?_⟩
  intro S hs
  apply RingHom.ext
  intro r
  obtain ⟨m, hm, h⟩ := hs r
  have eq : m = mult X ℓ r := by
    ext U s
    let z : ULift.{1} C(U.unop.left, ℤ_[ℓ]) := s
    change (m.hom.app (op U.unop) z : ULift.{1} C(U.unop.left, ℤ_[ℓ])) =
      ((mult X ℓ r).hom.app (op U.unop) z : ULift.{1} C(U.unop.left, ℤ_[ℓ]))
    apply ULift.ext
    apply ContinuousMap.ext
    intro x
    exact hm U.unop z x
  subst m
  exact AddMonoidHom.ext h

end ScalarEtale
end

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro Y ℓ i _
  exact ScalarEtale.unique Y ℓ i
