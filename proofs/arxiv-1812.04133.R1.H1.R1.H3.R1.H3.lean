import OMAReductions.R_arxiv_1812_04133_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
noncomputable section
namespace CongruenceLift
def Tor (A : Type) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero _ 
  add_mem' := by
    intro x y hx hy
    change _ • x = 0 at hx
    change _ • y = 0 at hy
    change _ • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change _ • x = 0 at hx
    change _ • (-x) = 0
    rw [smul_neg, hx, neg_zero]

def Full {G A : Type} [AddCommGroup A] (ρ : G → (A ≃+ A)) (m : ℕ) : Prop :=
  ∀ e : Tor A m ≃+ Tor A m, ∃ σ, ∀ x : Tor A m, ρ σ x.val = (e x).val
end CongruenceLift

namespace CongruenceLift
open OMA.S_arxiv_1812_04133 WeierstrassCurve
open scoped Classical
abbrev Gal := Closure ≃ₐ[ℚ] Closure

variable (E : RationalCurve)

def act (σ : Gal) : GeometricPoint E →+ GeometricPoint E :=
  Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom

lemma act_mul (σ τ : Gal) (x : GeometricPoint E) :
    act E (σ * τ) x = act E σ (act E τ x) :=
  (Affine.Point.map_map τ.toAlgHom σ.toAlgHom x).symm

lemma act_one (x : GeometricPoint E) : act E 1 x = x := by
  cases x <;> rfl

def action (σ : Gal) : GeometricPoint E ≃+ GeometricPoint E where
  toFun := act E σ
  invFun := act E σ⁻¹
  left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]
  map_add' := map_add (act E σ)

theorem full_iff (m : ℕ) : ModSurjective E m ↔ Full (action E) m := by
  constructor
  · intro h f
    refine h f.toEquiv ?_
    intro (x : Tor (GeometricPoint E) m) (y : Tor (GeometricPoint E) m) (z : Tor (GeometricPoint E) m) hxy
    have e : (x : Tor (GeometricPoint E) m) + y = z := Subtype.ext hxy
    exact congrArg (fun P : Tor (GeometricPoint E) m => P.val)
      ((map_add f x y).symm.trans (congrArg f e))
  · intro h e he
    let f : Tor (GeometricPoint E) m ≃+ Tor (GeometricPoint E) m :=
      { toEquiv := e
        map_add' := fun x y => Subtype.ext (he x y (x+y) rfl).symm }
    exact h f

end CongruenceLift
namespace CongruenceLift
open OMA.S_arxiv_1812_04133 WeierstrassCurve Matrix
open scoped Classical MatrixGroups

variable {m : ℕ}

/-- Every additive permutation of the standard module is given by a matrix.
This does not require that m be prime. -/
lemma matrix_of_add (f : (Fin 2 → ZMod m) ≃+ (Fin 2 → ZMod m)) :
    ∃ g : GL (Fin 2) (ZMod m), ∀ v, (g.val *ᵥ v) = f v := by
  let l := f.toAddMonoidHom.toZModLinearMap m
  let h : Function.Bijective l := f.bijective
  let u := LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofBijective l h)
  refine ⟨GeneralLinearGroup.toLin.symm u,fun v => ?_⟩
  change (GeneralLinearGroup.toLin (GeneralLinearGroup.toLin.symm u)).val v = f v
  rw [MulEquiv.apply_symm_apply]
  rfl

def coordinates {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod m) →+ A)
    (he : Function.Injective e ∧ ∀ x, m • x = 0 → x ∈ e.range) :
    (Fin 2 → ZMod m) ≃+ Tor A m := by
  have kill : ∀ v, e v ∈ Tor A m := by
    intro v
    change m • e v = 0
    rw [← map_nsmul, show m • v = 0 by ext i; simp [nsmul_eq_mul], map_zero]
  refine AddEquiv.ofBijective (e.codRestrict (Tor A m) kill) ⟨?_,?_⟩
  · intro x y eq
    exact he.1 (congrArg Subtype.val eq)
  · intro x
    obtain ⟨v,hv⟩ := he.2 x.val x.property
    exact ⟨v,Subtype.ext hv⟩

theorem image (E : RationalCurve)
    (e : (Fin 2 → ZMod m) →+ GeometricPoint E)
    (he : Function.Injective e ∧ ∀ x, m • x = 0 → x ∈ e.range)
    (full : ∀ g : GL (Fin 2) (ZMod m), ∃ σ : Gal, ∀ v, act E σ (e v) = e (g.val *ᵥ v)) :
    ModSurjective E m := by
  apply (full_iff E m).mpr
  intro f
  let b := coordinates e he
  obtain ⟨g,hg⟩ := matrix_of_add ((b.trans f).trans b.symm)
  obtain ⟨σ,hσ⟩ := full g
  refine ⟨σ,fun x => ?_⟩
  obtain ⟨v,rfl⟩ := b.surjective x
  change act E σ (e v) = (f (b v)).val
  rw [hσ,hg]
  exact congrArg (fun t : Tor (GeometricPoint E) m => t.val) (b.apply_symm_apply (f (b v)))

theorem image_iff (E : RationalCurve)
    (e : (Fin 2 → ZMod m) →+ GeometricPoint E)
    (he : Function.Injective e ∧ ∀ x, m • x = 0 → x ∈ e.range)
    (r : Gal → GL (Fin 2) (ZMod m))
    (h : ∀ σ v, act E σ (e v) = e ((r σ).val *ᵥ v)) :
    ModSurjective E m ↔ Function.Surjective r := by
  constructor
  · intro full g
    let b := coordinates e he
    let a := (GeneralLinearGroup.toLin g).toLinearEquiv.toAddEquiv
    let f := (b.symm.trans a).trans b
    obtain ⟨σ,hσ⟩ := (full_iff E m).mp full f
    refine ⟨σ,Units.ext (Matrix.mulVec_injective (funext fun v => he.1 ?_))⟩
    rw [← h]
    have hv := hσ (b v)
    rw [show f (b v) = b (a v) from congrArg (fun w => b (a w)) (b.symm_apply_apply v)] at hv
    exact hv
  · intro surj
    apply image E e he
    intro g
    obtain ⟨σ,rfl⟩ := surj g
    exact ⟨σ,h σ⟩
end CongruenceLift
theorem OMA.solution : OMA.R_arxiv_1812_04133_R1_H1_R1_H3_R1.H3 :=
  fun E _ e he r h => CongruenceLift.image_iff E e he r h
