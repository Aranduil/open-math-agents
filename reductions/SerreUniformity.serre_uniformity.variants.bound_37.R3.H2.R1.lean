import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3
import Mathlib

/-!
# From a nonsplit Cartan to the normalized degree bound

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

Furió and Lombardo, arXiv:2305.17780, Theorem 1.5, give the dichotomy
full image or full normalizer of a nonsplit Cartan for p > 37. Both
images contain the multiplication group of a field of order p². H1 is
precisely this common consequence and remains an arithmetic input.
H2 is a signed-fiber bound independent of elliptic curves. We obtain
the stronger lower bound (p²-1)/2 for the degree of the first term.
-/
namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H2_R1
open OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.TorsionPlanes
open SerreUniformity WeierstrassCurve Affine
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
      ∃ (K : Type) (_ : Field K), Nat.card K = p^2 ∧
        ∃ b : K ≃+ T, ∀ a : K, a ≠ 0 →
          ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x : K,
            Point.map (W' := E) σ.toAlgHom (b x).val = (b (a*x)).val

def H2 : Prop :=
  ∀ (V : Type) [AddCommGroup V] (X : V → AlgebraicClosure ℚ) (z : AlgebraicClosure ℚ),
    (∀ v, v ≠ 0 → ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ z = X v) →
    (∀ v w, v ≠ 0 → w ≠ 0 → X v = X w → v = w ∨ v = -w) →
    Nat.card V ≤ 2 * (minpoly ℚ z).natDegree + 1

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.H2 := by
  intro cartan count j hj m hp big
  dsimp only
  intro u valid
  let E := ofJ j
  have ej : E.j = j := ofJ_j _
  have noncm : E.j ∉ cmJInvariants := ej.symm ▸ hj
  let p := 2*m+1
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hWE : W.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  obtain ⟨s,hs,h4,h6,hfix⟩ := rational_normalization E noncm
  rw [ej] at h4 h6
  obtain ⟨P,hp0,tors,hx⟩ := point_of_seq (W := W) s _ h4 h6 hs m (by omega) u valid
  obtain ⟨K,f,hc,b,mul⟩ := cartan E noncm p hp big
  let t : T := ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr tors⟩
  obtain ⟨x,hx'⟩ := b.surjective t
  have nx : x ≠ 0 := by
    intro eq
    rw [eq,map_zero] at hx'
    exact hp0 (congrArg Subtype.val hx'.symm)
  let X (v : T) := s*(12*v.val.xRep 0+W.b₂)
  have sur (v : T) (nv : v ≠ 0) :
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ (u 1) = X v := by
    obtain ⟨y,rfl⟩ := b.surjective v
    have ny : y ≠ 0 := fun e => nv (by rw [e,map_zero])
    obtain ⟨σ,hσ⟩ := mul (y/x) (div_ne_zero ny nx)
    have move := hσ x
    rw [hx',div_mul_cancel₀ y nx] at move
    refine ⟨σ,?_⟩
    unfold X
    rw [← hx,map_mul,map_add,map_mul,map_ofNat,(hfix σ).1,(hfix σ).2,xrep_galois E σ]
    exact congrArg (fun R : W.toAffine.Point => s*(12*R.xRep 0+W.b₂)) move
  have fiber (v w : T) (hv : v ≠ 0) (hw : w ≠ 0) (eq : X v = X w) :
      v = w ∨ v = -w := by
    exact ((norm_same (W := W) hs (P := v.val) (Q := w.val)
      (fun h => hv (Subtype.ext h)) (fun h => hw (Subtype.ext h))).mp eq).imp
        (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have lower := count T X (u 1) sur fiber
  rw [← Nat.card_congr b.toEquiv,hc] at lower
  have inc : p+1 ≤ p^2 := by
    have n : 37 < p := big
    nlinarith
  exact Nat.le_of_succ_le_succ (inc.trans lower)

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H2_R1
