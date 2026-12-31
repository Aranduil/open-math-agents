import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3
import Mathlib

/-!
# A bounded image-order test for the exceptional denominator case

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

The unbounded input H1 is the large-prime full-image statement with a
torsion basis. The cutoff matches constantterm/gln at 9924a353,
AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion,
serreUniformityRatAbove with b = 142. This reduction does not import GLN.
The passage from its period-lattice CM convention to the list of rational
singular moduli is also part of H1.

Below the cutoff H2 asks only for divisibility of a finite image order.
The prime interval is finite, but the rational curves are not bounded.
H3 handles the full group and H4 turns Cauchy's theorem into an exact
p-cycle on the normalized line. No subgroup classification is used.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H3_R1
open OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.TorsionPlanes
open SerreUniformity WeierstrassCurve Affine
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 2^2^142 < p →
      let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
      Nonempty ((Fin 2 → ZMod p) ≃+ T) ∧ HasFullTorsionAction E p

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p → p ≤ 2^2^142 → (∃ a : ℕ, E.j.den = a^p) →
      let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
      letI : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
      ∀ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (T ≃ₗ[ZMod p] T),
        (∀ σ P, (ρ σ P).val = Point.map (W' := E) σ.toAlgHom P.val) →
        p ∣ Nat.card ρ.range

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V],
    Nonempty ((Fin 2 → ZMod p) ≃+ V) → p ∣ Nat.card (V ≃ₗ[ZMod p] V)

def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
      (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V)),
      p ∣ Nat.card ρ.range → ∀ X : V → AlgebraicClosure ℚ,
        (∀ σ v, σ (X v) = X (ρ σ v)) →
        (∀ v w, v ≠ 0 → w ≠ 0 → X v = X w → v = w ∨ v = -w) →
        ∃ v : V, v ≠ 0 ∧ ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
          (MulAction.orbit H (X v)).ncard = p

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.H3 := by
  intro high low count cycle j hj m hp big den
  let E := ofJ j
  have ej : E.j = j := ofJ_j _
  have noncm : E.j ∉ cmJInvariants := ej.symm ▸ hj
  let p := 2*m+1
  have inst : Fact p.Prime := ⟨hp⟩
  have h2 : 2 < p := by unfold p; omega
  let W := E.baseChange (AlgebraicClosure ℚ)
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  have fin : Finite T := (points_le_sq (p := p) W h2).1
  obtain ⟨ρ,hρ⟩ := torsion_action E p
  have d : p ∣ Nat.card ρ.range := by
    rcases le_or_gt p (2^2^142) with small|large
    · exact low E noncm p hp big small (by rw [ej]; exact den) ρ hρ
    obtain ⟨basis,full⟩ := high E noncm p hp large
    have onto : Function.Surjective ρ := by
      intro f
      obtain ⟨σ,hσ⟩ := full f.toAddEquiv
      exact ⟨σ,LinearEquiv.ext (fun P => Subtype.ext ((hρ σ P).trans (hσ P)))⟩
    rw [MonoidHom.range_eq_top.mpr onto,Subgroup.card_top]
    exact count p T basis
  obtain ⟨s,hs,h4,h6,hfix⟩ := rational_normalization E noncm
  let X (v : T) := -(s*(12*v.val.xRep 0+W.b₂)+1)/12
  have equiv (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (v : T) :
      σ (X v) = X (ρ σ v) := by
    unfold X
    rw [map_div₀,map_neg,map_add,map_one,map_ofNat,map_mul,map_add,map_mul,map_ofNat,
      (hfix σ).1,(hfix σ).2,xrep_galois E σ,hρ]
  have fiber (v w : T) (hv : v ≠ 0) (hw : w ≠ 0) (eq : X v = X w) :
      v = w ∨ v = -w := by
    unfold X at eq
    rw [div_left_inj' (by norm_num : (12 : AlgebraicClosure ℚ) ≠ 0),neg_inj,add_left_inj] at eq
    exact ((norm_same (W := W) hs (P := v.val) (Q := w.val)
      (fun h => hv (Subtype.ext h)) (fun h => hw (Subtype.ext h))).mp eq).imp
        (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  obtain ⟨v,nv,H,orb⟩ := cycle p h2 T ρ d X equiv fiber
  have valid := seq_of_point (W := W) s _ h4 h6 hs m (by omega) hp v.val
    (fun h => nv (Subtype.ext h)) (AddSubgroup.torsionBy.nsmul_iff.mp v.property)
  rw [ej] at valid
  refine ⟨(fun n : ℕ => s*(12*(n • v.val).xRep 0 + W.b₂)),valid,H,?_⟩
  dsimp only
  rw [one_smul]
  exact dvd_of_eq orb.symm

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H3_R1
