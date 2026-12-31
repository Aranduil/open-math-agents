import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1
import Mathlib

/-!
# Realizing the action on one point by an arithmetic Frobenius

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
H1 is the finite-coordinate form of Chebotarev density. H2 is the
characteristic polynomial on torsion at almost all primes. The
Frobenius convention is that of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
GaussianModel/Foundations/Statement/GaloisSystems.lean.
H3 compares projective and affine counts. H4 records the finite support
of a torsion point's Galois action and in fact holds for any point.
We use H4 twice since both the action and its square must agree.
-/
namespace OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1

open NumberField WeierstrassCurve OMA.S_arxiv_2301_12823
open scoped Classical

def H1 : Prop :=
  ∀ (N : ℕ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (T : Finset (AlgebraicClosure ℚ)),
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ ∃ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∃ 𝔭 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔭.IsPrime ∧ (p : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔭 ∧
        ∀ x, τ • x - x ^ p ∈ 𝔭) ∧ ∀ x ∈ T, τ x = σ x

def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ∀ ℓ : ℕ, ℓ.Prime →
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∃ 𝔭 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔭.IsPrime ∧ (p : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔭 ∧
          ∀ x, τ • x - x ^ p ∈ 𝔭) →
        ∀ P : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point, ℓ • P = 0 →
          let u := Affine.Point.map (W' := W) τ.toAlgHom
          u (u P) + (p : ℤ) • P =
            ((p : ℤ) + 1 - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ)) • u P

def H3 : Prop :=
  ∀ (A B : ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ discriminant A B →
    let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
    (p : ℤ) + 1 - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ) = frobeniusTrace A B p

def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point),
    ∃ T : Finset (AlgebraicClosure ℚ),
      ∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x ∈ T, τ x = σ x) →
        Affine.Point.map (W' := W) τ.toAlgHom P = Affine.Point.map (W' := W) σ.toAlgHom P

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1.H2 := by
  intro dense polynomial count support A B hd W ℓ pr P killed σ
  have he : W.Δ = discriminant A B := by
    simp [W,Δ,b₂,b₄,b₆,discriminant]
    ring
  obtain ⟨N,law⟩ := polynomial W (he.symm ▸ hd) ℓ pr
  obtain ⟨S,a⟩ := support W P
  obtain ⟨T,b⟩ := support W (Affine.Point.map (W' := W) σ.toAlgHom P)
  obtain ⟨p,hp,large,τ,frob,m⟩ := dense (max N ((discriminant A B).natAbs+1)) σ (S ∪ T)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ge,gt⟩ := max_le_iff.mp large
  have good : ¬ (p : ℤ) ∣ discriminant A B := by
    intro h
    have h' := Int.natAbs_le_of_dvd_ne_zero h hd
    simp at h'
    omega
  have act := a σ τ fun x hx => m x (Finset.mem_union_left _ hx)
  have twice := b σ τ fun x hx => m x (Finset.mem_union_right _ hx)
  have rel := law p ge τ frob P killed
  have eq : (p : ℤ) + 1 - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ) =
      frobeniusTrace A B p := count A B p good
  exact ⟨p,hp,good,by simpa only [act,twice,eq] using rel⟩
end OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1
