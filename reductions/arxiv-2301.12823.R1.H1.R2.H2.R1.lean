import OMAReductions.R_arxiv_2301_12823_R1_H1_R2
import Mathlib

/-!
# Two Frobenius fields from one full torsion image

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
It suffices to take a single auxiliary prime at least five.
The large-image and Frobenius inputs are modeled on constantterm/gln,
AbcConjecture/SerreUniformity/Proof/SerreUniformityQuestion.lean and
GaussianModel/Foundations/SlidingFunctions/EllipticCurves/TateModule.lean.
The Frobenius condition is only imposed on one torsion point at a time.

For the last calculation we reuse our finite-field separation argument in
SatoTateConjecture.satoTate_conjecture.R2.H2.R1.H2.R1.
-/
namespace OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1
open OMA.S_arxiv_2301_12823 WeierstrassCurve Matrix
open scoped Classical MatrixGroups

/-- The rational case of large image outside the listed CM invariants.
One level for each curve suffices, and a torsion injection is enough. -/
def H1 : Prop :=
  ∀ A B : ℤ, discriminant A B ≠ 0 → jInvariant A B ∉ cmJInvariants →
    let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧
      ∃ e : (Fin 2 → ZMod ℓ) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        Function.Injective e ∧ ∀ g : GL (Fin 2) (ZMod ℓ),
          ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
            Affine.Point.map (W' := W) σ.toAlgHom (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ v)

/-- Realize the Frobenius polynomial relation at a good prime for a
specified torsion point and a specified arithmetic automorphism. -/
def H2 : Prop :=
  ∀ A B : ℤ, discriminant A B ≠ 0 →
    let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
    ∀ ℓ : ℕ, ℓ.Prime → ∀ P : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
      ℓ • P = 0 → ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        let u := Affine.Point.map (W' := W) σ.toAlgHom
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ discriminant A B ∧
          u (u P) + (p : ℤ) • P = frobeniusTrace A B p • u P

/-- Reading both coefficients off the orbit of a cyclic vector. -/
def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (S : Type) (u : S → G →+ G) (ℓ : ℕ), ℓ.Prime →
    ∀ (e : (Fin 2 → ZMod ℓ) →+ G), Function.Injective e →
    (∀ g : GL (Fin 2) (ZMod ℓ), ∃ s, ∀ v, u s (e v) =
      e ((g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ v)) →
    ∀ (good : ℕ → Prop) (a : ℕ → ℤ),
    (∀ P, ℓ • P = 0 → ∀ s, ∃ p, good p ∧ u s (u s P) + (p : ℤ) • P = a p • u s P) →
    ∀ d : ZMod ℓ, d ≠ 0 → ∃ p, good p ∧ (p : ZMod ℓ) = d ∧ (a p : ZMod ℓ) = 1

theorem separate {ℓ : ℕ} (hl : ℓ.Prime) (h5 : 5 ≤ ℓ) {X : Type}
    (t n : X → ℤ) (G : X → Prop)
    (surj : ∀ d : ZMod ℓ, d ≠ 0 → ∃ x, G x ∧ (n x : ZMod ℓ) = d ∧ (t x : ZMod ℓ) = 1) :
    ∃ p q, G p ∧ G q ∧ t p ≠ 0 ∧ t q ≠ 0 ∧
      ¬ IsSquare ((t p ^ 2 - 4 * n p) * (t q ^ 2 - 4 * n q)) := by
  let : Fact ℓ.Prime := ⟨hl⟩
  have hn (k : ℕ) (hk : 0 < k) (hu : k < ℓ) : (k : ZMod ℓ) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hk hu ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h2 : (2 : ZMod ℓ) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod ℓ) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h4 : (4 : ZMod ℓ) ≠ 0 := by simpa using hn 4 (by decide) (by omega)
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => hu ⟨1, by rw [← h, one_mul]⟩
  obtain ⟨p, gp, np, tp⟩ := surj (-3 / 4) (div_ne_zero (neg_ne_zero.mpr h3) h4)
  obtain ⟨q, gq, nq, tq⟩ := surj ((1 - u) / 4) (div_ne_zero hu1 h4)
  refine ⟨p,q,gp,gq,fun h => ?_,fun h => ?_,?_⟩
  · simp [h] at tp
  · simp [h] at tq
  rintro ⟨z,hz⟩
  have eq := congrArg (Int.castRingHom (ZMod ℓ)) hz
  simp only [map_mul, map_sub, map_pow, map_ofNat, Int.coe_castRingHom, np, nq, tp, tq] at eq
  rw [mul_div_cancel₀ _ h4, mul_div_cancel₀ _ h4] at eq
  apply hu
  refine ⟨(z : ZMod ℓ) / 2, ?_⟩
  field_simp
  linear_combination eq

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2301_12823_R1_H1_R2.H2 := by
  intro image frob companion A B hd hj
  let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
  let u := fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
    Affine.Point.map (W' := W) σ.toAlgHom
  let good (p : ℕ) := p.Prime ∧ ¬(p : ℤ) ∣ discriminant A B
  obtain ⟨ℓ,pr,ge,e,inj,lift⟩ := image A B hd hj
  have congruences := companion _ _ u ℓ pr e inj lift good
    (frobeniusTrace A B) (by
      intro P hP σ
      obtain ⟨p,hp,nd,rel⟩ := frob A B hd ℓ pr P hP σ
      exact ⟨p,⟨hp,nd⟩,rel⟩)
  obtain ⟨p,q,⟨hp,dp⟩,⟨hq,dq⟩,a,b,t⟩ := separate pr ge (frobeniusTrace A B)
    (fun p : ℕ => (p : ℤ)) good (by simpa using congruences)
  exact ⟨p,q,hp,hq,dp,dq,a,b,t⟩

end OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1
