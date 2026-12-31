import OMAReductions.R_arxiv_2603_24915_R1_H1_R1
import Mathlib

/-!
# From individual large image to a two-curve orbit

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).

H1 is the rational large-image theorem in the form of constantterm/gln,
AbcConjecture/SerreUniformity/Statement/SerreUniformityQuestion.lean,
SerreUniformityRatAbove with existential bound. H2 is the classical list
of rational singular moduli (Bilu, Luca and Masser, Collinear CM-points,
Table 1). The equalities of j-invariants below check both normalisations.

H3 isolates the extra arithmetic for two curves. At each large prime
only ONE point of F has to leave its cyclic subgroup under an element
fixing E[p] pointwise. In particular it suffices that the kernel on E
have non-scalar action on F. H4 is the finite group argument by conjugation.
No independence between different prime levels is used.
-/

open Filter WeierstrassCurve OMA.S_arxiv_2603_24915
open scoped Classical MatrixGroups

namespace OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) (p : ℕ), E.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (E.map σ).c₄ / 12 ∧ L.g₃ = (E.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → C < p →
      ∃ e : (Fin 2 → ZMod p) →+ Points E,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ v,
          Affine.Point.map (W' := E) σ.toAlgHom (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def H2 : Prop :=
  ∀ (L : PeriodPair) (q : ℚ),
    (q : ℂ) = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) →
    (∃ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) ∧ ¬ ∃ n : ℤ, α = n) →
      q ∈ cmJValues

def H3 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar]
      OMA.S_arxiv_2603_24915.FunctionField F) →
    ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ (σ : Qbar ≃ₐ[ℚ] Qbar) (P : Points F), p • P = 0 ∧
      (∀ T : Points E, p • T = 0 → Affine.Point.map (W' := E) σ.toAlgHom T = T) ∧
      ∀ a : ℤ, Affine.Point.map (W' := F) σ.toAlgHom P ≠ a • P

def H4 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (E F : WeierstrassCurve ℚ),
    let large := fun W : WeierstrassCurve ℚ =>
      ∃ e : (Fin 2 → ZMod p) →+ Points W,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ v,
          Affine.Point.map (W' := W) σ.toAlgHom (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)
    large E → large F →
    (∃ (σ : Qbar ≃ₐ[ℚ] Qbar) (P : Points F), p • P = 0 ∧
      (∀ T : Points E, p • T = 0 → Affine.Point.map (W' := E) σ.toAlgHom T = T) ∧
      ∀ a : ℤ, Affine.Point.map (W' := F) σ.toAlgHom P ≠ a • P) →
    let Y := {P : Torsion E p // P.val ≠ 0} × {P : Torsion F p // P.val ≠ 0}
    ∀ x y : Y, ∃ g : Qbar ≃ₐ[ℚ] Qbar,
      Affine.Point.map (W' := E) g.toAlgHom x.1.val.val = y.1.val.val ∧
      Affine.Point.map (W' := F) g.toAlgHom x.2.val.val = y.2.val.val

theorem j_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.j = E.c₄ ^ 3 / E.Δ := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', div_eq_mul_inv, mul_comm]

theorem lattice_j (E : WeierstrassCurve ℚ) [E.IsElliptic] (σ : ℚ →+* ℂ) (L : PeriodPair)
    (h : L.g₂ = (E.map σ).c₄ / 12 ∧ L.g₃ = (E.map σ).c₆ / 216) :
    (E.j : ℂ) = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  have castσ (x : ℚ) : σ x = (x : ℂ) := by simp
  have hd : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (E.Δ : ℂ) := by
    have e := (E.map σ).c_relation
    rw [map_c₄, map_c₆, map_Δ, castσ, castσ, castσ] at e
    rw [h.1, h.2, map_c₄, map_c₆, castσ, castσ]
    linear_combination -1/1728 * e
  rw [hd, j_eq, h.1, map_c₄, castσ, Rat.cast_div, Rat.cast_pow]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_24915_R1_H1_R1.H3 := by
  rintro ⟨C, image⟩ table move orbit E F hE hF e f sep
  have nc (W : WeierstrassCurve ℚ) [W.IsElliptic] (j : W.j ∉ cmJValues)
      (σ : ℚ →+* ℂ) (L : PeriodPair)
      (h : L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216)
      (α : ℂ) (ha : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) : ∃ n : ℤ, α = n := by
    by_contra fail
    exact j (table L W.j (lattice_j W σ L h) ⟨α,ha,fail⟩)
  filter_upwards [eventually_gt_atTop C, move E F e f sep] with p h k hp
  exact orbit p hp E F (image E p hE.isUnit.ne_zero (nc E e) hp h)
    (image F p hF.isUnit.ne_zero (nc F f) hp h) (k hp)

end OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1
