import OMAReductions.R_arxiv_1812_04133_R1_H2_R1
import Mathlib

/-!
# Bounding both coordinates of a first failure

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 is SerreUniformityRatAbove at b = 142 from constantterm/gln,
AbcConjecture/SerreUniformity/Statement/SerreUniformityQuestion.lean,
at 9924a353b78b2920c20fdf585ae0e302d6206451, under Apache License 2.0.
H2 is the rational singular moduli table in lattice normalization
(Bilu, Luca and Masser, arXiv:1503.08378, Table 1).
H3 concerns every rational curve, including CM. It detects the first
failed exponent and the obstruction in any matrix coordinates there.
-/
namespace OMA.R_arxiv_1812_04133_R1_H2_R1_H1_R1
open OMA.S_arxiv_1812_04133 Matrix WeierstrassCurve
open scoped Classical MatrixGroups

def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 142 < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def H2 : Prop :=
  ∀ (L : PeriodPair) (q : ℚ),
    (q : ℂ) = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) →
    (∃ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) ∧ ¬ ∃ n : ℤ, α = n) →
      q ∈ cmInvariants

def H3 : Prop :=
  ∀ (E : RationalCurve) (p k : ℕ), p.Prime →
    IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p^i)} k →
    k ≤ (if p = 2 then 3 else if p = 3 then 2 else 1) ∧
    ∀ b : (Fin 2 → ZMod (p^k)) →+ GeometricPoint E,
      (Function.Injective b ∧ ∀ P, p^k • P = 0 → P ∈ b.range) →
      ¬ ∀ g : GL (Fin 2) (ZMod (p^k)), ∃ σ : Closure ≃ₐ[ℚ] Closure, ∀ v,
        Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) = b (g.val *ᵥ v)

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

theorem one_layer (p k n : ℕ) (hn : 2 ≤ n) (hp : 2 ^ n < p)
    (pos : 0 < k) (hk : k ≤ (if p = 2 then 3 else if p = 3 then 2 else 1)) :
    k = 1 := by
  have four : 4 < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (show 0 < 2 by decide) hn) hp
  split_ifs at hk <;> omega

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_04133_R1_H2_R1.H1 := by
  intro uniform table layers E hj p k hp bad
  obtain ⟨hk,obs⟩ := layers E p k hp bad
  refine ⟨le_of_not_gt ?_,hk⟩
  intro large
  have ke := one_layer p k (2^142) (by norm_num) large bad.1.1 hk
  subst k
  rw [pow_one] at obs
  have inst := E.property
  have nz : E.val.Δ ≠ 0 := by simpa only [coe_Δ'] using E.val.Δ'.ne_zero
  obtain ⟨b,hb,full⟩ := uniform E.val p nz (by
    intro σ L h α hα
    by_contra fail
    exact hj (table L E.val.j (lattice_j E.val σ L h) ⟨α,hα,fail⟩)) hp large
  exact obs b hb full

end OMA.R_arxiv_1812_04133_R1_H2_R1_H1_R1
