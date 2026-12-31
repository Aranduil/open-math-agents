import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_hauptmodulFive_of_not_modRepIsIrreducible.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_exists_hauptmodulFive_of_kernelQuadratic.lean
-- Adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# The parameter on X₀(5) from a stable cyclic subgroup

The two abscissae of the nonzero points, translated by b₂ / 12, form a
Galois-stable pair interchanged by doubling. Their monic quadratic gives a
rational parameter v. Its discriminant d recovers c₄ = d (v² + 10v + 5)
and Δ = d³ v. These two identities avoid a high-degree elimination.
-/

namespace X15

open WeierstrassCurve
open scoped Classical

private def Dup5 {K : Type} [Field K] (A B x z : K) : Prop :=
  z * (4 * x ^ 3 + 4 * A * x + 4 * B) =
    x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2

private lemma dup5_of_slope {K : Type} [Field K] (A B x z u m : K)
    (hd : u ^ 2 = 4 * x ^ 3 + 4 * A * x + 4 * B)
    (hm : m * u = 3 * x ^ 2 + A) (hz : z + 2 * x = m ^ 2) :
    Dup5 A B x z := by
  have e : (z + 2 * x) * (4 * x ^ 3 + 4 * A * x + 4 * B) = (3 * x ^ 2 + A) ^ 2 := by
    rw [hz, ← hd, ← mul_pow, hm]
  unfold Dup5
  linear_combination e

set_option maxHeartbeats 500000 in
private lemma dup5_point {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) {x y z w : K}
    (h : E.toAffine.Nonsingular x y) (g : E.toAffine.Nonsingular z w)
    (e : (2 : ℕ) • Affine.Point.some x y h = Affine.Point.some z w g) :
    Dup5 (-E.c₄ / 48) (-E.c₆ / 864) (x + E.b₂ / 12) (z + E.b₂ / 12) := by
  have hy : y ≠ E.toAffine.negY x y := by
    intro hy
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hy] at e
    exact Affine.Point.some_ne_zero g e.symm
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at e
  have hx := (Affine.Point.some.inj e).1
  refine dup5_of_slope _ _ _ _ (y - E.toAffine.negY x y)
    (E.toAffine.slope x x y y + E.a₁ / 2) ?_ ?_ ?_
  · have he : y ^ 2 + E.a₁ * x * y + E.a₃ * y =
        x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := (Affine.equation_iff ..).mp h.1
    simp only [Affine.negY, toAffine, c₄, c₆, b₂, b₄, b₆]
    linear_combination 4 * he
  · rw [Affine.slope_of_Y_ne rfl hy, add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    simp only [Affine.negY, toAffine, c₄, b₂, b₄]
    ring
  · rw [← hx]
    simp only [Affine.addX, toAffine, b₂]
    ring

private lemma dup5_swapped {K : Type} [Field K] (A B x z : K)
    (hne : x ≠ z) (h₁ : Dup5 A B x z) (h₂ : Dup5 A B z x) :
    (2 * A * (-(x + z)) - 4 * B - (-(x + z)) ^ 3 + 6 * (-(x + z)) * (x * z) = 0) ∧
    (A ^ 2 - 2 * A * (x * z) + 4 * B * (-(x + z)) -
      (-(x + z)) ^ 2 * (x * z) + 5 * (x * z) ^ 2 = 0) := by
  unfold Dup5 at h₁ h₂
  have h : 2 * A * (-(x + z)) - 4 * B - (-(x + z)) ^ 3 +
      6 * (-(x + z)) * (x * z) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h₂ - h₁
  refine ⟨h, ?_⟩
  linear_combination -h₁ - x * h

private lemma x_in_five_pair {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) {x y z w a b : K}
    (h : E.toAffine.Nonsingular x y) (g : E.toAffine.Nonsingular z w)
    (k : E.toAffine.Nonsingular a b)
    (h5 : (5 : ℕ) • Affine.Point.some x y h = 0)
    (h2 : (2 : ℕ) • Affine.Point.some x y h = Affine.Point.some z w g)
    {n : ℕ} (hn : Affine.Point.some a b k = n • Affine.Point.some x y h) :
    a = x ∨ a = z := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : addOrderOf (Affine.Point.some x y h) = 5 :=
    addOrderOf_eq_prime h5 (Affine.Point.some_ne_zero h)
  have h3 : (3 : ℕ) • Affine.Point.some x y h = -Affine.Point.some z w g := by
    rw [← h2, eq_neg_iff_add_eq_zero, ← add_nsmul]
    exact h5
  have h4 : (4 : ℕ) • Affine.Point.some x y h = -Affine.Point.some x y h := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]
    exact h5
  rw [← mod_addOrderOf_nsmul, ho] at hn
  have hm : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hm with e | e | e | e | e
  · rw [e, zero_smul] at hn
    exact (Affine.Point.some_ne_zero k hn).elim
  · rw [e, one_smul] at hn
    exact Or.inl (Affine.Point.some.inj hn).1
  · rw [e, h2] at hn
    exact Or.inr (Affine.Point.some.inj hn).1
  · rw [e, h3, Affine.Point.neg_some] at hn
    exact Or.inr (Affine.Point.some.inj hn).1
  · rw [e, h4, Affine.Point.neg_some] at hn
    exact Or.inl (Affine.Point.some.inj hn).1

set_option maxHeartbeats 500000 in
private lemma five_pair {K : Type} [Field K] [CharZero K] [DecidableEq K]
    [Algebra ℚ K]
    (W : WeierstrassCurve ℤ) (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0)
    (h5 : (5 : ℕ) • P = 0)
    (hstable : ∀ σ : K ≃ₐ[ℚ] K, ∃ n : ℕ,
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = n • P) :
    ∃ X Z : K, X ≠ Z ∧
      (∀ σ : K ≃ₐ[ℚ] K, σ (-(X + Z)) = -(X + Z) ∧ σ (X * Z) = X * Z) ∧
      Dup5 (-(W.baseChange K).c₄ / 48) (-(W.baseChange K).c₆ / 864) X Z ∧
      Dup5 (-(W.baseChange K).c₄ / 48) (-(W.baseChange K).c₆ / 864) Z X := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : addOrderOf P = 5 := addOrderOf_eq_prime h5 hP
  have hne (k : ℕ) (hk : ¬ 5 ∣ k) : k • P ≠ 0 :=
    fun h => hk (ho ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  rcases P with _ | ⟨x, y, h⟩
  · exact (hP rfl).elim
  rcases h2 : (2 : ℕ) • Affine.Point.some x y h with _ | ⟨z, w, g⟩
  · exact (hne 2 (by norm_num) h2).elim
  have h4 : (2 : ℕ) • Affine.Point.some z w g = -Affine.Point.some x y h := by
    rw [← h2, ← mul_nsmul, eq_neg_iff_add_eq_zero, ← succ_nsmul]
    exact h5
  have hxz : x ≠ z := by
    intro e
    rcases (Affine.Point.X_eq_iff (h₁ := h) (h₂ := g)).mp e with he | he
    · have hh : Affine.Point.some x y h + Affine.Point.some x y h =
          Affine.Point.some x y h := by rw [← two_nsmul, h2, ← he]
      exact hP (add_eq_left.mp hh)
    · apply hne 3 (by norm_num)
      rw [succ_nsmul, h2, he, add_neg_cancel]
  let t := (W.baseChange K).b₂ / 12
  refine ⟨x + t, z + t, fun e => hxz (add_right_cancel e), ?_,
    dup5_point (W.baseChange K) h g h2, ?_⟩
  · intro σ
    obtain ⟨n, hn⟩ := hstable σ
    have hn' : Affine.Point.map (W' := W.toAffine) σ.toAlgHom (Affine.Point.some z w g) =
        (2 * n) • Affine.Point.some x y h := by
      rw [← h2, map_nsmul, hn, ← mul_nsmul]
      all_goals rw [Nat.mul_comm]
    rw [Affine.Point.map_some] at hn hn'
    have hx : σ x = x ∨ σ x = z := x_in_five_pair (W.baseChange K) h g
      ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h) h5 h2 hn
    have hz : σ z = x ∨ σ z = z := x_in_five_pair (W.baseChange K) h g
      ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr g) h5 h2 hn'
    have ht : σ t = t := by
      simp only [t, WeierstrassCurve.baseChange, map_b₂, eq_intCast, map_div₀, map_intCast, map_ofNat]
    simp only [map_neg, map_add, map_mul, ht]
    rcases hx with hx | hx <;> rcases hz with hz | hz
    · exact (hxz (σ.injective (hx.trans hz.symm))).elim
    · rw [hx, hz]
      exact ⟨rfl, rfl⟩
    · rw [hx, hz]
      exact ⟨congrArg Neg.neg (add_comm _ _), mul_comm _ _⟩
    · exact (hxz (σ.injective (hx.trans hz.symm))).elim
  · rw [Affine.Point.neg_some] at h4
    exact dup5_point (W.baseChange K) g ((Affine.nonsingular_neg ..).mpr h) h4

/- The kernel polynomial is X² + pX + q. Its roots are distinct, so
the formula for v has denominator d = p² - 4q. -/
set_option maxHeartbeats 500000 in
private lemma five_formula (A B p q : ℚ) (hd : p ^ 2 - 4 * q ≠ 0)
    (h₃ : 2 * A * p - 4 * B - p ^ 3 + 6 * p * q = 0)
    (h₄ : A ^ 2 - 2 * A * q + 4 * B * p - p ^ 2 * q + 5 * q ^ 2 = 0) :
    ∃ v : ℚ, (v ^ 2 + 10 * v + 5) ^ 3 * (-16 * (4 * A ^ 3 + 27 * B ^ 2)) =
      (-48 * A) ^ 3 * v := by
  obtain ⟨v, hv⟩ : ∃ v : ℚ, (p ^ 2 - 4 * q) * v = 4 * A - 7 * p ^ 2 + 40 * q :=
    ⟨(4 * A - 7 * p ^ 2 + 40 * q) / (p ^ 2 - 4 * q), mul_div_cancel₀ _ hd⟩
  let d := p ^ 2 - 4 * q
  have hp : d * (v ^ 2 + 22 * v + 125) = 36 * p ^ 2 := by
    apply mul_left_cancel₀ hd
    dsimp only [d]
    linear_combination 16 * (h₄ + p * h₃) +
      ((p ^ 2 - 4 * q) * v + (4 * A - 7 * p ^ 2 + 40 * q) + 22 * (p ^ 2 - 4 * q)) * hv
  have hc : d * (v ^ 2 + 10 * v + 5) = -48 * A := by
    dsimp only [d] at hp ⊢
    linear_combination hp - 12 * hv
  have hb : p * d * (1 - 4 * v - v ^ 2) = 144 * B := by
    dsimp only [d] at hp ⊢
    linear_combination -p * hp + 18 * p * hv + 36 * h₃
  have hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) = d ^ 3 * v := by
    have e : (d * (v ^ 2 + 10 * v + 5)) ^ 3 -
        36 * (p * d * (1 - 4 * v - v ^ 2)) ^ 2 = 1728 * d ^ 3 * v := by
      linear_combination d ^ 2 * (1 - 4 * v - v ^ 2) ^ 2 * hp
    rw [hc, hb] at e
    linear_combination (1 / 1728 : ℚ) * e
  refine ⟨v, ?_⟩
  rw [hΔ, ← hc]
  ring

private lemma five_parameter {K : Type} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    (A B : ℚ) (x z : K) (hne : x ≠ z)
    (hfixed : ∀ σ : K ≃ₐ[ℚ] K, σ (-(x + z)) = -(x + z) ∧ σ (x * z) = x * z)
    (h₁ : Dup5 (algebraMap ℚ K A) (algebraMap ℚ K B) x z)
    (h₂ : Dup5 (algebraMap ℚ K A) (algebraMap ℚ K B) z x) :
    ∃ v : ℚ, (v ^ 2 + 10 * v + 5) ^ 3 * (-16 * (4 * A ^ 3 + 27 * B ^ 2)) =
      (-48 * A) ^ 3 * v := by
  obtain ⟨p, hp⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ) (-(x + z))).mpr (fun σ => (hfixed σ).1)
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ) (x * z)).mpr (fun σ => (hfixed σ).2)
  obtain ⟨h₃, h₄⟩ := dup5_swapped _ _ x z hne h₁ h₂
  refine five_formula A B p q ?_ ?_ ?_
  · intro h
    have he := congrArg (algebraMap ℚ K) h
    rw [map_sub, map_pow, map_mul, map_ofNat, hp, hq, map_zero] at he
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination he)))
  · apply (algebraMap ℚ K).injective
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero, hp, hq]
    exact h₃
  · apply (algebraMap ℚ K).injective
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero, hp, hq]
    exact h₄

theorem five : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let K := AlgebraicClosure ℚ
    ∀ P : (W.baseChange K).toAffine.Point, P ≠ 0 → (5 : ℕ) • P = 0 →
      (∀ σ : K ≃ₐ[ℚ] K, ∃ n : ℕ,
        WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = n • P) →
      ∃ v : ℚ, (v ^ 2 + 10 * v + 5) ^ 3 * (W.Δ : ℚ) = (W.c₄ : ℚ) ^ 3 * v := by
  intro W _ K P hP h5 hstable
  haveI : Normal ℚ K := by
    have h : @Normal ℚ K _ _ (AlgebraicClosure.instAlgebra ℚ) := inferInstance
    exact h
  haveI : Algebra.IsAlgebraic ℚ K := by
    have h : @Algebra.IsAlgebraic ℚ K _ _ (AlgebraicClosure.instAlgebra ℚ) := inferInstance
    exact h
  haveI : Algebra.IsSeparable ℚ K := by
    have h : @Algebra.IsSeparable ℚ K _ _ (AlgebraicClosure.instAlgebra ℚ) := inferInstance
    exact h
  haveI : IsGalois ℚ K := ⟨⟩
  obtain ⟨x, z, hne, hfixed, h₁, h₂⟩ := five_pair W P hP h5 hstable
  let A := -(W.c₄ : ℚ) / 48
  let B := -(W.c₆ : ℚ) / 864
  have hA : algebraMap ℚ K A = -(W.baseChange K).c₄ / 48 := by
    simp only [A, WeierstrassCurve.baseChange, map_c₄, eq_intCast, map_div₀, map_neg,
      map_intCast, map_ofNat]
  have hB : algebraMap ℚ K B = -(W.baseChange K).c₆ / 864 := by
    simp only [B, WeierstrassCurve.baseChange, map_c₆, eq_intCast, map_div₀, map_neg,
      map_intCast, map_ofNat]
  obtain ⟨v, hv⟩ := five_parameter A B x z hne hfixed
    (by rw [hA, hB]; exact h₁) (by rw [hA, hB]; exact h₂)
  have hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) = (W.Δ : ℚ) := by
    have hc := congrArg (Int.cast : ℤ → ℚ) W.c_relation
    push_cast at hc
    dsimp only [A, B]
    linear_combination (-1 / 1728 : ℚ) * hc
  have hc : -48 * A = (W.c₄ : ℚ) := by dsimp only [A]; ring
  rw [hΔ, hc] at hv
  exact ⟨v, hv⟩

end X15

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := X15.five
