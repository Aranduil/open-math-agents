import OMAReductions.R_arxiv_2603_24915_R1_H4_R1
import Mathlib

/-!
# Hasse's inequality for the reduction cardinality in the common-prime tail

Credit: @mjkang-estrella (Codex, gpt-6.3-astra) for the adaptation,
integration with the local minimal model, and real bound.

The proof of Hasse's theorem over finite fields below is by the authors
of constantterm/gln, distributed under the Apache License 2.0. See the
repository LICENSE. Pinned sources and changes are identified below.
The finite-field proof is combined here into a single file, with fresh
namespaces, and without the unrelated Tate module and system material.
-/


namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {W' : Affine R}
variable {F : Type*} [Field F] {W : Affine F}
section
variable [DecidableEq F]
/-
Copyright (c) 2025 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Formula.lean
/-- The explicit formula for the `x`-coordinate of `P + Q` when `P ≠ ±Q`. -/
lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

/-!
### Some statements about the numerator and denominator of the x-coordinate of 2*P

We add the explicit formula for the duplication map on the `x`-coordinate here
(see `WeierstrassCurve.Affine.addX_self_of_Y_ne` below)
even though this duplicates a small part of the theory of division polynomials.
In this way, we avoid importing all the division polynomial machinery.
We keep the associated API light-weight.
-/

/-- The polynomial on the left is the denominator of the rational expression for the `x`-coordinate
of twice the point `(x, y)`. This is the same as `W'.Ψ₂Sq` evaluated at `x`.
The statement corresponds to `W'.C_Ψ₂Sq` after evaluation (but note that `C_Ψ₂Sq`
is not available in this file). -/
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

/-- The denominator in the rational expression for the `x`-coordinate of twice the point `(x, y)`
vanishes if and only if the point is equal to its negative. -/
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

omit [DecidableEq F] in
/-- If `(x, y)` is a nonsingular point on `W` in affine coordinates, then the `x`-coordinate
of its double is well-defined as a point on the projective line: in the corresponding rational
expression, at least one of the numerator and denominator does not vanish. -/
lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose! h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose! H
    rw [b₂, b₄, b₆] at H
    grobner

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h



namespace Point
/-
Copyright (c) 2025 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean
/-- We give an explicit expression for `xRep` of `P + P` when `2*P ≠ 0`. -/
lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

/-- We give an explicit expression for `xRep` of `P + P` when `P ≠ 0` and `2*P = 0`. -/
lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

/-- We give an explicit expression for `xRep` of `P + Q` when `P ≠ ±Q`. -/
lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

/-- We give an explicit expression for `xRep` of `P - Q` when `P ≠ ±Q`. -/
lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end Point
end
namespace Point
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Adapted for Mathlib 4.33.1 from https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean
lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

/- The explicit evaluation of `addSubMap` on `sym2x` of two nonzero points. -/
lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

/- The explicit evaluation of `addSubMap` on `sym2x` of two equal nonzero points.
The result involves the numerator and denominator of the duplication map on `x`-coordinates. -/
lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

/- This lemma can be deduced easily from the more general result that follows (it is used in its
proof for the special case `P = Q`), so can be private. -/
private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

/-- `sym2x (P + Q) (P - Q)` is equal, up to scaling by a nonzero constant, to `addSubMap W`
applied to `sym2x P Q`. -/
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm,sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm,sym2x_neg_right] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    -- The following relations are needed for the `grobner` calls below.
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end Point
end WeierstrassCurve.Affine

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Degree.lean
noncomputable section
namespace OrderBounds.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k]

theorem degree_add_lt' {a b : k[X]} {d} (ha : a.degree < d) (hb : b.degree < d) : (a + b).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt ha hb)

theorem degree_mul_lt {a b c d : k[X]} (h : a.degree ≤ c.degree) (h' : b.degree < d.degree) (hc : c ≠ 0) :
    (a * b).degree < (c * d).degree := by
  rw [degree_mul, degree_mul]
  exact (add_le_add h le_rfl).trans_lt (WithBot.add_lt_add_left (by simpa) h')

theorem degree_C_mul_le' (c : k) (a : k[X]) : (C c * a).degree ≤ a.degree := by
  rw [C_mul']; exact degree_smul_le _ _

theorem exists_factor {a b c u v : k[X]} (hu : u ≠ 0) (h : IsCoprime u v) (e : a * v ^ 2 - b * u * v + c * u ^ 2 = 0) :
    ∃ r s, a = u * r ∧ b = u * s + v * r ∧ c = v * s := by
  obtain ⟨r, rfl⟩ : u ∣ a := (h.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨b * v - c * u, by linear_combination e⟩
  have e' : (b - v * r) * v = u * c := mul_left_cancel₀ hu (by linear_combination -e)
  obtain ⟨s, hs⟩ := h.dvd_of_dvd_mul_right ⟨c, e'⟩
  exact ⟨r, s, rfl, by linear_combination hs, mul_left_cancel₀ hu (by linear_combination v * hs - e')⟩

variable {W : Affine k}

variable (W) in
theorem exists_point [IsAlgClosed k] [W.IsElliptic] (x : k) : ∃ y, W.Nonsingular x y := by
  have : (X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree = 2 := by
    generalize W.a₁ * x + W.a₃ = a, x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = b
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (this.trans_ne (by decide))
  refine ⟨y, equation_iff_nonsingular.1 ((equation_iff ..).2 ?_)⟩
  simp at hy
  linear_combination hy

variable [DecidableEq k] {φ ψ : Module.End ℤ W.Point} {u v : k[X]} {a b c : ℤ}

structure IsRep (φ : Module.End ℤ W.Point) (u v : k[X]) : Prop where
  lt : v.degree < u.degree
  eval {x y} (h : W.Nonsingular x y) : ∃ t ≠ 0, u.eval x = t * (φ (.some x y h)).xRep 0 ∧ v.eval x = t * (φ (.some x y h)).xRep 1

def HasDeg (φ : Module.End ℤ W.Point) (d : ℤ) : Prop := ∃ u v, IsRep φ u v ∧ u.natDegree = d

theorem IsRep.ne_zero (h : IsRep φ u v) : u ≠ 0 := ne_zero_of_degree_gt h.lt

theorem HasDeg.nonneg (h : HasDeg φ a) : 0 ≤ a := by
  obtain ⟨u, v, -, rfl⟩ := h; positivity

theorem HasDeg.congr (h : HasDeg φ a) (e : φ = ψ) (e' : a = b) : HasDeg ψ b := e ▸ e' ▸ h

theorem hasDeg_zero : HasDeg (0 : Module.End ℤ W.Point) 0 := ⟨1, 0, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem hasDeg_one : HasDeg (1 : Module.End ℤ W.Point) 1 := ⟨X, 1, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem HasDeg.eq_zero (h : HasDeg φ 0) : φ = 0 := by
  obtain ⟨u, v, h, hu⟩ := h
  obtain rfl : v = 0 := by
    by_contra hv
    have := natDegree_lt_natDegree hv h.lt
    omega
  ext (_ | ⟨x, y, hx⟩)
  · exact map_zero φ
  obtain ⟨t, ht, -, e⟩ := h.eval hx
  rcases hP : φ (.some x y hx) with _ | _
  · rfl
  · simp [hP, ht.symm] at e

theorem HasDeg.mul (hφ : HasDeg φ a) (hψ : HasDeg ψ b) : HasDeg (φ * ψ) (a * b) := by
  obtain ⟨u, v, hφ, rfl⟩ := hφ
  obtain ⟨r, s, hψ, rfl⟩ := hψ
  set d := u.natDegree
  have hr := hψ.ne_zero
  have hu : u.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hφ.ne_zero
  have hv : v.coeff d = 0 := coeff_natDegree_eq_zero_of_degree_lt hφ.lt
  let low (w : k[X]) := ∑ i ∈ .range d, C (w.coeff i) * (r ^ i * s ^ (d - i))
  have hlow (w) : (low w).degree < (r ^ d).degree := by
    refine Finset.sum_induction _ (degree · < _) (fun _ _ => degree_add_lt') (degree_zero.trans_lt
      (Ne.bot_lt (degree_ne_bot.2 (pow_ne_zero _ hr)))) fun i hi => (degree_C_mul_le' _ _).trans_lt ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show d - i = j + 1 by omega, hj, pow_succ, pow_succ, ← mul_assoc]
    refine degree_mul_lt ?_ hψ.lt (pow_ne_zero _ hr)
    simp only [pow_add, degree_mul, degree_pow]
    exact add_le_add le_rfl (nsmul_le_nsmul_right hψ.lt.le _)
  let H (w : k[X]) := low w + C (w.coeff d) * r ^ d
  have hH : (H u).degree = (r ^ d).degree := by
    rw [degree_add_eq_right_of_degree_lt] <;> rw [degree_C_mul hu]
    exact hlow u
  refine ⟨H u, H v, ⟨?_, fun {x y} h => ?_⟩, by simp [natDegree_eq_of_degree_eq hH]⟩
  · rw [hH]; simpa only [H, hv, C_0, zero_mul, add_zero] using hlow v
  obtain ⟨t, ht, e₁, e₂⟩ := hψ.eval h
  rw [show (φ * ψ) (.some x y h) = φ (ψ (.some x y h)) from rfl]
  generalize ψ (.some x y h) = Q at e₁ e₂
  rcases Q with _ | ⟨x', y', h'⟩ <;> simp [← Point.zero_def] at e₁ e₂
  · have (w : k[X]) : (low w).eval x = 0 := by
      rw [eval_finsetSum]
      exact Finset.sum_eq_zero fun i hi => by simp [e₂, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]
    exact ⟨u.coeff d * t ^ d, by simp [H, this, hu, hv, ht, e₁, ← Point.zero_def]⟩
  have (w : k[X]) (hw : w.natDegree ≤ d) : (H w).eval x = t ^ d * w.eval x' := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.sum_range_succ, mul_add, Finset.mul_sum, eval_add, eval_finsetSum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp [e₁]; ring)
    rw [← pow_mul_pow_sub t (Finset.mem_range.1 hi).le]
    simp [e₁, e₂]; ring
  obtain ⟨t', ht', f₁, f₂⟩ := hφ.eval h'
  exact ⟨t ^ d * t', by simp [ht, ht'], by rw [this u le_rfl, f₁, mul_assoc],
    by rw [this v (natDegree_le_natDegree hφ.lt.le), f₂, mul_assoc]⟩

theorem sum_and_difference (P Q : W.Point) {t t' s m w : k} (ht : t ≠ 0) (ht' : t' ≠ 0) (hs : s = t * P.xRep 0 * (t' * Q.xRep 0))
    (hm : m = t * P.xRep 0 * (t' * Q.xRep 1) + t' * Q.xRep 0 * (t * P.xRep 1)) (hw : w = t * P.xRep 1 * (t' * Q.xRep 1)) :
    ∃ c ≠ 0, s * s - (W.b₄ * (s * w) + W.b₆ * (m * w) + W.b₈ * (w * w)) = c * ((P + Q).xRep 0 * (P - Q).xRep 0) ∧
      2 * (s * m) + W.b₂ * (s * w) + W.b₄ * (m * w) + W.b₆ * (w * w) =
        c * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) ∧
      m * m - 4 * (s * w) = c * ((P + Q).xRep 1 * (P - Q).xRep 1) := by
  obtain ⟨c, hc, e⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  have e₂ := congrFun e 2
  simp [addSubMap, Point.sym2x_eq] at e₀ e₁ e₂
  subst hs hm hw
  exact ⟨(t * t') ^ 2 * c, by simp [ht, ht', hc], by linear_combination -(t * t') ^ 2 * e₀,
    by linear_combination -(t * t') ^ 2 * e₁, by linear_combination -(t * t') ^ 2 * e₂⟩

omit [DecidableEq k] in
theorem xRep_ne (P : W.Point) : P.xRep 0 ≠ 0 ∨ P.xRep 1 ≠ 0 := by cases P <;> simp [← Point.zero_def]

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.eval_ne (h : IsRep φ u v) (x : k) : u.eval x ≠ 0 ∨ v.eval x ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_point W x
  obtain ⟨t, ht, e₁, e₂⟩ := h.eval hy
  simpa [e₁, e₂, ht] using xRep_ne _

theorem IsRep.isCoprime (h : IsRep φ u v) : IsCoprime u v :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k u v).2 h.eval_ne

theorem HasDeg.add (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ - ψ) c) : HasDeg (φ + ψ) (2 * a + 2 * b - c) := by
  obtain ⟨u₁, v₁, h₁, rfl⟩ := hφ
  obtain ⟨u₂, v₂, h₂, rfl⟩ := hψ
  obtain ⟨u, v, h, rfl⟩ := h
  let s := u₁ * u₂
  let m := u₁ * v₂ + u₂ * v₁
  let w := v₁ * v₂
  let A := s * s - (C W.b₄ * (s * w) + C W.b₆ * (m * w) + C W.b₈ * (w * w))
  let B := C 2 * (s * m) + C W.b₂ * (s * w) + C W.b₄ * (m * w) + C W.b₆ * (w * w)
  let D := m * m - C 4 * (s * w)
  have key {x y} (hx : W.Nonsingular x y) : let R := ((φ + ψ) (.some x y hx)).xRep
      ∃ c ≠ 0, A.eval x = c * (R 0 * u.eval x) ∧ B.eval x = c * (R 0 * v.eval x + R 1 * u.eval x) ∧ D.eval x = c * (R 1 * v.eval x) := by
    obtain ⟨t₁, ht₁, e₁, f₁⟩ := h₁.eval hx
    obtain ⟨t₂, ht₂, e₂, f₂⟩ := h₂.eval hx
    obtain ⟨t, ht, e, f⟩ := h.eval hx
    obtain ⟨c, hc, hA, hB, hD⟩ := sum_and_difference (φ (.some x y hx)) (ψ (.some x y hx)) (s := s.eval x) (m := m.eval x)
      (w := w.eval x) ht₁ ht₂ (by simp [s, e₁, e₂]) (by simp [m, e₁, e₂, f₁, f₂]) (by simp [w, f₁, f₂])
    refine ⟨c / t, div_ne_zero hc ht, ?_⟩
    simp only [A, B, D, eval_add, eval_sub, eval_mul, eval_C, hA, hB, hD, e, f,
      show ∀ P, (φ - ψ) P = φ P - ψ P from fun _ => rfl, show ∀ P, (φ + ψ) P = φ P + ψ P from fun _ => rfl]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨u', v', hA, hB, hD⟩ := exists_factor (a := A) (b := B) (c := D) h.ne_zero h.isCoprime <| Polynomial.funext fun x => by
    obtain ⟨y, hx⟩ := exists_point W x
    obtain ⟨c, -, hA, hB, hD⟩ := key hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_zero, hA, hB, hD]
    ring
  have hs : s ≠ 0 := mul_ne_zero h₁.ne_zero h₂.ne_zero
  have hm : m.degree < s.degree := degree_add_lt' (degree_mul_lt le_rfl h₂.lt h₁.ne_zero)
    (by simpa only [mul_comm u₂ u₁] using degree_mul_lt le_rfl h₁.lt h₂.ne_zero)
  have hw : w.degree < s.degree := degree_mul_lt h₁.lt.le h₂.lt h₁.ne_zero
  have l {c} {a b : k[X]} (ha : a.degree ≤ s.degree) (hb : b.degree < s.degree) : (C c * (a * b)).degree < (s * s).degree :=
    (degree_C_mul_le' _ _).trans_lt (degree_mul_lt ha hb hs)
  have dA : (u * u').degree = (s * s).degree :=
    hA ▸ degree_sub_eq_left_of_degree_lt (degree_add_lt' (degree_add_lt' (l le_rfl hw) (l hm.le hw)) (l hw.le hw))
  have dB : B.degree < (s * s).degree :=
    degree_add_lt' (degree_add_lt' (degree_add_lt' (l le_rfl hm) (l le_rfl hw)) (l hm.le hw)) (l hw.le hw)
  have hu' : u' ≠ 0 := fun e => mul_ne_zero hs hs (degree_eq_bot.1 (by rw [← dA, e, mul_zero, degree_zero]))
  refine ⟨u', v', ⟨?_, fun {x y} hx => ?_⟩, ?_⟩
  · have : (u * v').degree < (u * u').degree := by
      rw [show u * v' = B + u' * -v by linear_combination -hB]
      exact degree_add_lt' (dA ▸ dB) (mul_comm u' u ▸ degree_mul_lt le_rfl (by simpa using h.lt) hu')
    rw [degree_mul, degree_mul] at this
    exact lt_of_add_lt_add_left this
  · obtain ⟨c, hc, eA, eB, eD⟩ := key hx
    rw [hA] at eA
    rw [hB] at eB
    rw [hD] at eD
    simp only [eval_add, eval_mul] at eA eB eD
    have := h.eval_ne x
    clear * - hc eA eB eD this
    exact ⟨c, hc, by grind, by grind⟩
  · have := natDegree_eq_of_degree_eq dA
    rw [natDegree_mul h.ne_zero hu', natDegree_mul hs hs, natDegree_mul h₁.ne_zero h₂.ne_zero] at this
    omega

theorem HasDeg.line (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (n : ℤ) :
    HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) := by
  suffices HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) ∧ HasDeg (φ + (n + 1) • ψ) (a + (n + 1) * c + (n + 1) ^ 2 * b) from this.1
  induction n with
  | zero => simpa using ⟨hφ, h⟩
  | succ n ih => exact ⟨ih.2, (ih.2.add hψ (ih.1.congr (by module) rfl)).congr (by module) (by ring)⟩
  | pred n ih =>
    have : HasDeg (-ψ) b := by
      obtain ⟨u, v, h, e⟩ := hψ
      exact ⟨u, v, ⟨h.lt, fun hx => by simpa only [show ∀ P, (-ψ) P = -ψ P from fun _ => rfl, Point.xRep_neg] using h.eval hx⟩, e⟩
    exact ⟨(ih.1.add this (ih.2.congr (by module) rfl)).congr (by module) (by ring), ih.1.congr (by module) (by ring)⟩

theorem HasDeg.plane (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (m n : ℤ) :
    HasDeg (m • φ + n • ψ) (m ^ 2 * a + m * n * c + n ^ 2 * b) := by
  have h₁ : HasDeg (m • φ) (m ^ 2 * a) := (hasDeg_zero.line (c := 0) hφ (by simpa) m).congr (zero_add _) (by ring)
  have h₂ := hψ.line (c := c) hφ (h.congr (add_comm _ _) (by ring)) m
  exact (h₁.line (c := m * c) hψ (h₂.congr (add_comm _ _) (by ring)) n).congr rfl (by ring)

theorem hasDeg_int (n : ℤ) : HasDeg (n : Module.End ℤ W.Point) (n ^ 2) := by
  simpa using hasDeg_zero.line (c := 0) (hasDeg_one (W := W)) (by simpa using hasDeg_one) n

theorem HasDeg.affine (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (m n : ℤ) :
    HasDeg (m • φ - n • 1) (m ^ 2 * b - m * n * a + n ^ 2) :=
  (hφ.plane (c := -a) (hasDeg_int (-1)) (h.congr (by simp [sub_eq_add_neg]) (by ring)) m n).congr (by simp [sub_eq_add_neg]) (by ring)

theorem HasDeg.sq_le (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : a ^ 2 ≤ 4 * b := by
  linarith [(hφ.affine h 2 a).nonneg]

theorem HasDeg.quadratic (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : ∃ j ≠ (0 : ℤ), j • (φ * φ - a • φ + b • 1) = 0 := by
  have H (m : ℤ) : HasDeg (φ * φ - a • φ + (m * (a - m)) • 1) ((b - m * (a - m)) ^ 2) := by
    refine ((hφ.affine h 1 m).mul (hφ.affine h 1 (a - m))).congr ?_ (by ring)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  obtain ⟨m, hm⟩ : ∃ m, m * (a - m) ≠ 0 := ⟨|a| + 1, mul_ne_zero (by positivity) (by grind)⟩
  have h₀ := H 0
  have h₁ := H m
  generalize m * (a - m) = j at hm h₁
  rw [zero_mul, zero_smul, add_zero] at h₀
  exact ⟨j, hm, ((h₀.plane (c := -2 * b * j) ((hasDeg_int j).congr (zsmul_one j).symm rfl) (h₁.congr rfl (by ring)) j b).congr
    (by module) (by ring)).eq_zero⟩

end OrderBounds.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/KernelSize.lean
noncomputable section
namespace OrderBounds.Motives.Example
open Polynomial WeierstrassCurve Affine Filter

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k} {φ : Module.End ℤ W.Point} {u v : k[X]} {x y c z : k}

theorem IsRep.root_iff (h : IsRep φ u v) (hx : W.Nonsingular x y) (hc : W.Nonsingular c z) :
    (u - C c * v).IsRoot x ↔ φ (.some x y hx) = .some c z hc ∨ φ (.some x y hx) = -.some c z hc := by
  obtain ⟨t, ht, e, f⟩ := h.eval hx
  rw [← Point.xRep_eq_xRep_iff, IsRoot, eval_sub, eval_C_mul, e, f]
  cases φ (.some x y hx) <;> simp [← Point.zero_def, ht, sub_eq_zero, mul_comm c]

theorem IsRep.degree_sub (h : IsRep φ u v) (c : k) : (u - C c * v).degree = u.degree :=
  degree_sub_eq_left_of_degree_lt ((degree_C_mul_le' _ _).trans_lt h.lt)

theorem IsRep.sub_ne_zero (h : IsRep φ u v) (c : k) : u - C c * v ≠ 0 := ne_zero_of_degree_gt (h.degree_sub c ▸ h.lt)

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.exists_preimage (h : IsRep φ u v) (hc : W.Nonsingular c z) (hx : (u - C c * v).IsRoot x) :
    ∃ P, φ P = .some c z hc ∧ P.xRep 0 = x := by
  obtain ⟨y, hy⟩ := exists_point W x
  rcases (h.root_iff hy hc).1 hx with e | e
  · exact ⟨_, e, by simp⟩
  · exact ⟨-.some x y hy, by rw [map_neg, e, neg_neg], by simp⟩

theorem IsRep.surjective (h : IsRep φ u v) (hu : 0 < u.natDegree) : Function.Surjective φ := by
  rintro (_ | ⟨c, z, hc⟩)
  · exact ⟨0, map_zero φ⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ ((h.degree_sub c).trans_ne (natDegree_pos_iff_degree_pos.1 hu).ne')
  exact (h.exists_preimage hc hx).imp fun _ => And.left

theorem IsRep.encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := W.Ψ₂Sq_ne_zero fun e => mul_ne_zero h2 h2 (by linear_combination e)
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])

theorem HasDeg.encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) (h2 : (2 : k) ≠ 0) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (h.encard_ker hd h2).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem IsRep.card_ker (h : IsRep φ u v) (h2 : (2 : k) ≠ 0) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((h.encard_ker hu h2).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable (W) in
theorem torsion [CharZero k] {n : ℕ} (hn : 0 < n) :
    (∀ P : W.Point, ∃ Q, n • Q = P) ∧ Nat.card {P : W.Point | n • P = 0} = n ^ 2 := by
  obtain ⟨u, v, h, e⟩ := hasDeg_int (W := W) n
  rw [Int.cast_natCast] at h
  have e : u.natDegree = n ^ 2 := mod_cast e
  have hu : 0 < u.natDegree := by rw [e]; positivity
  refine ⟨h.surjective hu, (h.card_ker two_ne_zero (Nat.cast_injective.ne (ne_of_gt ?_))).trans e⟩
  obtain rfl | hv := eq_or_ne v 0
  exacts [hu, natDegree_lt_natDegree hv h.lt]

end OrderBounds.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/Hasse.lean
noncomputable section
namespace OrderBounds.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k] [DecidableEq k]

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B e u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (he : e = (2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃))
include h₁ h₂ hA hB he

omit [DecidableEq k] in
theorem difference_det : (B + e) * (B - e) = 2 * A * (2 * (x₁ - x₂) ^ 2) := by
  rw [← sq_sub_sq, he, mul_pow, ← den_duplication_eq h₁.1, ← den_duplication_eq h₂.1, hA, hB]
  linear_combination (x₁ - x₂) ^ 2 * W.b_relation

theorem difference_law (h2 : (2 : k) ≠ 0) (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (2 * (x₁ - x₂) ^ 2) = v * (B + e)) (e₂ : u * (B - e) = v * (2 * A)) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := den_duplication_eq h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      subst hA hB he
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ (mul_ne_zero h2 g)
      · linear_combination v * g₁ - e₁
      · linear_combination u * g₁ - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    rw [hA, hB, he, negY] at e₂
    exact mul_left_cancel₀ h2 (by linear_combination e₂ + u * g₁)
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  rw [hB, he, b₂, b₄, b₆] at e₁
  exact mul_left_cancel₀ h2 (by linear_combination e₁ - 2 * v * (equation_iff ..).1 h₁.1 - 2 * v * (equation_iff ..).1 h₂.1)

end Law

variable {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F] [Algebra R k] [Algebra F k]
  [IsScalarTower R F k]

variable (k) in
def frob : Module.End ℤ (W⁄k).Point := (Point.map (W' := W) (FiniteField.frobeniusAlgHom F k)).toIntLinearMap

theorem frob_some {x y : k} (h) : ∃ h', frob k W F (.some x y h) = .some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := ⟨_, rfl⟩

theorem hasDeg_frob : HasDeg (frob k W F) (Fintype.card F) := by
  refine ⟨X ^ Fintype.card F, 1, ⟨by simp [Fintype.card_pos], fun h => ⟨1, ?_⟩⟩, by simp⟩
  obtain ⟨h', e⟩ := frob_some W F h
  simp [e]

omit [DecidableEq k] in
theorem mem_range_of_pow_card {x : k} (h : x ^ Fintype.card F = x) : x ∈ Set.range (algebraMap F k) := by
  have : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
    rfl
  exact this.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card) (by simp [h])

theorem card_fixed : Nat.card {P | (frob k W F - 1) P = 0} = Nat.card (W⁄F).Point := by
  classical
  rw [← Nat.card_range_of_injective (Point.map_injective (W' := W) (Algebra.ofId F k))]
  congr 2
  ext P
  refine sub_eq_zero.trans ⟨fun e => ?_, fun ⟨Q, e⟩ => e ▸ Point.map_baseChange _ Q⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  obtain ⟨x, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).1
  obtain ⟨y, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).2
  exact ⟨.some x y ((W.baseChange_nonsingular (Algebra.ofId F k).injective x y).1 h), rfl⟩

theorem hasDeg_frob_sub [IsAlgClosed k] [(W⁄k).IsElliptic] (hq : Odd (Fintype.card F)) :
    HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  obtain ⟨m, hm⟩ := hq
  have hm0 : 0 < m := by have := Fintype.one_lt_card (α := F); omega
  have h2 : (2 : k) ≠ 0 := fun e => by
    have := congrArg (algebraMap F k) (FiniteField.cast_card_eq_zero F)
    rw [map_natCast, hm] at this
    simp [e] at this
  let E := W⁄k
  let Q : k[X] := X ^ (2 * m + 1)
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let e := E.Ψ₂Sq ^ (m + 1)
  have he {x y} (h : E.Nonsingular x y) :
      e.eval x = (2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃) * (2 * y + E.a₁ * x + E.a₃) := by
    have h₁ : E.Ψ₂Sq.eval x = (2 * y + E.a₁ * x + E.a₃) ^ 2 := by simpa [Ψ₂Sq] using den_duplication_eq h.1
    let f := (FiniteField.frobeniusAlgHom F k).restrictScalars R
    have h₂ : f (2 * y + algebraMap R k W.a₁ * x + algebraMap R k W.a₃) = 2 * f y + algebraMap R k W.a₁ * f x + algebraMap R k W.a₃ := by
      simp only [map_add, map_mul, map_ofNat, f.commutes]
    change (2 * y + E.a₁ * x + E.a₃) ^ Fintype.card F = 2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃ at h₂
    rw [← h₂, eval_pow, h₁, hm, ← pow_mul, ← pow_succ]
    rfl
  have dN : (B + e).natDegree = 4 * m + 3 := by
    have de : e.natDegree ≤ (m + 1) * 3 := natDegree_pow_le_of_le _ E.natDegree_Ψ₂Sq_le
    have dB : (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆).natDegree ≤ 4 * m + 2 := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_C_mul_X_pow (4 * m + 3) _ h2
    rw [show B + e = C 2 * X ^ (4 * m + 3) + (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆ + e) by
      unfold B Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : (C 2 * (Q - X) ^ 2).natDegree = 4 * m + 2 := by
    rw [natDegree_C_mul h2, natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)]; ring
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd (B + e) (C 2 * (Q - X) ^ 2)
  generalize gcd (B + e) (C 2 * (Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - e) = v * (2 * A) := by
    suffices (B + e) * (B - e) = 2 * A * (C 2 * (Q - X) ^ 2) from mul_left_cancel₀ w0 (by rw [hu, hv] at this; linear_combination this)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q, hm] using difference_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (C 2 * (Q - X) ^ 2) = v * (B + e) := by rw [hu, hv]; ring
    exact difference_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h) h2
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q, hm] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← H.card_ker h2 (by simp [hd]), card_fixed]⟩

end OrderBounds.Motives.Example
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/Kernel.lean
noncomputable section
namespace OrderBounds.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Filter Matrix PadicInt Motives.Example

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {u v : k[X]}

theorem encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := fun e => W.isUnit_Δ.ne_zero <| by
    have h₀ : W.b₆ = 0 := by simpa [Ψ₂Sq] using congrArg (coeff · 0) e
    have h₂ : W.b₂ = 0 := by simpa [Ψ₂Sq, -map_mul] using congrArg (coeff · 2) e
    have h₃ : (4 : k) = 0 := by simpa using congrArg (coeff · 3) e
    rw [Δ, h₀, h₂]
    linear_combination -2 * W.b₄ ^ 3 * h₃
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])

theorem encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (encard_ker h hd).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem card_ker (h : IsRep φ u v) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((encard_ker h hu).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

end OrderBounds.SlidingFunctions.Elliptic
end

-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/Hasse.lean
noncomputable section
namespace OrderBounds.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Motives.Example

variable {k : Type*} [Field k]

theorem exists_powerSum (W : Affine k) (n : ℕ) :
    ∃ s : k[X], 2 * s.natDegree ≤ 3 * n ∧ ∀ {x y}, W.Equation x y → s.eval x = y ^ n + W.negY x y ^ n := by
  obtain ⟨h, dh, eh⟩ : ∃ h : k[X], h.natDegree ≤ 1 ∧ ∀ x, h.eval x = -W.a₁ * x - W.a₃ := ⟨C (-W.a₁) * X - C W.a₃, by compute_degree, by simp⟩
  obtain ⟨g, dg, eg⟩ : ∃ g : k[X], g.natDegree ≤ 3 ∧ ∀ x, g.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    ⟨X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆, by compute_degree, by simp⟩
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, fun _ => by norm_num⟩
  | one => exact ⟨h, by omega, fun _ => by rw [eh, negY]; ring⟩
  | more n hs ht =>
    obtain ⟨s, ds, es⟩ := hs
    obtain ⟨t, dt, et⟩ := ht
    refine ⟨h * t + g * s, ?_, fun {x y} e => ?_⟩
    · have := natDegree_add_le_of_le (natDegree_mul_le (p := h) (q := t)) (natDegree_mul_le (p := g) (q := s))
      omega
    have : -W.a₁ * x - W.a₃ = y + W.negY x y := by rw [negY]; ring
    rw [eval_add, eval_mul, eval_mul, es e, et e, eh, eg, this, ← (equation_iff ..).1 e,
      show y ^ 2 + W.a₁ * x * y + W.a₃ * y = -(y * W.negY x y) by rw [negY]; ring]
    ring

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B G u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (hG : G = (x₁ + x₂ + 2 * W.a₂) * (x₁ * x₂) + W.a₄ * (x₁ + x₂) + 2 * W.a₆ + (y₁ * y₂ + W.negY x₁ y₁ * W.negY x₂ y₂))
include h₁ h₂ hA hB hG

theorem sub_det : G * (B - G) = A * (x₁ - x₂) ^ 2 := by
  have e₁ := (equation_iff ..).1 h₁.1
  have e₂ := (equation_iff ..).1 h₂.1
  subst hA hB hG
  simp only [negY, b₂, b₄, b₆, b₈]
  linear_combination -(2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 * e₁ -
    ((W.a₁ * x₁ + W.a₃) ^ 2 + 4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) * e₂

theorem sub_law [DecidableEq k] (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (x₁ - x₂) ^ 2 = v * G) (e₂ : u * (B - G) = v * A) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := (equation_iff ..).1 h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      obtain rfl : G = B := by rw [hG, hB, negY, b₂, b₄, b₆]; linear_combination 2 * g₁
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ g
      · linear_combination -v * hB - e₁
      · linear_combination -v * hA - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    obtain rfl : G = 0 := by simp only [hG, negY]; linear_combination -2 * g₁
    linear_combination e₂ - u * hB + v * hA
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  simp only [hG, negY] at e₁
  linear_combination e₁ - v * g₁ - v * (equation_iff ..).1 h₂.1

end Law

theorem degree_frob_sub [DecidableEq k] [IsAlgClosed k] {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F]
    [Algebra R k] [Algebra F k] [IsScalarTower R F k] [(W⁄k).IsElliptic] : HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let E := W⁄k
  obtain ⟨s, ds, es⟩ := exists_powerSum E (q + 1)
  let Q : k[X] := X ^ q
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let G := (Q + X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s
  have hG {x y} (h : E.Nonsingular x y) : G.eval x =
      (x ^ q + x + 2 * E.a₂) * (x ^ q * x) + E.a₄ * (x ^ q + x) + 2 * E.a₆ + (y ^ q * y + E.negY (x ^ q) (y ^ q) * E.negY x y) := by
    have : E.negY (x ^ q) (y ^ q) = E.negY x y ^ q := W.baseChange_negY (FiniteField.frobeniusAlgHom F k) x y
    simp only [G, Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, es h.1, this, pow_succ]
  have dN : G.natDegree = 2 * q + 1 := by
    have dB : ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆)).natDegree ≤ 2 * q := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_X_pow (R := k) (2 * q + 1)
    rw [show G = X ^ (2 * q + 1) + ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s) by
      unfold G Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : ((Q - X) ^ 2).natDegree = 2 * q := by rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq]
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd G ((Q - X) ^ 2)
  generalize gcd G ((Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - G) = v * A := by
    suffices G * (B - G) = A * (Q - X) ^ 2 from mul_left_cancel₀ w0 (by linear_combination this + A * hv - (B - G) * hu)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q] using sub_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (Q - X) ^ 2 = v * G := by rw [hu, hv]; ring
    exact sub_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← card_ker H (by simp [hd]), card_fixed]⟩

theorem hasse {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  let k := AlgebraicClosure F
  have : (W.toAffine⁄k).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  refine ((hasDeg_frob (k := k) W.toAffine F).congr rfl (by simp)).sq_le ((degree_frob_sub W.toAffine F).congr rfl ?_)
  change (Nat.card W.toAffine.Point : ℤ) = _
  ring

end OrderBounds.SlidingFunctions.Elliptic
end

open WeierstrassCurve IsLocalRing OMA.S_arxiv_2603_24915
open OrderBounds.SlidingFunctions.Elliptic

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H4_R1.H2 := by
  intro E iE p hp
  let : Fact p.Prime := ⟨hp⟩
  intro good
  let k := ResidueField ℤ_[p]
  let W := (localModel E p).reduction ℤ_[p]
  have : W.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction _).mp good
  let f := PadicInt.residueField (p := p)
  have : Finite k := Finite.of_equiv (ZMod p) f.symm.toEquiv
  have size : Nat.card k = p := by
    rw [Nat.card_congr f.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
  have ha := hasse W
  change ((Nat.card k : ℤ) + 1 - (reductionCard E p : ℤ))^2 ≤ 4 * Nat.card k at ha
  rw [size] at ha
  have h : ((p : ℝ) + 1 - (reductionCard E p : ℝ))^2 ≤ 4 * p := by exact_mod_cast ha
  rw [abs_sub_comm]
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact h
