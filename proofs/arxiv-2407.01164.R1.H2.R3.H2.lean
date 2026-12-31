import OMAReductions.R_arxiv_2407_01164_R1_H2_R3
import Mathlib

-- Step arxiv-2407.01164.R1.H2.R3.H2: hypothesis H2 of reduction arxiv-2407.01164.R1.H2.R3
-- Credit: @OriRune
-- H2 := ∀ (W I : Type) [Group W] [Finite I] (M : CoxeterMatrix I) (cs : CoxeterSystem M W),     ∀ F : Subgroup W, Finite F →       ∃ J : Set I, Finite (Subgroup.closure (cs.simple '' J)) ∧         ∃ s : W, ∀ x ∈ F, s * x * s⁻¹ ∈ Subgroup.closure (cs.simple '' J)

/-!
# Tits' theorem: a finite subgroup of a Coxeter group of finite rank is conjugate into a finite
standard parabolic subgroup

Classical result of J. Tits; see the treatments of the Tits cone in Bourbaki, *Lie Groups and
Lie Algebras*, Ch. V, Humphreys, *Reflection Groups and Coxeter Groups*, Ch. 5, or
Abramenko–Brown, *Buildings*, Ch. 2.

Section `TitsRep` (the Tits geometric representation, the positivity lemma and the root
dichotomy) is an unchanged excerpt (lines 593–1231) of the merged file named on its Source line
below.
The rest (the contragredient action, the wall count, averaging over the finite subgroup and
the stabilizer of a chamber point) follows the classical Tits-cone argument, with the
separating walls counted directly.
-/

namespace TitsFinite

open CoxeterSystem Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0004770bba3f7994efbbe03b68e3328ec8f09a35/reductions/mo-275895.R1.lean (via LTS Wiki)
section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Entry of the Coxeter bilinear form: `1` on diagonal, `-1` for `M i j = 0`,
and `-cos(π / M i j)` for `2 ≤ M i j`. -/
private noncomputable def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

/-- Bilinear pairing `B(e_i, v)`. -/
private noncomputable def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

/-- Simple reflection `σ_i(v) = v - 2 B(e_i, v) e_i` as a linear endomorphism. -/
private noncomputable def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Chebyshev U-sequence `sin(r * θ) / sin θ` for integer `r`. -/
private noncomputable def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  -- Track difference w_k - v as sum of steps
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  -- Telescoping trigonometric sums over k = 0 .. m - 1
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

/-- The Tits geometric representation `W →* Module.End ℝ (B → ℝ)`. -/
private noncomputable def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

/-- Positive vector predicate: all coordinates `≥ 0` and not identically zero. -/
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

/-- Explicit formula for applying an alternating word of length `k` ending in `j`
(or empty) to `e_i`: produces a nonnegative combination of `e_i` and `e_j`. -/
lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  -- Use explicit recurrence for alternatingWord i j k (which ends in j for k >= 1!)
  by_cases hm : M i j = 0
  · -- Infinite bond: cEntry M i j = -1, coeffs are natural numbers!
    have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · -- Finite bond 2 ≤ m = M i j
    have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
/-- Helper: peeling right descents in `{i, j}` from `w` with `¬ IsRightDescent w i` yields `u`
with no right descents in `{i, j}`, `w = u * wordProd (alternatingWord i j k)`, and
`ℓ w = ℓ u + k` with `M i j = 0 ∨ k < M i j`. -/
lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

/-- **Tits Positivity Lemma**: if `¬ cs.IsRightDescent w i` then `ρ(w)(e_i)` is a positive vector. -/
theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

/-- **Faithfulness of the Tits representation**. -/
theorem titsRep_injective {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Function.Injective (titsRep cs) := by
  -- Use `MonoidHom.ker` characterization: enough to show `titsRep cs w = 1 → w = 1`
  intro w₁ w₂ h
  suffices hker : ∀ w : W, titsRep cs w = 1 → w = 1 by
    have h1 : titsRep cs (w₁ * w₂⁻¹) = 1 := by
      rw [map_mul, h]
      have : titsRep cs w₂ * titsRep cs w₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact this
    exact eq_of_mul_inv_eq_one (hker _ h1)
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  set w' := w * cs.simple i
  have hni' : ¬ cs.IsRightDescent w' i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := titsRep_pos_of_not_isRightDescent cs w' i hni'
  have hneg : titsRep cs w' (Pi.single i 1) = -(Pi.single i (1 : ℝ)) := by
    have h1 : titsRep cs w' = titsRep cs w * sRefl M i := by
      rw [show w' = w * cs.simple i from rfl, map_mul, titsRep_simple]
    rw [h1, hw, one_mul, sRefl_apply, bilin_single, cEntry_self]
    ext k; simp [Pi.single_apply]; split_ifs <;> ring
  rw [hneg] at hpos
  have hi_nonneg := hpos.1 i
  simp at hi_nonneg
  linarith

/-- Negative vector predicate. -/
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

/-- If `v` is positive and `sRefl M a v` is negative, then `v` is a positive scalar multiple of `e_a`. -/
lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

/-- Every simple reflection `s_a` maps every root `ρ(u)(e_b)` to either a positive or negative vector! -/
lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

end TitsRep

/-! ## The contragredient action, walls and the wall count -/

section Walls

variable {B : Type*} [Fintype B] [DecidableEq B]
variable {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The contragredient action on linear functionals: `dact w φ = φ ∘ ρ(w⁻¹)`. -/
private noncomputable def dact (w : W) (φ : (B → ℝ) →ₗ[ℝ] ℝ) : (B → ℝ) →ₗ[ℝ] ℝ :=
  φ.comp (titsRep cs w⁻¹)

lemma dact_apply (w : W) (φ : (B → ℝ) →ₗ[ℝ] ℝ) (x : B → ℝ) :
    dact cs w φ x = φ (titsRep cs w⁻¹ x) := rfl

lemma dact_one (φ : (B → ℝ) →ₗ[ℝ] ℝ) : dact cs 1 φ = φ :=
  LinearMap.ext fun x => by simp [dact_apply]

lemma dact_mul (v w : W) (φ : (B → ℝ) →ₗ[ℝ] ℝ) : dact cs (v * w) φ = dact cs v (dact cs w φ) :=
  LinearMap.ext fun x => by simp [dact_apply, mul_inv_rev, map_mul, Module.End.mul_apply]

lemma dact_simple_apply (j : B) (φ : (B → ℝ) →ₗ[ℝ] ℝ) (x : B → ℝ) :
    dact cs (cs.simple j) φ x = φ (sRefl M j x) := by
  rw [dact_apply, cs.inv_simple, titsRep_simple]

lemma dact_simple_simple (j : B) (φ : (B → ℝ) →ₗ[ℝ] ℝ) :
    dact cs (cs.simple j) (dact cs (cs.simple j) φ) = φ := by
  rw [← dact_mul, cs.simple_mul_simple_self, dact_one]

lemma dact_sum {ι : Type*} (s : Finset ι) (w : W) (φ : ι → ((B → ℝ) →ₗ[ℝ] ℝ)) :
    dact cs w (∑ i ∈ s, φ i) = ∑ i ∈ s, dact cs w (φ i) :=
  LinearMap.ext fun x => by simp [dact_apply, LinearMap.sum_apply]

omit [DecidableEq B] in
/-- The all-ones functional `x ↦ ∑ k, x k`. -/
private noncomputable def esumF : (B → ℝ) →ₗ[ℝ] ℝ := ∑ k : B, LinearMap.proj k

omit [DecidableEq B] in
lemma esumF_apply (x : B → ℝ) : esumF x = ∑ k, x k := by
  simp [esumF, LinearMap.sum_apply]

omit [DecidableEq B] in
lemma esumF_pos {x : B → ℝ} (hx : IsPosVec x) : 0 < esumF x := by
  rw [esumF_apply]
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx.2 (funext h)
  exact Finset.sum_pos' (fun k _ => hx.1 k)
    ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hx.1 k) (Ne.symm hk)⟩

omit [DecidableEq B] in
lemma esumF_neg {x : B → ℝ} (hx : IsNegVec x) : esumF x < 0 := by
  have h := esumF_pos (x := -x) hx
  rw [map_neg] at h
  linarith

/-- A functional in the closed fundamental chamber. -/
private def InCh (φ : (B → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ i : B, 0 ≤ φ (Pi.single i 1)

lemma apply_eq_sum_single (φ : (B → ℝ) →ₗ[ℝ] ℝ) (x : B → ℝ) :
    φ x = ∑ k, x k * φ (Pi.single k 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (fun j => if k = j then (1 : ℝ) else 0) = Pi.single k 1 := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h, smul_eq_mul]

lemma InCh.nonneg {φ : (B → ℝ) →ₗ[ℝ] ℝ} (hφ : InCh φ) {x : B → ℝ} (hx : ∀ k, 0 ≤ x k) :
    0 ≤ φ x := by
  rw [apply_eq_sum_single]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (hφ k)

lemma InCh.nonpos_of_neg {φ : (B → ℝ) →ₗ[ℝ] ℝ} (hφ : InCh φ) {x : B → ℝ} (hx : IsNegVec x) :
    φ x ≤ 0 := by
  have h := hφ.nonneg (x := -x) (fun k => hx.1 k)
  rw [map_neg] at h
  linarith

lemma isNegVec_of_isRightDescent {u : W} {i : B} (h : cs.IsRightDescent u i) :
    IsNegVec (titsRep cs u (Pi.single i 1)) := by
  have hni : ¬ cs.IsRightDescent (u * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
  have hpos := titsRep_pos_of_not_isRightDescent cs _ i hni
  rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg] at hpos
  exact hpos

/-- Positive roots. -/
private def posRts : Set (B → ℝ) :=
  {β | (∃ (u : W) (b : B), β = titsRep cs u (Pi.single b 1)) ∧ IsPosVec β}

omit [Fintype B] [DecidableEq B] in
/-- The open half-space of functionals positive on `β`. -/
private def halfSp (β : B → ℝ) : Set ((B → ℝ) →ₗ[ℝ] ℝ) := {φ | 0 < φ β}

/-- Walls, recorded as the positive open half-spaces of positive roots (so that positive
multiples of a root give the same wall). -/
private def wallSet : Set (Set ((B → ℝ) →ₗ[ℝ] ℝ)) := halfSp '' posRts cs

/-- The walls separating `φ` from the fundamental chamber (including walls containing `φ`). -/
private def sepW (φ : (B → ℝ) →ₗ[ℝ] ℝ) : Set (Set ((B → ℝ) →ₗ[ℝ] ℝ)) :=
  {H | H ∈ wallSet cs ∧ φ ∉ H}

lemma esumF_mem_wall {H : Set ((B → ℝ) →ₗ[ℝ] ℝ)} (hH : H ∈ wallSet cs) : esumF ∈ H := by
  obtain ⟨β, hβ, rfl⟩ := hH
  exact esumF_pos hβ.2

lemma sepW_esumF : sepW cs (esumF (B := B)) = ∅ := by
  ext H
  simp only [sepW, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hH => esumF_mem_wall cs hH

omit [Fintype B] in
lemma halfSp_smul_single {c : ℝ} (hc : 0 < c) (j : B) :
    halfSp (c • Pi.single j (1 : ℝ)) = halfSp (Pi.single j 1) := by
  ext φ
  simp only [halfSp, Set.mem_ofPred_eq, map_smul, smul_eq_mul]
  exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩

lemma single_mem_wallSet (j : B) : halfSp (Pi.single j (1 : ℝ)) ∈ wallSet cs :=
  ⟨_, ⟨⟨1, j, by simp⟩, isPosVec_single j⟩, rfl⟩

lemma preimage_halfSp (j : B) (β : B → ℝ) :
    (dact cs (cs.simple j)) ⁻¹' halfSp β = halfSp (sRefl M j β) := by
  ext φ
  simp only [Set.mem_preimage, halfSp, Set.mem_ofPred_eq, dact_simple_apply]

lemma sRefl_root (j : B) (u : W) (b : B) :
    sRefl M j (titsRep cs u (Pi.single b 1)) = titsRep cs (cs.simple j * u) (Pi.single b 1) := by
  rw [map_mul, Module.End.mul_apply, titsRep_simple]

lemma preimage_mem_wallSet {j : B} {H : Set ((B → ℝ) →ₗ[ℝ] ℝ)} (hH : H ∈ wallSet cs)
    (hne : H ≠ halfSp (Pi.single j 1)) : (dact cs (cs.simple j)) ⁻¹' H ∈ wallSet cs := by
  obtain ⟨β, ⟨⟨u, b, rfl⟩, hpos⟩, rfl⟩ := hH
  rw [preimage_halfSp]
  refine ⟨_, ⟨⟨cs.simple j * u, b, sRefl_root cs j u b⟩, ?_⟩, rfl⟩
  rcases titsRep_root_pos_or_neg cs (cs.simple j * u) b with h | h
  · rwa [sRefl_root]
  · exfalso
    rw [← sRefl_root] at h
    obtain ⟨c, hc, hβ⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos h
    exact hne (by rw [hβ]; exact halfSp_smul_single hc j)

lemma preimage_single_not_mem (j : B) :
    (dact cs (cs.simple j)) ⁻¹' halfSp (Pi.single j (1 : ℝ)) ∉ wallSet cs := by
  intro h
  have h1 := esumF_mem_wall cs h
  rw [preimage_halfSp, sRefl_single_self] at h1
  simp only [halfSp, Set.mem_ofPred_eq, map_neg] at h1
  have h2 := esumF_pos (isPosVec_single (B := B) j)
  linarith

lemma preimage_preimage_simple (j : B) (H : Set ((B → ℝ) →ₗ[ℝ] ℝ)) :
    (dact cs (cs.simple j)) ⁻¹' ((dact cs (cs.simple j)) ⁻¹' H) = H := by
  ext φ
  simp only [Set.mem_preimage, dact_simple_simple]

lemma sepW_dact_simple_diff (j : B) (φ : (B → ℝ) →ₗ[ℝ] ℝ) :
    sepW cs (dact cs (cs.simple j) φ) \ {halfSp (Pi.single j 1)} =
      (fun H => (dact cs (cs.simple j)) ⁻¹' H) '' (sepW cs φ \ {halfSp (Pi.single j 1)}) := by
  ext H'
  constructor
  · rintro ⟨⟨hw, hn⟩, hne⟩
    rw [Set.mem_singleton_iff] at hne
    refine ⟨(dact cs (cs.simple j)) ⁻¹' H', ⟨⟨preimage_mem_wallSet cs hw hne, ?_⟩, ?_⟩,
      preimage_preimage_simple cs j H'⟩
    · simpa [Set.mem_preimage] using hn
    · rw [Set.mem_singleton_iff]
      intro h
      apply preimage_single_not_mem cs j
      rw [← h, preimage_preimage_simple]
      exact hw
  · rintro ⟨H, ⟨⟨hw, hn⟩, hne⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hne
    refine ⟨⟨preimage_mem_wallSet cs hw hne, ?_⟩, ?_⟩
    · simpa [Set.mem_preimage, dact_simple_simple] using hn
    · rw [Set.mem_singleton_iff]
      intro h
      apply preimage_single_not_mem cs j
      rw [← h, preimage_preimage_simple]
      exact hw

/-- Reflecting in a coordinate where `φ` is negative removes exactly one separating wall. -/
lemma encard_sepW_of_neg {j : B} {φ : (B → ℝ) →ₗ[ℝ] ℝ} (hφ : φ (Pi.single j 1) < 0) :
    (sepW cs (dact cs (cs.simple j) φ)).encard + 1 = (sepW cs φ).encard := by
  have hmem : halfSp (Pi.single j 1) ∈ sepW cs φ := by
    refine ⟨single_mem_wallSet cs j, ?_⟩
    simp only [halfSp, Set.mem_ofPred_eq, not_lt]
    exact hφ.le
  have hnot : halfSp (Pi.single j 1) ∉ sepW cs (dact cs (cs.simple j) φ) := by
    rintro ⟨-, h⟩
    apply h
    simp only [halfSp, Set.mem_ofPred_eq, dact_simple_apply, sRefl_single_self, map_neg]
    linarith
  have h1 : sepW cs (dact cs (cs.simple j) φ) =
      sepW cs (dact cs (cs.simple j) φ) \ {halfSp (Pi.single j 1)} := by
    ext H
    constructor
    · intro hH
      refine ⟨hH, ?_⟩
      rintro rfl
      exact hnot hH
    · intro hH
      exact hH.1
  rw [h1, sepW_dact_simple_diff, Set.InjOn.encard_image, Set.encard_sdiff_singleton_add_one hmem]
  intro H₁ _ H₂ _ h
  have h' := congrArg (fun H => (dact cs (cs.simple j)) ⁻¹' H) h
  simpa only [preimage_preimage_simple] using h'

/-- The wall count: `w • e` is separated from the chamber by exactly `ℓ(w)` walls. -/
lemma encard_sepW_dact_esumF (w : W) :
    (sepW cs (dact cs w esumF)).encard = cs.length w := by
  suffices h : ∀ n : ℕ, ∀ w : W, cs.length w = n → (sepW cs (dact cs w esumF)).encard = n from
    h _ w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff] at hw
    subst hw
    rw [dact_one, sepW_esumF]
    simp
  | succ n ih =>
    intro w hw
    have hw1 : w ≠ 1 := by
      rintro rfl
      simp at hw
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    have hl : cs.length (cs.simple i * w) = n := by
      have := cs.isLeftDescent_iff.mp hi
      omega
    have hpos : 0 < dact cs (cs.simple i * w) esumF (Pi.single i 1) := by
      rw [dact_apply]
      apply esumF_pos
      apply titsRep_pos_of_not_isRightDescent
      rw [cs.isRightDescent_inv_iff, cs.not_isLeftDescent_iff, cs.simple_mul_simple_cancel_left]
      omega
    have hneg : dact cs w esumF (Pi.single i 1) < 0 := by
      have : dact cs w esumF = dact cs (cs.simple i) (dact cs (cs.simple i * w) esumF) := by
        rw [← dact_mul, cs.simple_mul_simple_cancel_left]
      rw [this, dact_simple_apply, sRefl_single_self, map_neg]
      linarith
    have key := encard_sepW_of_neg cs hneg
    rw [← dact_mul, ih _ hl] at key
    rw [← key, Nat.cast_succ]

omit [Fintype B] [DecidableEq B] in
lemma enat_eq_of_add_one {x : ℕ∞} {n : ℕ} (h : x + 1 = ((n + 1 : ℕ) : ℕ∞)) : x = n := by
  cases x using ENat.recTopCoe with
  | top =>
    exfalso
    have hne : ((n + 1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
    rw [top_add] at h
    exact hne h.symm
  | coe m =>
    have h' : m + 1 = n + 1 := by exact_mod_cast h
    have : m = n := by omega
    subst this
    rfl

/-- Every functional with finitely many separating walls can be moved into the closed chamber. -/
lemma exists_chamber (n : ℕ) : ∀ φ : (B → ℝ) →ₗ[ℝ] ℝ, (sepW cs φ).encard = n →
    ∃ s : W, InCh (dact cs s φ) ∧ (sepW cs (dact cs s φ)).encard ≤ n := by
  induction n with
  | zero =>
    intro φ h
    by_cases hc : InCh φ
    · exact ⟨1, by rwa [dact_one], by rw [dact_one, h]⟩
    · exfalso
      simp only [InCh, not_forall, not_le] at hc
      obtain ⟨j, hj⟩ := hc
      have key := encard_sepW_of_neg cs hj
      rw [h] at key
      simp at key
  | succ n ih =>
    intro φ h
    by_cases hc : InCh φ
    · exact ⟨1, by rwa [dact_one], by rw [dact_one, h]⟩
    · simp only [InCh, not_forall, not_le] at hc
      obtain ⟨j, hj⟩ := hc
      have key := encard_sepW_of_neg cs hj
      rw [h] at key
      obtain ⟨s, hs1, hs2⟩ := ih _ (enat_eq_of_add_one key)
      refine ⟨s * cs.simple j, by rwa [dact_mul], ?_⟩
      rw [dact_mul]
      exact hs2.trans (by exact_mod_cast Nat.le_succ n)

/-! ## The stabilizer of a point of the closed chamber -/

lemma dact_simple_of_zero {q : (B → ℝ) →ₗ[ℝ] ℝ} {i : B} (hi : q (Pi.single i 1) = 0) :
    dact cs (cs.simple i) q = q :=
  LinearMap.ext fun x => by
    rw [dact_simple_apply, sRefl_apply, map_sub, map_smul, hi, smul_zero, sub_zero]

/-- The stabilizer of a functional. -/
private def stabG (q : (B → ℝ) →ₗ[ℝ] ℝ) : Subgroup W where
  carrier := {w | dact cs w q = q}
  one_mem' := dact_one cs q
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [dact_mul, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← dact_mul, inv_mul_cancel, dact_one]

lemma mem_stabG {q : (B → ℝ) →ₗ[ℝ] ℝ} {w : W} : w ∈ stabG cs q ↔ dact cs w q = q := Iff.rfl

lemma closure_le_stabG (q : (B → ℝ) →ₗ[ℝ] ℝ) :
    Subgroup.closure (cs.simple '' {i | q (Pi.single i 1) = 0}) ≤ stabG cs q := by
  rw [Subgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩
  exact (mem_stabG cs).mpr (dact_simple_of_zero cs hi)

lemma stabG_le_closure {q : (B → ℝ) →ₗ[ℝ] ℝ} (hq : InCh q) :
    stabG cs q ≤ Subgroup.closure (cs.simple '' {i | q (Pi.single i 1) = 0}) := by
  intro w hw
  suffices h : ∀ n : ℕ, ∀ w : W, cs.length w = n → w ∈ stabG cs q →
      w ∈ Subgroup.closure (cs.simple '' {i | q (Pi.single i 1) = 0}) from h _ w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hl hw
    by_cases hw1 : w = 1
    · rw [hw1]
      exact Subgroup.one_mem _
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    have hneg := isNegVec_of_isRightDescent cs (cs.isRightDescent_inv_iff.mpr hi)
    have hqi : q (Pi.single i 1) = 0 := by
      have h1 : q (titsRep cs w⁻¹ (Pi.single i 1)) ≤ 0 := hq.nonpos_of_neg hneg
      have h2 : q (titsRep cs w⁻¹ (Pi.single i 1)) = q (Pi.single i 1) := by
        rw [← dact_apply, (mem_stabG cs).mp hw]
      have h3 := hq i
      linarith
    have hsi : cs.simple i ∈ Subgroup.closure (cs.simple '' {i | q (Pi.single i 1) = 0}) :=
      Subgroup.subset_closure ⟨i, hqi, rfl⟩
    have hsw : cs.simple i * w ∈ stabG cs q :=
      (stabG cs q).mul_mem ((mem_stabG cs).mpr (dact_simple_of_zero cs hqi)) hw
    have hl' : cs.length (cs.simple i * w) < n := by
      have := cs.isLeftDescent_iff.mp hi
      omega
    have h1 := ih _ hl' _ rfl hsw
    have h2 := Subgroup.mul_mem _ hsi h1
    rwa [cs.simple_mul_simple_cancel_left] at h2

/-- An element fixing a chamber point `q` has length at most the number of walls separating `q`. -/
lemma length_le_of_mem_stabG {q : (B → ℝ) →ₗ[ℝ] ℝ} (hq : InCh q) {w : W} (hw : w ∈ stabG cs q) :
    (cs.length w : ℕ∞) ≤ (sepW cs q).encard := by
  rw [← encard_sepW_dact_esumF cs w]
  apply Set.encard_le_encard
  rintro H ⟨⟨β, ⟨⟨u, b, rfl⟩, hpos⟩, rfl⟩, hn⟩
  refine ⟨⟨_, ⟨⟨u, b, rfl⟩, hpos⟩, rfl⟩, ?_⟩
  simp only [halfSp, Set.mem_ofPred_eq, not_lt] at hn ⊢
  rw [dact_apply, ← Module.End.mul_apply, ← map_mul] at hn
  rcases titsRep_root_pos_or_neg cs (w⁻¹ * u) b with h | h
  · exact absurd (esumF_pos h) (not_lt.mpr hn)
  · have h1 := hq.nonpos_of_neg h
    rw [map_mul, Module.End.mul_apply, ← dact_apply, (mem_stabG cs).mp hw] at h1
    exact h1

omit [DecidableEq B] in
lemma finite_length_le_set (L : ℕ) : {w : W | cs.length w ≤ L}.Finite := by
  apply ((List.finite_length_le B L).image cs.wordProd).subset
  intro w hw
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  refine ⟨ω, ?_, rfl⟩
  have hw' : cs.length (cs.wordProd ω) ≤ L := hw
  show ω.length ≤ L
  rw [← hω.eq]
  exact hw'

/-! ## Tits' theorem -/

theorem tits_finite_subgroup (F : Subgroup W) (hF : Finite F) :
    ∃ J : Set B, Finite (Subgroup.closure (cs.simple '' J)) ∧
      ∃ s : W, ∀ x ∈ F, s * x * s⁻¹ ∈ Subgroup.closure (cs.simple '' J) := by
  have hFs : (F : Set W).Finite := Set.toFinite _
  set S := hFs.toFinset with hS
  have hSmem : ∀ f, f ∈ S ↔ f ∈ F := fun f => by simp [hS]
  set p : (B → ℝ) →ₗ[ℝ] ℝ := ∑ f ∈ S, dact cs f esumF with hp
  -- the averaged functional is `F`-invariant
  have hpfix : ∀ g ∈ F, dact cs g p = p := by
    intro g hg
    rw [hp, dact_sum]
    simp_rw [← dact_mul]
    apply Finset.sum_nbij' (fun f => g * f) (fun f => g⁻¹ * f)
    · intro f hf
      rw [hSmem] at hf ⊢
      exact F.mul_mem hg hf
    · intro f hf
      rw [hSmem] at hf ⊢
      exact F.mul_mem (F.inv_mem hg) hf
    · intro f _
      simp
    · intro f _
      simp
    · intro f _
      rfl
  -- only finitely many walls separate it from the chamber
  have hpfin : (sepW cs p).Finite := by
    have hsub : sepW cs p ⊆ ⋃ f ∈ (S : Set W), sepW cs (dact cs f esumF) := by
      rintro H ⟨hw, hn⟩
      obtain ⟨β, hβ, rfl⟩ := hw
      by_contra hcon
      simp only [Set.mem_iUnion, not_exists] at hcon
      apply hn
      show 0 < p β
      rw [hp, LinearMap.sum_apply]
      apply Finset.sum_pos
      · intro f hf
        by_contra hle
        exact hcon f hf ⟨⟨β, hβ, rfl⟩, hle⟩
      · exact ⟨1, (hSmem 1).mpr F.one_mem⟩
    refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet fun f _ => ?_) hsub
    exact Set.finite_of_encard_eq_coe (encard_sepW_dact_esumF cs f)
  obtain ⟨s, hsC, hsfin⟩ := exists_chamber cs (sepW cs p).ncard p hpfin.cast_ncard_eq.symm
  refine ⟨{i | dact cs s p (Pi.single i 1) = 0}, ?_, s, ?_⟩
  · have hfin : (Subgroup.closure (cs.simple '' {i | dact cs s p (Pi.single i 1) = 0}) :
        Set W).Finite := by
      refine (finite_length_le_set cs (sepW cs p).ncard).subset ?_
      intro w hw
      have hw' := closure_le_stabG cs _ hw
      have h1 := (length_le_of_mem_stabG cs hsC hw').trans hsfin
      show cs.length w ≤ (sepW cs p).ncard
      exact_mod_cast h1
    exact hfin.to_subtype
  · intro x hx
    apply stabG_le_closure cs hsC
    rw [mem_stabG, dact_mul, dact_mul, ← dact_mul cs s⁻¹ s, inv_mul_cancel, dact_one, hpfix x hx]

end Walls

end TitsFinite

theorem OMA.solution : OMA.R_arxiv_2407_01164_R1_H2_R3.H2 := by
  unfold OMA.R_arxiv_2407_01164_R1_H2_R3.H2
  intro W I _ _ M cs F hF
  classical
  have : Fintype I := Fintype.ofFinite I
  exact TitsFinite.tits_finite_subgroup cs F hF
