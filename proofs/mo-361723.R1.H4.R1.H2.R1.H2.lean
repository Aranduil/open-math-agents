import OMAReductions.R_mo_361723_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Complete direct proof of mo-361723.R1.H4.R1.H2.R1.H2 (single-pair simplicial handle slide).
Combines:
1. StepR1: Explicit continuous handle-slide homotopy H : I × B → |Lj| via Φ1, two-segment
   basepoint path in |W|, cumulative-sum ordered mapping cylinder null-homotopy N_j, and
   piecewise-affine disk sweep across the inner disk of F_none.
2. StepH1: Simplicial approximation and Q-invariance via stellar/barycentric subdivisions,
   mesh contraction, Lebesgue number lemma, contiguity chain, and straight-line homotopy in |W|.
3. StepH2: Collared pinch-sum homology formula `(pinchSum α δ ρ)_* = α_* - δ_*` via
   Mayer-Vietoris on the Dumbbell space and contractible-facet folding.
-/

section SectionR1

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4.R1.H2.R1.H2 (single-pair simplicial handle slide).

This reduction constructs the explicit continuous handle-slide homotopy
`H : I × B -> |Lj|` from `|inl ∘ fk| ∘ hΨk⁻¹` to a collared pinch-sum map
`g' : B -> |W|` (with sign `s : Bool`), using:
1. A singularity-free piecewise-affine deformation `Φ1` collapsing facet `F_none` to `bStar`.
2. An explicit two-segment path in `|W|` connecting basepoint images.
3. The cumulative-sum ordered mapping cylinder + cone null-homotopy `N_j : I × B -> |Lj|`.
4. A piecewise-affine disk-sweep homotopy across the inner disk `{radU x ≥ 1/2}` of `F_none`.

The remaining two hypotheses cleanly separate the combinatorial and homological steps:
- H1: Simplicial approximation + Q-invariance via stellar/barycentric subdivisions and contiguity.
- H2: Pinch-sum homology additivity on `B = ∂Δ^{n+1}` (`(pinchSum α δ ρ)_* = α_* - δ_*`).
-/

open CategoryTheory Limits AlgebraicTopology Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1

open Classical

/-! ### Part 1: Geometry of B = ∂Δ^{n+1} and pinch maps -/

abbrev BaseO (n : ℕ) := Option (Fin (n + 1))

abbrev BaseV (n r : ℕ) := Option (Fin r × Fin (n + 1))

abbrev simpB (n : ℕ) : Set (BaseO n → ℝ) :=
  {x | x ∈ stdSimplex ℝ (BaseO n) ∧ ∃ a, x a = 0}

def eNone (n : ℕ) : BaseO n → ℝ := fun
  | none => 1
  | some _ => 0

noncomputable def bStar (n : ℕ) : BaseO n → ℝ := fun
  | none => 0
  | some _ => 1 / ((n : ℝ) + 1)

private lemma continuous_if_le_of_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} {p q : X → ℝ}
    (hf : ContinuousOn f {x | p x ≤ q x}) (hg : ContinuousOn g {x | q x ≤ p x})
    (hp : Continuous p) (hq : Continuous q)
    (heq : ∀ x, p x = q x → f x = g x) :
    Continuous (fun x => if p x ≤ q x then f x else g x) := by
  rw [← continuousOn_univ]
  have hcov : {x | p x ≤ q x} ∪ {x | q x ≤ p x} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_total (p x) (q x)
  rw [← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hp hq) (isClosed_le hq hp)
  · exact hf.congr fun x hx => if_pos hx
  · refine hg.congr fun x hx => ?_
    by_cases h : p x ≤ q x
    · rw [if_pos h]; exact heq x (le_antisymm h hx)
    · rw [if_neg h]

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra hall; push Not at hall
  linarith [Finset.sum_nonpos hall]

noncomputable def radU (n : ℕ) (x : BaseO n → ℝ) : ℝ :=
  ((n : ℝ) + 1) * univ.inf' univ_nonempty (fun k : Fin (n + 1) => x (some k))

private lemma sum_option_eq {n : ℕ} (f : BaseO n → ℝ) :
    ∑ a : BaseO n, f a = f none + ∑ k : Fin (n + 1), f (some k) := by
  rw [Fintype.sum_option]

private lemma eNone_mem (n : ℕ) : eNone n ∈ simpB n := by
  refine ⟨⟨?_, ?_⟩, some 0, rfl⟩
  · intro a; cases a <;> simp [eNone]
  · rw [sum_option_eq]; simp [eNone]

private lemma bStar_mem (n : ℕ) : bStar n ∈ simpB n := by
  refine ⟨⟨?_, ?_⟩, none, rfl⟩
  · intro a; cases a <;> simp [bStar]; positivity
  · rw [sum_option_eq]
    simp only [bStar, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hpos]

private lemma continuous_radU (n : ℕ) : Continuous (radU n) := by
  unfold radU
  refine continuous_const.mul ?_
  have h : ∀ s : Finset (Fin (n + 1)), ∀ hs : s.Nonempty,
      Continuous (fun x : BaseO n → ℝ => s.inf' hs (fun k => x (some k))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a t ha ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun x : BaseO n → ℝ => (insert a t).inf' hs (fun k => x (some k))) =
            fun x => min (x (some a)) (t.inf' ht (fun k => x (some k))) := by
          funext x; exact Finset.inf'_insert ht (f := fun k => x (some k))
        rw [heq]
        exact (continuous_apply (some a)).min (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        simpa using continuous_apply (some a)
  exact h univ univ_nonempty

private lemma radU_nonneg {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ stdSimplex ℝ (BaseO n)) :
    0 ≤ radU n x := by
  unfold radU
  refine mul_nonneg (by positivity) ?_
  exact Finset.le_inf' _ _ fun k _ => hx.1 (some k)

private lemma radU_le_one {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ stdSimplex ℝ (BaseO n)) :
    radU n x ≤ 1 := by
  unfold radU
  have hinf : ∀ k : Fin (n + 1), univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l)) ≤ x (some k) :=
    fun k => Finset.inf'_le _ (mem_univ k)
  have hsum : ((n : ℝ) + 1) * univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l)) ≤
      ∑ k : Fin (n + 1), x (some k) := by
    calc ((n : ℝ) + 1) * univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l))
        = ∑ _k : Fin (n + 1), univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin (n + 1), x (some k) := Finset.sum_le_sum fun k _ => hinf k
  have htot := hx.2
  rw [sum_option_eq] at htot
  have h0 : 0 ≤ x none := hx.1 none
  linarith

private lemma radU_le_mul_coord {n : ℕ} (x : BaseO n → ℝ) (k : Fin (n + 1)) :
    radU n x ≤ ((n : ℝ) + 1) * x (some k) := by
  unfold radU
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ k)) (by positivity)

private lemma exists_coord_eq_radU {n : ℕ} (x : BaseO n → ℝ) :
    ∃ k : Fin (n + 1), ((n : ℝ) + 1) * x (some k) = radU n x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun l : Fin (n + 1) => x (some l))
  exact ⟨k, by unfold radU; rw [hk]⟩

private lemma radU_eq_zero_of_pos_none {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n)
    (hpos : 0 < x none) : radU n x = 0 := by
  obtain ⟨a, ha⟩ := hx.2
  cases a with
  | none => linarith
  | some k =>
    have hle := radU_le_mul_coord x k
    rw [ha, mul_zero] at hle
    exact le_antisymm hle (radU_nonneg hx.1)

private lemma none_eq_zero_of_radU_pos {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n)
    (hpos : 0 < radU n x) : x none = 0 := by
  by_contra hne
  have hlt : 0 < x none := lt_of_le_of_ne (hx.1.1 none) (Ne.symm hne)
  linarith [radU_eq_zero_of_pos_none hx hlt]

private lemma radU_eq_zero_iff {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n) :
    radU n x = 0 ↔ ∃ k : Fin (n + 1), x (some k) = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_coord_eq_radU x
    rw [h] at hk
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact ⟨k, (mul_eq_zero.mp hk).resolve_left hpos⟩
  · rintro ⟨k, hk⟩
    have hle := radU_le_mul_coord x k
    rw [hk, mul_zero] at hle
    exact le_antisymm hle (radU_nonneg hx.1)

private lemma radU_bStar (n : ℕ) : radU n (bStar n) = 1 := by
  unfold radU bStar
  have hinf : univ.inf' univ_nonempty (fun _k : Fin (n + 1) => (1 : ℝ) / ((n : ℝ) + 1)) =
      1 / ((n : ℝ) + 1) := by
    apply le_antisymm
    · exact Finset.inf'_le _ (mem_univ 0)
    · exact Finset.le_inf' _ _ fun _ _ => le_rfl
  rw [hinf]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

private noncomputable def phi1Fun (n : ℕ) (s : ℝ) (x : BaseO n → ℝ) (a : BaseO n) : ℝ :=
  let t := x none
  if t ≤ s / 2 then
    (1 - s + 2 * t) * ((x a - t * eNone n a) / (1 - t)) + (s - 2 * t) * bStar n a
  else
    (2 / (2 - s)) * x a - (s / (2 - s)) * eNone n a

private lemma phi1Fun_mem {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x : BaseO n → ℝ} (hx : x ∈ simpB n) : phi1Fun n s x ∈ simpB n := by
  have hx0 : ∀ a, 0 ≤ x a := hx.1.1
  have hxsum : ∑ a, x a = 1 := hx.1.2
  have htn0 : 0 ≤ x none := hx0 none
  have htn1 : x none ≤ 1 := by
    have := hxsum; rw [sum_option_eq] at this
    have hrest : 0 ≤ ∑ k : Fin (n + 1), x (some k) := Finset.sum_nonneg fun k _ => hx0 (some k)
    linarith
  have h2s : 0 < 2 - s := by linarith
  by_cases hle : x none ≤ s / 2
  · have h1t : 0 < 1 - x none := by linarith
    have h1t_ne : 1 - x none ≠ 0 := ne_of_gt h1t
    have hcoeff1 : 0 ≤ 1 - s + 2 * x none := by linarith
    have hcoeff2 : 0 ≤ s - 2 * x none := by linarith
    have hnum_nn : ∀ a, 0 ≤ x a - x none * eNone n a := by
      intro a; cases a with
      | none => simp [eNone]
      | some k => simp [eNone]; exact hx0 (some k)
    have hnum_sum : ∑ a : BaseO n, (x a - x none * eNone n a) = 1 - x none := by
      rw [Finset.sum_sub_distrib, hxsum, ← Finset.mul_sum]
      have he : ∑ a : BaseO n, eNone n a = 1 := (eNone_mem n).1.2
      rw [he, mul_one]
    refine ⟨⟨?_, ?_⟩, none, ?_⟩
    · intro a
      unfold phi1Fun
      rw [if_pos hle]
      exact add_nonneg (mul_nonneg hcoeff1 (div_nonneg (hnum_nn a) (le_of_lt h1t)))
        (mul_nonneg hcoeff2 ((bStar_mem n).1.1 a))
    · have hsum_eq : ∑ a : BaseO n, phi1Fun n s x a =
          (1 - s + 2 * x none) * ((∑ a, (x a - x none * eNone n a)) / (1 - x none)) +
          (s - 2 * x none) * (∑ a, bStar n a) := by
        simp only [phi1Fun, if_pos hle, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum_eq, hnum_sum, div_self h1t_ne, (bStar_mem n).1.2]
      ring
    · unfold phi1Fun; rw [if_pos hle]; simp [eNone, bStar]
  · push Not at hle
    have hpos_none : 0 < x none := by linarith
    obtain ⟨k, hk⟩ := (radU_eq_zero_iff hx).mp (radU_eq_zero_of_pos_none hx hpos_none)
    refine ⟨⟨?_, ?_⟩, some k, ?_⟩
    · intro a
      unfold phi1Fun; rw [if_neg (not_le.mpr hle)]
      cases a with
      | none =>
        simp only [eNone, mul_one]
        have : (2 / (2 - s)) * x none - s / (2 - s) = (2 * x none - s) / (2 - s) := by ring
        rw [this]
        exact div_nonneg (by linarith) (le_of_lt h2s)
      | some l =>
        simp only [eNone, mul_zero, sub_zero]
        exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt h2s)) (hx0 (some l))
    · have hsum_eq : ∑ a : BaseO n, phi1Fun n s x a =
          (2 / (2 - s)) * (∑ a, x a) - (s / (2 - s)) * (∑ a, eNone n a) := by
        simp only [phi1Fun, if_neg (not_le.mpr hle), Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_eq, hxsum, (eNone_mem n).1.2]
      have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s
      field_simp [h2s_ne]
    · unfold phi1Fun; rw [if_neg (not_le.mpr hle)]; simp [eNone, hk]

private lemma continuous_phi1 (n : ℕ) :
    Continuous (fun p : unitInterval × ↥(simpB n) =>
      (⟨phi1Fun n p.1.1 p.2.1, phi1Fun_mem p.1.2.1 p.1.2.2 p.2.2⟩ : ↥(simpB n))) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  have h1 : Continuous (fun p : unitInterval × ↥(simpB n) => p.2.1 none) :=
    (continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun p : unitInterval × ↥(simpB n) => (p.1 : ℝ) / 2) :=
    (continuous_subtype_val.comp continuous_fst).div_const 2
  have hA : ContinuousOn (fun p : unitInterval × ↥(simpB n) =>
      (1 - (p.1 : ℝ) + 2 * p.2.1 none) * ((p.2.1 a - p.2.1 none * eNone n a) / (1 - p.2.1 none)) +
      ((p.1 : ℝ) - 2 * p.2.1 none) * bStar n a)
      {p | p.2.1 none ≤ (p.1 : ℝ) / 2} := by
    intro p hp
    have h1t : 1 - p.2.1 none ≠ 0 := by
      have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hle : p.2.1 none ≤ (p.1 : ℝ) / 2 := hp
      linarith
    have hcont : ContinuousAt (fun q : unitInterval × ↥(simpB n) =>
        (1 - (q.1 : ℝ) + 2 * q.2.1 none) * ((q.2.1 a - q.2.1 none * eNone n a) / (1 - q.2.1 none)) +
        ((q.1 : ℝ) - 2 * q.2.1 none) * bStar n a) p := by
      refine ContinuousAt.add ?_ ?_
      · refine ContinuousAt.mul ?_ ?_
        · exact ((continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt).add
            (continuousAt_const.mul h1.continuousAt))
        · refine ContinuousAt.div ?_ ?_ h1t
          · exact ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.sub
              (h1.continuousAt.mul continuousAt_const)
          · exact continuousAt_const.sub h1.continuousAt
      · exact ((continuous_subtype_val.comp continuous_fst).continuousAt.sub
          (continuousAt_const.mul h1.continuousAt)).mul continuousAt_const
    exact hcont.continuousWithinAt
  have hB : ContinuousOn (fun p : unitInterval × ↥(simpB n) =>
      (2 / (2 - (p.1 : ℝ))) * p.2.1 a - ((p.1 : ℝ) / (2 - (p.1 : ℝ))) * eNone n a)
      {p | (p.1 : ℝ) / 2 ≤ p.2.1 none} := by
    intro p _
    have h2s : 2 - (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.2]
    have hcont : ContinuousAt (fun q : unitInterval × ↥(simpB n) =>
        (2 / (2 - (q.1 : ℝ))) * q.2.1 a - ((q.1 : ℝ) / (2 - (q.1 : ℝ))) * eNone n a) p := by
      refine ContinuousAt.sub ?_ ?_
      · exact (continuousAt_const.div (continuousAt_const.sub
          (continuous_subtype_val.comp continuous_fst).continuousAt) h2s).mul
          ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
      · exact ((continuous_subtype_val.comp continuous_fst).continuousAt.div
          (continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt) h2s).mul
          continuousAt_const
    exact hcont.continuousWithinAt
  have heq : ∀ p : unitInterval × ↥(simpB n), p.2.1 none = (p.1 : ℝ) / 2 →
      (1 - (p.1 : ℝ) + 2 * p.2.1 none) * ((p.2.1 a - p.2.1 none * eNone n a) / (1 - p.2.1 none)) +
      ((p.1 : ℝ) - 2 * p.2.1 none) * bStar n a =
      (2 / (2 - (p.1 : ℝ))) * p.2.1 a - ((p.1 : ℝ) / (2 - (p.1 : ℝ))) * eNone n a := by
    intro p hp
    have h2s : 2 - (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.2]
    rw [hp]
    field_simp [h2s]
    ring
  simpa only [phi1Fun] using continuous_if_le_of_continuousOn hA hB h1 h2 heq

noncomputable def q1Fun (n : ℕ) (x : BaseO n → ℝ) (a : BaseO n) : ℝ :=
  let t := x none
  if t ≤ 1 / 2 then (2 * t) * ((x a - t * eNone n a) / (1 - t)) + (1 - 2 * t) * bStar n a
  else 2 * x a - eNone n a

private lemma q1Fun_eq_phi1 (n : ℕ) (x : BaseO n → ℝ) : q1Fun n x = phi1Fun n 1 x := by
  funext a
  unfold q1Fun phi1Fun
  dsimp only
  split_ifs <;> ring

private lemma phi1Fun_zero (n : ℕ) {x : BaseO n → ℝ} (hx : x ∈ simpB n) :
    phi1Fun n 0 x = x := by
  funext a
  unfold phi1Fun
  by_cases h0 : x none ≤ 0 / 2
  · rw [if_pos h0]
    have hx0 : x none = 0 := le_antisymm (by linarith) (hx.1.1 none)
    rw [hx0]; ring
  · rw [if_neg h0]; ring

private noncomputable def q1Map (n : ℕ) : C(↥(simpB n), ↥(simpB n)) :=
  ⟨fun x => ⟨q1Fun n x.1, by rw [q1Fun_eq_phi1]; exact phi1Fun_mem zero_le_one le_rfl x.2⟩,
    by
      have h : (fun x : ↥(simpB n) => (⟨q1Fun n x.1, by rw [q1Fun_eq_phi1]; exact phi1Fun_mem zero_le_one le_rfl x.2⟩ : ↥(simpB n))) =
          (fun p : unitInterval × ↥(simpB n) => (⟨phi1Fun n p.1.1 p.2.1, phi1Fun_mem p.1.2.1 p.1.2.2 p.2.2⟩ : ↥(simpB n))) ∘
          (fun x => (1, x)) := by
        funext x; apply Subtype.ext; exact q1Fun_eq_phi1 n x.1
      rw [h]
      exact (continuous_phi1 n).comp (continuous_const.prodMk continuous_id)⟩

noncomputable def q2Fun (n : ℕ) (x : BaseO n → ℝ) (a : BaseO n) : ℝ :=
  let u := radU n x
  if u ≤ 1 / 2 then (2 * u) * ((x a - u * bStar n a) / (1 - u)) + (1 - 2 * u) * bStar n a
  else (2 * u - 1) * eNone n a + 2 * (x a - u * bStar n a)

private lemma q2Fun_mem {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n) : q2Fun n x ∈ simpB n := by
  have hx0 : ∀ a, 0 ≤ x a := hx.1.1
  have hxsum : ∑ a, x a = 1 := hx.1.2
  have hu0 : 0 ≤ radU n x := radU_nonneg hx.1
  have hu1 : radU n x ≤ 1 := radU_le_one hx.1
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum_nn : ∀ a, 0 ≤ x a - radU n x * bStar n a := by
    intro a; cases a with
    | none => simp [bStar]; exact hx0 none
    | some k =>
      simp only [bStar]
      have hle := radU_le_mul_coord x k
      have : radU n x * (1 / ((n : ℝ) + 1)) ≤ x (some k) := by
        rw [mul_one_div, div_le_iff₀ hposn]; linarith
      linarith
  have hnum_sum : ∑ a : BaseO n, (x a - radU n x * bStar n a) = 1 - radU n x := by
    rw [Finset.sum_sub_distrib, hxsum, ← Finset.mul_sum, (bStar_mem n).1.2, mul_one]
  by_cases hle : radU n x ≤ 1 / 2
  · have h1u : 0 < 1 - radU n x := by linarith
    have h1u_ne : 1 - radU n x ≠ 0 := ne_of_gt h1u
    have hnone_zero : x none = 0 ∨ radU n x = 0 := by
      by_cases hp : 0 < radU n x
      · exact Or.inl (none_eq_zero_of_radU_pos hx hp)
      · exact Or.inr (le_antisymm (not_lt.mp hp) hu0)
    refine ⟨⟨?_, ?_⟩, none, ?_⟩
    · intro a; unfold q2Fun; rw [if_pos hle]
      exact add_nonneg (mul_nonneg (by linarith) (div_nonneg (hnum_nn a) (le_of_lt h1u)))
        (mul_nonneg (by linarith) ((bStar_mem n).1.1 a))
    · have hsum_eq : ∑ a : BaseO n, q2Fun n x a =
          (2 * radU n x) * ((∑ a, (x a - radU n x * bStar n a)) / (1 - radU n x)) +
          (1 - 2 * radU n x) * (∑ a, bStar n a) := by
        simp only [q2Fun, if_pos hle, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum_eq, hnum_sum, div_self h1u_ne, (bStar_mem n).1.2]; ring
    · unfold q2Fun; rw [if_pos hle]
      rcases hnone_zero with hxn | hur
      · simp [bStar, hxn]
      · simp [bStar, hur]
  · push Not at hle
    have hupos : 0 < radU n x := by linarith
    have hxn : x none = 0 := none_eq_zero_of_radU_pos hx hupos
    obtain ⟨k, hk⟩ := exists_coord_eq_radU x
    refine ⟨⟨?_, ?_⟩, some k, ?_⟩
    · intro a; unfold q2Fun; rw [if_neg (not_le.mpr hle)]
      exact add_nonneg (mul_nonneg (by linarith) ((eNone_mem n).1.1 a))
        (mul_nonneg (by norm_num) (hnum_nn a))
    · have hsum_eq : ∑ a : BaseO n, q2Fun n x a =
          (2 * radU n x - 1) * (∑ a, eNone n a) + 2 * (∑ a, (x a - radU n x * bStar n a)) := by
        simp only [q2Fun, if_neg (not_le.mpr hle), Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_eq, (eNone_mem n).1.2, hnum_sum]; ring
    · unfold q2Fun; rw [if_neg (not_le.mpr hle)]
      simp only [eNone, bStar, mul_zero, zero_add]
      have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
      rw [← hk]; field_simp [hne]; ring

private lemma continuous_q2 (n : ℕ) :
    Continuous (fun x : ↥(simpB n) => (⟨q2Fun n x.1, q2Fun_mem x.2⟩ : ↥(simpB n))) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  have hu : Continuous (fun x : ↥(simpB n) => radU n x.1) :=
    (continuous_radU n).comp continuous_subtype_val
  have hA : ContinuousOn (fun x : ↥(simpB n) =>
      (2 * radU n x.1) * ((x.1 a - radU n x.1 * bStar n a) / (1 - radU n x.1)) +
      (1 - 2 * radU n x.1) * bStar n a)
      {x | radU n x.1 ≤ 1 / 2} := by
    intro x hx
    have h1u : 1 - radU n x.1 ≠ 0 := by linarith [show radU n x.1 ≤ 1 / 2 from hx]
    have hcont : ContinuousAt (fun y : ↥(simpB n) =>
        (2 * radU n y.1) * ((y.1 a - radU n y.1 * bStar n a) / (1 - radU n y.1)) +
        (1 - 2 * radU n y.1) * bStar n a) x := by
      refine ContinuousAt.add ?_ ?_
      · refine ContinuousAt.mul (continuousAt_const.mul hu.continuousAt) ?_
        refine ContinuousAt.div ?_ (continuousAt_const.sub hu.continuousAt) h1u
        exact ((continuous_apply a).comp continuous_subtype_val).continuousAt.sub
          (hu.continuousAt.mul continuousAt_const)
      · exact (continuousAt_const.sub (continuousAt_const.mul hu.continuousAt)).mul continuousAt_const
    exact hcont.continuousWithinAt
  have hB : ContinuousOn (fun x : ↥(simpB n) =>
      (2 * radU n x.1 - 1) * eNone n a + 2 * (x.1 a - radU n x.1 * bStar n a))
      {x | 1 / 2 ≤ radU n x.1} := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.mul hu).sub continuous_const).mul continuous_const).add
      (continuous_const.mul (((continuous_apply a).comp continuous_subtype_val).sub
        (hu.mul continuous_const)))
  have heq : ∀ x : ↥(simpB n), radU n x.1 = 1 / 2 →
      (2 * radU n x.1) * ((x.1 a - radU n x.1 * bStar n a) / (1 - radU n x.1)) +
      (1 - 2 * radU n x.1) * bStar n a =
      (2 * radU n x.1 - 1) * eNone n a + 2 * (x.1 a - radU n x.1 * bStar n a) := by
    intro x hx; rw [hx]; ring
  simpa only [q2Fun] using continuous_if_le_of_continuousOn hA hB hu continuous_const heq

private noncomputable def q2Map (n : ℕ) : C(↥(simpB n), ↥(simpB n)) :=
  ⟨fun x => ⟨q2Fun n x.1, q2Fun_mem x.2⟩, continuous_q2 n⟩

private lemma q1Fun_of_none_zero {n : ℕ} {x : BaseO n → ℝ} (hxn : x none = 0) :
    q1Fun n x = bStar n := by
  funext a; unfold q1Fun; rw [hxn, if_pos (by norm_num)]; ring

private lemma q2Fun_of_radU_zero {n : ℕ} {x : BaseO n → ℝ} (hu : radU n x = 0) :
    q2Fun n x = bStar n := by
  funext a; unfold q2Fun; rw [hu, if_pos (by norm_num)]; ring

private lemma q2Fun_bStar (n : ℕ) : q2Fun n (bStar n) = eNone n := by
  funext a; unfold q2Fun; rw [radU_bStar, if_neg (by norm_num)]; ring

private lemma innerScale_mem {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n)
    (hxn : x none = 0) (hu : 1 / 2 ≤ radU n x) :
    (fun a => 2 * x a - bStar n a) ∈ simpB n := by
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨⟨?_, ?_⟩, none, by simp [bStar, hxn]⟩
  · intro a; cases a with
    | none => simp [bStar, hxn]
    | some k =>
      simp only [bStar]
      have hle := radU_le_mul_coord x k
      have : 1 / ((n : ℝ) + 1) ≤ 2 * x (some k) := by
        rw [div_le_iff₀ hposn]; linarith
      linarith
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1.2, (bStar_mem n).1.2]; ring

private lemma radU_innerScale {n : ℕ} (x : BaseO n → ℝ) :
    radU n (fun a => 2 * x a - bStar n a) = 2 * radU n x - 1 := by
  unfold radU bStar
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
  have hinf : univ.inf' univ_nonempty (fun k : Fin (n + 1) => 2 * x (some k) - 1 / ((n : ℝ) + 1)) =
      2 * univ.inf' univ_nonempty (fun k : Fin (n + 1) => x (some k)) - 1 / ((n : ℝ) + 1) := by
    apply le_antisymm
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun l : Fin (n + 1) => x (some l))
      rw [hk]
      exact Finset.inf'_le (f := fun l : Fin (n + 1) => 2 * x (some l) - 1 / ((n : ℝ) + 1)) (mem_univ k)
    · refine Finset.le_inf' _ _ fun k _ => ?_
      linarith [Finset.inf'_le (f := fun l : Fin (n + 1) => x (some l)) (mem_univ k)]
  rw [hinf]; field_simp [hne]

private lemma sweepScale_mem {n : ℕ} {x' : BaseO n → ℝ} (hx' : x' ∈ simpB n)
    (hx'n : x' none = 0) {lam : ℝ} (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1)
    (hu' : (1 - lam) / 2 ≤ radU n x') :
    (fun a => (2 / (1 + lam)) * x' a - ((1 - lam) / (1 + lam)) * bStar n a) ∈ simpB n := by
  have h1l : 0 < 1 + lam := by linarith
  have h1l_ne : 1 + lam ≠ 0 := ne_of_gt h1l
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨⟨?_, ?_⟩, none, by simp [bStar, hx'n]⟩
  · intro a; cases a with
    | none => simp [bStar, hx'n]
    | some k =>
      simp only [bStar]
      have hle := radU_le_mul_coord x' k
      have hk : (1 - lam) / ((n : ℝ) + 1) ≤ 2 * x' (some k) := by
        rw [div_le_iff₀ hposn]; linarith
      have : ((1 - lam) / (1 + lam)) * (1 / ((n : ℝ) + 1)) ≤ (2 / (1 + lam)) * x' (some k) := by
        have h1 : ((1 - lam) / (1 + lam)) * (1 / ((n : ℝ) + 1)) = ((1 - lam) / ((n : ℝ) + 1)) / (1 + lam) := by ring
        have h2 : (2 / (1 + lam)) * x' (some k) = (2 * x' (some k)) / (1 + lam) := by ring
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hk (le_of_lt h1l)
      linarith
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx'.1.2, (bStar_mem n).1.2]
    field_simp [h1l_ne]; ring

private lemma radU_sweepScale {n : ℕ} (x' : BaseO n → ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    radU n (fun a => (2 / (1 + lam)) * x' a - ((1 - lam) / (1 + lam)) * bStar n a) =
      (2 * radU n x' - (1 - lam)) / (1 + lam) := by
  unfold radU bStar
  have h1l : 0 < 1 + lam := by linarith
  have h1l_ne : 1 + lam ≠ 0 := ne_of_gt h1l
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
  have hinf : univ.inf' univ_nonempty
      (fun k : Fin (n + 1) => (2 / (1 + lam)) * x' (some k) - ((1 - lam) / (1 + lam)) * (1 / ((n : ℝ) + 1))) =
      (2 / (1 + lam)) * univ.inf' univ_nonempty (fun k : Fin (n + 1) => x' (some k)) -
      ((1 - lam) / (1 + lam)) * (1 / ((n : ℝ) + 1)) := by
    apply le_antisymm
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun l : Fin (n + 1) => x' (some l))
      rw [hk]
      exact Finset.inf'_le
        (f := fun l : Fin (n + 1) => (2 / (1 + lam)) * x' (some l) - ((1 - lam) / (1 + lam)) * (1 / ((n : ℝ) + 1)))
        (mem_univ k)
    · refine Finset.le_inf' _ _ fun k _ => ?_
      have hk := Finset.inf'_le (f := fun l : Fin (n + 1) => x' (some l)) (mem_univ k)
      have hmul := mul_le_mul_of_nonneg_left hk (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt h1l))
      linarith
  rw [hinf]; field_simp [hne, h1l_ne]

/-! ### Part 2: Compactness, homeomorphism inverse, wedge projections and paths in |W| -/

private lemma compact_realization {m : ℕ} (S : Finset (Finset (Fin m))) :
    IsCompact {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} := by
  have hclosed : IsClosed {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} := by
    have heq : {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} =
        stdSimplex ℝ (Fin m) ∩ ⋃ σ ∈ S, ⋂ u ∈ (univ \ σ), {x : Fin m → ℝ | x u = 0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
        Finset.mem_sdiff, Finset.mem_univ, true_and, exists_prop]
      refine and_congr_right fun hx => exists_congr fun σ => and_congr_right fun _ => ?_
      constructor
      · intro h u hu
        by_contra hne
        exact hu (h u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
      · intro h u hpos
        by_contra hu
        linarith [h u hu]
    rw [heq]
    refine (isClosed_stdSimplex ℝ (Fin m)).inter ?_
    refine Set.Finite.isClosed_biUnion S.finite_toSet fun σ _ => ?_
    refine isClosed_biInter fun u _ => ?_
    exact isClosed_eq (continuous_apply u) continuous_const
  exact (isCompact_stdSimplex ℝ (Fin m)).of_isClosed_subset hclosed fun _ hx => hx.1

private noncomputable def homeoOfBijective {m : ℕ} (S : Finset (Finset (Fin m))) (n : ℕ)
    (hΨ : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}, ↥(simpB n)))
    (hbij : Bijective hΨ) :
    ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} ≃ₜ ↥(simpB n) := by
  haveI : CompactSpace ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} :=
    isCompact_iff_compactSpace.mp (compact_realization S)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective hΨ hbij) hΨ.continuous

noncomputable def wedgeW (n r : ℕ) : Finset (Finset (BaseV n r)) :=
  univ.filter fun s => s.Nonempty ∧ #s ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

def realW (n r : ℕ) : Set (BaseV n r → ℝ) :=
  {y | y ∈ stdSimplex ℝ (BaseV n r) ∧ ∃ s ∈ wedgeW n r, ∀ v, 0 < y v → v ∈ s}

private def eVertW {n r : ℕ} (v : BaseV n r) : BaseV n r → ℝ :=
  fun w => if w = v then 1 else 0

private lemma eVertW_mem {n r : ℕ} (v : BaseV n r) : eVertW v ∈ realW n r := by
  refine ⟨⟨fun w => by unfold eVertW; split_ifs <;> norm_num, ?_⟩, {v}, ?_, ?_⟩
  · simp [eVertW]
  · simp only [wedgeW, mem_filter, mem_univ, true_and, singleton_nonempty, card_singleton,
      mem_singleton]
    refine ⟨by omega, fun a b ha hb => ?_⟩
    have : some a = some b := ha.trans hb.symm
    exact congrArg Prod.fst (Option.some.inj this)
  · intro w hw
    unfold eVertW at hw
    split_ifs at hw with h
    · exact mem_singleton.mpr h
    · linarith

private lemma pair_none_mem_wedgeW {n r : ℕ} (hn : 2 ≤ n) (v : BaseV n r) :
    ({v, none} : Finset (BaseV n r)) ∈ wedgeW n r := by
  simp only [wedgeW, mem_filter, mem_univ, true_and]
  refine ⟨⟨v, mem_insert_self _ _⟩, ?_, fun a b ha hb => ?_⟩
  · have hle : #({v, none} : Finset (BaseV n r)) ≤ 2 := Finset.card_le_two
    omega
  · rcases mem_insert.mp ha with ha1 | ha2
    · rcases mem_insert.mp hb with hb1 | hb2
      · exact congrArg Prod.fst (Option.some.inj (ha1.trans hb1.symm))
      · simp at hb2
    · simp at ha2

private noncomputable def pathToNoneW {n r : ℕ} (hn : 2 ≤ n) (y : ↥(realW n r)) :
    C(unitInterval, ↥(realW n r)) := by
  have hne : ∃ v : BaseV n r, 0 < y.1 v := by
    by_contra hall; push Not at hall
    have hsum : ∑ v : BaseV n r, y.1 v = 0 :=
      Finset.sum_eq_zero fun v _ => le_antisymm (hall v) (y.2.1.1 v)
    linarith [y.2.1.2]
  let v0 : BaseV n r := Classical.choose hne
  have hv0 : 0 < y.1 v0 := Classical.choose_spec hne
  refine ⟨fun t => ⟨fun w =>
      if (t : ℝ) ≤ 1 / 2 then (1 - 2 * (t : ℝ)) * y.1 w + (2 * (t : ℝ)) * eVertW v0 w
      else (2 - 2 * (t : ℝ)) * eVertW v0 w + (2 * (t : ℝ) - 1) * eVertW none w, ?_⟩, ?_⟩
  · obtain ⟨s, hsW, hsy⟩ := y.2.2
    have hv0s : v0 ∈ s := hsy v0 hv0
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · have ht0 : 0 ≤ (t : ℝ) := t.2.1
      refine ⟨⟨fun w => ?_, ?_⟩, s, hsW, fun w hw => ?_⟩
      · dsimp only; rw [if_pos hle]
        exact add_nonneg (mul_nonneg (by linarith) (y.2.1.1 w))
          (mul_nonneg (by linarith) ((eVertW_mem v0).1.1 w))
      · simp only [if_pos hle, Finset.sum_add_distrib, ← Finset.mul_sum, y.2.1.2, (eVertW_mem v0).1.2]
        ring
      · dsimp only at hw; rw [if_pos hle] at hw
        by_contra hws
        have hyw : y.1 w = 0 := le_antisymm (not_lt.mp fun h => hws (hsy w h)) (y.2.1.1 w)
        have hew : eVertW v0 w = 0 := if_neg (by intro h; subst h; exact hws hv0s)
        rw [hyw, hew] at hw; linarith
    · push Not at hle
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      refine ⟨⟨fun w => ?_, ?_⟩, {v0, none}, pair_none_mem_wedgeW hn v0, fun w hw => ?_⟩
      · dsimp only; rw [if_neg (not_le.mpr hle)]
        exact add_nonneg (mul_nonneg (by linarith) ((eVertW_mem v0).1.1 w))
          (mul_nonneg (by linarith) ((eVertW_mem none).1.1 w))
      · simp only [if_neg (not_le.mpr hle), Finset.sum_add_distrib, ← Finset.mul_sum,
          (eVertW_mem v0).1.2, (eVertW_mem none).1.2]
        ring
      · dsimp only at hw; rw [if_neg (not_le.mpr hle)] at hw
        by_contra hws
        have h1 : w ≠ v0 := fun h => hws (h ▸ mem_insert_self _ _)
        have h2 : w ≠ none := fun h => hws (h ▸ mem_insert_of_mem (mem_singleton_self _))
        simp [eVertW, h1, h2] at hw
  · refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    have hA : ContinuousOn (fun t : unitInterval => (1 - 2 * (t : ℝ)) * y.1 w + (2 * (t : ℝ)) * eVertW v0 w)
        {t | (t : ℝ) ≤ 1 / 2} :=
      (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const).add
        ((continuous_const.mul continuous_subtype_val).mul continuous_const)).continuousOn
    have hB : ContinuousOn (fun t : unitInterval => (2 - 2 * (t : ℝ)) * eVertW v0 w + (2 * (t : ℝ) - 1) * eVertW none w)
        {t | 1 / 2 ≤ (t : ℝ)} :=
      (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const).add
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const)).continuousOn
    exact continuous_if_le_of_continuousOn hA hB continuous_subtype_val continuous_const fun t ht => by rw [ht]; ring

private lemma pathToNoneW_zero {n r : ℕ} (hn : 2 ≤ n) (y : ↥(realW n r)) :
    pathToNoneW hn y 0 = y := by
  apply Subtype.ext; funext w
  simp [pathToNoneW]

private lemma pathToNoneW_one {n r : ℕ} (hn : 2 ≤ n) (y : ↥(realW n r)) :
    pathToNoneW hn y 1 = ⟨eVertW none, eVertW_mem none⟩ := by
  apply Subtype.ext; funext w
  dsimp only [pathToNoneW, ContinuousMap.coe_mk]
  have h : ¬ ((1 : unitInterval).1 ≤ 1 / 2) := by norm_num
  rw [if_neg h]; simp; norm_num

private noncomputable def pathInW {n r : ℕ} (hn : 2 ≤ n) (y1 y2 : ↥(realW n r)) :
    C(unitInterval, ↥(realW n r)) :=
  let p1 := pathToNoneW hn y1
  let p2 := pathToNoneW hn y2
  ⟨fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      p1 ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
    else
      p2 ⟨2 - 2 * (t : ℝ), by linarith [t.2.2], by linarith⟩, by
    have hA : ContinuousOn (fun t : unitInterval =>
        p1 ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩)
        {t | (t : ℝ) ≤ 1 / 2} := by
      refine (p1.continuous.comp ?_).continuousOn
      exact Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
    have hB : ContinuousOn (fun t : unitInterval =>
        p2 ⟨min 1 (max 0 (2 - 2 * (t : ℝ))), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
        {t | 1 / 2 ≤ (t : ℝ)} := by
      refine (p2.continuous.comp ?_).continuousOn
      exact Continuous.subtype_mk (continuous_const.min (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_subtype_val)))) _
    have heq_fn : (fun t : unitInterval =>
        if h : (t : ℝ) ≤ 1 / 2 then
          p1 ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
        else
          p2 ⟨2 - 2 * (t : ℝ), by linarith [t.2.2], by linarith⟩) =
        fun t : unitInterval =>
        if (t : ℝ) ≤ 1 / 2 then
          p1 ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
        else
          p2 ⟨min 1 (max 0 (2 - 2 * (t : ℝ))), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ := by
      funext t
      by_cases h : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos h, if_pos h]; congr 1; apply Subtype.ext; dsimp; exact (min_eq_right (by linarith)).symm
      · rw [dif_neg h, if_neg h]; congr 1; apply Subtype.ext; dsimp
        rw [max_eq_right (by linarith [t.2.2]), min_eq_right (by linarith)]
    rw [heq_fn]
    refine continuous_if_le_of_continuousOn hA hB continuous_subtype_val continuous_const fun t ht => ?_
    have h1 : (⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩ : unitInterval) = 1 :=
      Subtype.ext (by dsimp; rw [ht]; norm_num)
    have h2 : (⟨min 1 (max 0 (2 - 2 * (t : ℝ))), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ : unitInterval) = 1 :=
      Subtype.ext (by dsimp; rw [ht]; norm_num)
    rw [h1, h2, pathToNoneW_one, pathToNoneW_one]⟩

private lemma pathInW_zero {n r : ℕ} (hn : 2 ≤ n) (y1 y2 : ↥(realW n r)) :
    pathInW hn y1 y2 0 = y1 := by
  dsimp only [pathInW, ContinuousMap.coe_mk]
  rw [dif_pos (by norm_num)]
  calc pathToNoneW hn y1 ⟨2 * (0 : unitInterval).1, _⟩ = pathToNoneW hn y1 0 :=
        congrArg _ (Subtype.ext (by simp))
    _ = y1 := pathToNoneW_zero hn y1

private lemma pathInW_one {n r : ℕ} (hn : 2 ≤ n) (y1 y2 : ↥(realW n r)) :
    pathInW hn y1 y2 1 = y2 := by
  dsimp only [pathInW, ContinuousMap.coe_mk]
  rw [dif_neg (by norm_num)]
  calc pathToNoneW hn y2 ⟨2 - 2 * (1 : unitInterval).1, _⟩ = pathToNoneW hn y2 0 :=
        congrArg _ (Subtype.ext (by simp))
    _ = y2 := pathToNoneW_zero hn y2

private noncomputable def projW {n r : ℕ} (i : Fin r) : C(↥(realW n r), ↥(simpB n)) :=
  ⟨fun y => ⟨fun | none => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k)) | some k => y.1 (some (i, k)), by
    have hsub : ∑ k : Fin (n + 1), y.1 (some (i, k)) ≤ 1 := by
      rw [← y.2.1.2]
      have hinj : Function.Injective (fun k : Fin (n + 1) => (some (i, k) : BaseV n r)) :=
        fun a b h => congrArg Prod.snd (Option.some.inj h)
      calc ∑ k : Fin (n + 1), y.1 (some (i, k))
          = ∑ v ∈ univ.image (fun k : Fin (n + 1) => (some (i, k) : BaseV n r)), y.1 v := by
            rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        _ ≤ ∑ v : BaseV n r, y.1 v :=
            Finset.sum_le_univ_sum_of_nonneg fun v => y.2.1.1 v
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · cases a with
      | none => linarith
      | some k => exact y.2.1.1 (some (i, k))
    · rw [sum_option_eq]; ring
    · obtain ⟨s, hsW, hsy⟩ := y.2.2
      have hcard : #s ≤ n + 1 := (mem_filter.mp hsW).2.2.1
      by_cases hfull : ∀ k : Fin (n + 1), some (i, k) ∈ s
      · refine ⟨none, ?_⟩
        have hs_eq : s = univ.image (fun k : Fin (n + 1) => (some (i, k) : BaseV n r)) := by
          have hinj : Function.Injective (fun k : Fin (n + 1) => (some (i, k) : BaseV n r)) :=
            fun a b h => congrArg Prod.snd (Option.some.inj h)
          have hsub_s : univ.image (fun k : Fin (n + 1) => (some (i, k) : BaseV n r)) ⊆ s := by
            intro v hv; obtain ⟨k, _, rfl⟩ := mem_image.mp hv; exact hfull k
          have hcard_im : #(univ.image (fun k : Fin (n + 1) => (some (i, k) : BaseV n r))) = n + 1 := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          exact (Finset.eq_of_subset_of_card_le hsub_s (by omega)).symm
        have hsum_s : ∑ k : Fin (n + 1), y.1 (some (i, k)) = 1 := by
          have hinj : Function.Injective (fun k : Fin (n + 1) => (some (i, k) : BaseV n r)) :=
            fun a b h => congrArg Prod.snd (Option.some.inj h)
          rw [← Finset.sum_image (fun a _ b _ h => hinj h), ← hs_eq]
          rw [← y.2.1.2]
          exact Finset.sum_subset (subset_univ s) fun v _ hvs =>
            le_antisymm (not_lt.mp fun h => hvs (hsy v h)) (y.2.1.1 v)
        linarith
      · push Not at hfull
        obtain ⟨k, hk⟩ := hfull
        refine ⟨some k, ?_⟩
        exact le_antisymm (not_lt.mp fun h => hk (hsy _ h)) (y.2.1.1 _)⟩, by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    cases a with
    | none =>
      exact continuous_const.sub (continuous_finset_sum _ fun k _ =>
        (continuous_apply (some (i, k))).comp continuous_subtype_val)
    | some k =>
      exact (continuous_apply (some (i, k))).comp continuous_subtype_val⟩

private noncomputable def mapToW {n r m : ℕ} (S : Finset (Finset (Fin m))) (f : Fin m → BaseV n r)
    (hSf : ∀ σ ∈ S, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧ σ.image f ∈ wedgeW n r) :
    C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}, ↥(realW n r)) :=
  ⟨fun x => ⟨fun v => ∑ u with f u = v, x.1 u, by
    obtain ⟨σ, hσS, hσx⟩ := x.2.2
    refine ⟨⟨fun v => Finset.sum_nonneg fun u _ => x.2.1.1 u, ?_⟩, σ.image f, (hSf σ hσS).2.2, fun v hv => ?_⟩
    · have hpart := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m)))
        (t := (univ : Finset (BaseV n r))) (g := f) (f := x.1) (fun _ _ => mem_univ _)
      simpa [hpart] using x.2.1.2
    · obtain ⟨u, hu, hupos⟩ := exists_pos_of_sum_pos hv
      exact mem_image.mpr ⟨u, hσx u hupos, (mem_filter.mp hu).2⟩⟩, by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_subtype_val⟩

/-! ### Part 3: Cumulative-sum ordered mapping cylinder + cone null-homotopy N_j -/

noncomputable def coneLj {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r) :
    Finset (Finset (BaseV n r ⊕ Option (Fin m))) :=
  univ.filter fun u => u.Nonempty ∧
    (u ∈ (wedgeW n r).image (Finset.image inl) ∨ ∃ σ ∈ Sj,
      u ⊆ insert (inr none) (σ.image fun a => inr (some a)) ∨
      ∃ t, u ⊆ (σ.filter (· ≤ t)).image (fun a => inr (some a)) ∪ (σ.filter (t ≤ ·)).image (inl ∘ fj))

def realLj {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r) :
    Set (BaseV n r ⊕ Option (Fin m) → ℝ) :=
  {y | y ∈ stdSimplex ℝ (BaseV n r ⊕ Option (Fin m)) ∧ ∃ u ∈ coneLj Sj fj, ∀ z, 0 < y z → z ∈ u}

private noncomputable def inclW {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r) :
    C(↥(realW n r), ↥(realLj Sj fj)) :=
  ⟨fun y => ⟨fun | inl v => y.1 v | inr _ => 0, by
    obtain ⟨s, hsW, hsy⟩ := y.2.2
    refine ⟨⟨fun z => by cases z with | inl v => exact y.2.1.1 v | inr _ => exact le_rfl, ?_⟩,
      s.image inl, ?_, fun z hz => ?_⟩
    · rw [Fintype.sum_sum_type]; simp [y.2.1.2]
    · simp only [coneLj, mem_filter, mem_univ, true_and]
      exact ⟨((mem_filter.mp hsW).2.1).image inl, Or.inl (mem_image_of_mem _ hsW)⟩
    · cases z with
      | inl v => exact mem_image_of_mem inl (hsy v hz)
      | inr _ => linarith⟩, by
    refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
    cases z with
    | inl v => exact (continuous_apply v).comp continuous_subtype_val
    | inr _ => exact continuous_const⟩

private noncomputable def cumLt {m : ℕ} (z : Fin m → ℝ) (u : Fin m) : ℝ :=
  ∑ v with v < u, z v

private noncomputable def cumLe {m : ℕ} (z : Fin m → ℝ) (u : Fin m) : ℝ :=
  ∑ v with v ≤ u, z v

private lemma cumLe_eq_cumLt_add {m : ℕ} (z : Fin m → ℝ) (u : Fin m) :
    cumLe z u = cumLt z u + z u := by
  unfold cumLe cumLt
  have h : (univ.filter fun v : Fin m => v ≤ u) = insert u (univ.filter fun v : Fin m => v < u) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_insert]; exact le_iff_eq_or_lt
  rw [h, Finset.sum_insert (by simp), add_comm]

private lemma cumLt_le_cumLe {m : ℕ} {z : Fin m → ℝ} (hz : ∀ u, 0 ≤ z u) (u : Fin m) :
    cumLt z u ≤ cumLe z u := by
  rw [cumLe_eq_cumLt_add]; linarith [hz u]

private lemma cumLe_le_cumLt_of_lt {m : ℕ} {z : Fin m → ℝ} (hz : ∀ u, 0 ≤ z u) {u v : Fin m}
    (huv : u < v) : cumLe z u ≤ cumLt z v := by
  unfold cumLe cumLt
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact lt_of_le_of_lt hw huv)
    (fun w _ _ => hz w)

private noncomputable def nullHomotopyJ {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r)
    (hSj : ∀ σ ∈ Sj, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sj) ∧ σ.image fj ∈ wedgeW n r) :
    C(unitInterval × ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sj, ∀ u, 0 < x u → u ∈ σ},
      ↥(realLj Sj fj)) := by
  let Rj := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sj, ∀ u, 0 < x u → u ∈ σ}
  let aW (s : ℝ) (z : Fin m → ℝ) (u : Fin m) : ℝ := max 0 (min (cumLe z u) s - cumLt z u)
  let bW (s : ℝ) (z : Fin m → ℝ) (u : Fin m) : ℝ := max 0 (cumLe z u - max (cumLt z u) s)
  have hab_add : ∀ (s : ℝ) (z : Fin m → ℝ), (∀ u, 0 ≤ z u) → ∀ u, aW s z u + bW s z u = z u := by
    intro s z hz u
    have hle : cumLt z u ≤ cumLe z u := cumLt_le_cumLe hz u
    have hdiff : cumLe z u - cumLt z u = z u := by rw [cumLe_eq_cumLt_add]; ring
    dsimp only [aW, bW]
    by_cases h1 : s ≤ cumLt z u
    · rw [min_eq_right (le_trans h1 hle), max_eq_left (by linarith), max_eq_left h1, max_eq_right (by linarith)]
      linarith
    · push Not at h1
      by_cases h2 : s ≤ cumLe z u
      · rw [min_eq_right h2, max_eq_right (by linarith), max_eq_right (le_of_lt h1), max_eq_right (by linarith)]
        linarith
      · push Not at h2
        rw [min_eq_left (le_of_lt h2), max_eq_right (by linarith), max_eq_right (le_of_lt h1),
          max_eq_left (by linarith)]
        linarith
  have hfun_mem : ∀ (p : unitInterval × ↥Rj),
      (fun z : BaseV n r ⊕ Option (Fin m) =>
        if (p.1 : ℝ) ≤ 1 / 2 then
          match z with
          | inl v => ∑ u with fj u = v, bW (2 * (p.1 : ℝ)) p.2.1 u
          | inr none => 0
          | inr (some u) => aW (2 * (p.1 : ℝ)) p.2.1 u
        else
          match z with
          | inl _ => 0
          | inr none => 2 * (p.1 : ℝ) - 1
          | inr (some u) => (2 - 2 * (p.1 : ℝ)) * p.2.1 u) ∈ realLj Sj fj := by
    rintro ⟨t, x⟩
    obtain ⟨σ, hσSj, hσx⟩ := x.2.2
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · let s := 2 * (t : ℝ)
      have ha_nn : ∀ u, 0 ≤ aW s x.1 u := fun u => le_max_left _ _
      have hb_nn : ∀ u, 0 ≤ bW s x.1 u := fun u => le_max_left _ _
      have ha_le : ∀ u, aW s x.1 u ≤ x.1 u := fun u => by linarith [hab_add s x.1 x.2.1.1 u, hb_nn u]
      have hb_le : ∀ u, bW s x.1 u ≤ x.1 u := fun u => by linarith [hab_add s x.1 x.2.1.1 u, ha_nn u]
      have htot : (∑ v : BaseV n r, ∑ u with fj u = v, bW s x.1 u) + (0 + ∑ u : Fin m, aW s x.1 u) = 1 := by
        have hpart := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m)))
          (t := (univ : Finset (BaseV n r))) (g := fj) (f := fun u => bW s x.1 u) (fun _ _ => mem_univ _)
        rw [hpart, zero_add, ← Finset.sum_add_distrib]
        have hsum_eq : ∑ u : Fin m, (bW s x.1 u + aW s x.1 u) = ∑ u : Fin m, x.1 u :=
          Finset.sum_congr rfl fun u _ => by rw [add_comm]; exact hab_add s x.1 x.2.1.1 u
        rw [hsum_eq, x.2.1.2]
      -- Find split index t0 : Fin m
      have hex_t0 : ∃ t0 : Fin m,
          (∀ u, 0 < aW s x.1 u → u ≤ t0) ∧ (∀ u, 0 < bW s x.1 u → t0 ≤ u) := by
        let Sa := univ.filter fun u : Fin m => 0 < aW s x.1 u
        let Sb := univ.filter fun u : Fin m => 0 < bW s x.1 u
        have hord : ∀ u ∈ Sa, ∀ v ∈ Sb, u ≤ v := by
          intro u hu v hv
          have hau : 0 < aW s x.1 u := (mem_filter.mp hu).2
          have hbv : 0 < bW s x.1 v := (mem_filter.mp hv).2
          have hcu : cumLt x.1 u < s := by
            dsimp only [aW] at hau
            have := lt_max_iff.mp hau
            rcases this with h | h
            · linarith
            · exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
          have hcv : s < cumLe x.1 v := by
            dsimp only [bW] at hbv
            have := lt_max_iff.mp hbv
            rcases this with h | h
            · linarith
            · exact lt_of_le_of_lt (le_max_right _ _) (by linarith)
          by_contra hlt; push Not at hlt
          have := cumLe_le_cumLt_of_lt x.2.1.1 hlt
          linarith
        by_cases hSa : Sa.Nonempty
        · refine ⟨Sa.max' hSa, fun u hu => Finset.le_max' Sa u (mem_filter.mpr ⟨mem_univ _, hu⟩),
            fun v hv => hord (Sa.max' hSa) (Finset.max'_mem Sa hSa) v (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hSa
          obtain ⟨u0, hu0⟩ := (hSj σ hσSj).1
          by_cases hSb : Sb.Nonempty
          · refine ⟨Sb.min' hSb, fun u hu => by
              have : u ∈ Sa := mem_filter.mpr ⟨mem_univ _, hu⟩
              rw [hSa] at this; simp at this,
              fun v hv => Finset.min'_le Sb v (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hSb
            refine ⟨u0, fun u hu => by
              have : u ∈ Sa := mem_filter.mpr ⟨mem_univ _, hu⟩
              rw [hSa] at this; simp at this,
              fun v hv => by
              have : v ∈ Sb := mem_filter.mpr ⟨mem_univ _, hv⟩
              rw [hSb] at this; simp at this⟩
      obtain ⟨t0, ht0a, ht0b⟩ := hex_t0
      let u_face := (σ.filter (· ≤ t0)).image (fun a => inr (some a)) ∪
        (σ.filter (t0 ≤ ·)).image (inl ∘ fj)
      have hu_ne : u_face.Nonempty := by
        obtain ⟨u, huσ⟩ := (hSj σ hσSj).1
        rcases le_total u t0 with h | h
        · exact ⟨inr (some u), mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨huσ, h⟩, rfl⟩)⟩
        · exact ⟨inl (fj u), mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨huσ, h⟩, rfl⟩)⟩
      refine ⟨⟨fun z => ?_, ?_⟩, u_face, ?_, fun z hz => ?_⟩
      · dsimp only; rw [if_pos hle]; cases z with
        | inl v => exact Finset.sum_nonneg fun u _ => hb_nn u
        | inr o => cases o with | none => exact le_rfl | some u => exact ha_nn u
      · dsimp only
        simp only [if_pos hle]
        rw [Fintype.sum_sum_type]
        dsimp only
        have h2 : ∑ a₂ : Option (Fin m), (match (inr a₂ : BaseV n r ⊕ Option (Fin m)) with
            | inl v => ∑ u with fj u = v, bW (2 * (t : ℝ)) x.1 u
            | inr none => 0
            | inr (some u) => aW (2 * (t : ℝ)) x.1 u) = 0 + ∑ u : Fin m, aW (2 * (t : ℝ)) x.1 u :=
          Fintype.sum_option _
        rw [h2]
        exact htot
      · simp only [coneLj, mem_filter, mem_univ, true_and]
        exact ⟨hu_ne, Or.inr ⟨σ, hσSj, Or.inr ⟨t0, Subset.rfl⟩⟩⟩
      · dsimp only at hz; rw [if_pos hle] at hz
        cases z with
        | inl v =>
          obtain ⟨u, hu, hupos⟩ := exists_pos_of_sum_pos hz
          have hfv : fj u = v := (mem_filter.mp hu).2
          have hux : 0 < x.1 u := lt_of_lt_of_le hupos (hb_le u)
          refine mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hσx u hux, ht0b u hupos⟩, ?_⟩)
          simp [hfv]
        | inr o =>
          cases o with
          | none => linarith
          | some u =>
            have hux : 0 < x.1 u := lt_of_lt_of_le hz (ha_le u)
            exact mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hσx u hux, ht0a u hz⟩, rfl⟩)
    · push Not at hle
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      let u_face : Finset (BaseV n r ⊕ Option (Fin m)) := insert (inr none) (σ.image fun a => inr (some a))
      refine ⟨⟨fun z => ?_, ?_⟩, u_face, ?_, fun z hz => ?_⟩
      · dsimp only; rw [if_neg (not_le.mpr hle)]
        cases z with
        | inl _ => exact le_rfl
        | inr o => cases o with
          | none => linarith
          | some u => exact mul_nonneg (by linarith) (x.2.1.1 u)
      · dsimp only
        simp only [if_neg (not_le.mpr hle)]
        rw [Fintype.sum_sum_type]
        have h1 : (∑ v : BaseV n r, match (inl v : BaseV n r ⊕ Option (Fin m)) with
            | inl _ => (0 : ℝ)
            | inr none => 2 * (t : ℝ) - 1
            | inr (some u) => (2 - 2 * (t : ℝ)) * x.1 u) = 0 := by simp
        have h2 : (∑ o : Option (Fin m), match (inr o : BaseV n r ⊕ Option (Fin m)) with
            | inl _ => (0 : ℝ)
            | inr none => 2 * (t : ℝ) - 1
            | inr (some u) => (2 - 2 * (t : ℝ)) * x.1 u) =
            (2 * (t : ℝ) - 1) + ∑ u : Fin m, (2 - 2 * (t : ℝ)) * x.1 u :=
          Fintype.sum_option _
        rw [h1, h2, zero_add, ← Finset.mul_sum, x.2.1.2]
        ring
      · simp only [coneLj, mem_filter, mem_univ, true_and]
        exact ⟨insert_nonempty _ _, Or.inr ⟨σ, hσSj, Or.inl Subset.rfl⟩⟩
      · dsimp only at hz; rw [if_neg (not_le.mpr hle)] at hz
        cases z with
        | inl _ => linarith
        | inr o => cases o with
          | none => exact mem_insert_self _ _
          | some u =>
            dsimp only at hz
            have hux : 0 < x.1 u := by
              by_contra hle0; push Not at hle0
              have hx0 : x.1 u = 0 := le_antisymm hle0 (x.2.1.1 u)
              rw [hx0, mul_zero] at hz; linarith
            exact mem_insert_of_mem (mem_image_of_mem _ (hσx u hux))
  refine ⟨fun p => ⟨_, hfun_mem p⟩, ?_⟩
  refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
  have hcumLt : ∀ u : Fin m, Continuous (fun p : unitInterval × ↥Rj => cumLt p.2.1 u) := fun u =>
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
  have hcumLe : ∀ u : Fin m, Continuous (fun p : unitInterval × ↥Rj => cumLe p.2.1 u) := fun u =>
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
  have ha_cont : ∀ u : Fin m, Continuous (fun p : unitInterval × ↥Rj => aW (2 * (p.1 : ℝ)) p.2.1 u) := fun u =>
    continuous_const.max (((hcumLe u).min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).sub (hcumLt u))
  have hb_cont : ∀ u : Fin m, Continuous (fun p : unitInterval × ↥Rj => bW (2 * (p.1 : ℝ)) p.2.1 u) := fun u =>
    continuous_const.max ((hcumLe u).sub ((hcumLt u).max (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))
  have hle1 : ∀ (x : ↥Rj) (u : Fin m), cumLe x.1 u ≤ 1 := fun x u => by
    unfold cumLe; rw [← x.2.1.2]
    exact Finset.sum_le_univ_sum_of_nonneg fun v => x.2.1.1 v
  have hlt1 : ∀ (x : ↥Rj) (u : Fin m), cumLt x.1 u ≤ 1 := fun x u =>
    le_trans (cumLt_le_cumLe x.2.1.1 u) (hle1 x u)
  have ha1 : ∀ (x : ↥Rj) (u : Fin m), aW 1 x.1 u = x.1 u := fun x u => by
    dsimp only [aW]
    rw [min_eq_left (hle1 x u), cumLe_eq_cumLt_add, add_sub_cancel_left, max_eq_right (x.2.1.1 u)]
  have hb1 : ∀ (x : ↥Rj) (u : Fin m), bW 1 x.1 u = 0 := fun x u => by
    dsimp only [bW]
    rw [max_eq_right (hlt1 x u), max_eq_left (by linarith [hle1 x u])]
  cases z with
  | inl v =>
    refine continuous_if_le_of_continuousOn
      (continuous_finsetSum _ fun u _ => hb_cont u).continuousOn
      continuous_const.continuousOn
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have h2 : 2 * (p.1 : ℝ) = 1 := by linarith
    simp only [h2, hb1, Finset.sum_const_zero]
  | inr o =>
    cases o with
    | none =>
      refine continuous_if_le_of_continuousOn
        continuous_const.continuousOn
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).continuousOn
        (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => by linarith
    | some u =>
      dsimp only
      have hB_cont : Continuous (fun a : unitInterval × ↥Rj => (2 - 2 * (a.1 : ℝ)) * a.2.1 u) :=
        ((continuous_const (y := (2 : ℝ))).sub ((continuous_const (y := (2 : ℝ))).mul
          (continuous_subtype_val.comp continuous_fst))).mul
          ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd))
      refine continuous_if_le_of_continuousOn
        (ha_cont u).continuousOn hB_cont.continuousOn
        (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
      have h2 : 2 * (p.1 : ℝ) = 1 := by linarith
      rw [h2, ha1]; ring

private lemma nullHomotopyJ_zero {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r)
    (hSj : ∀ σ ∈ Sj, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sj) ∧ σ.image fj ∈ wedgeW n r)
    (x : ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sj, ∀ u, 0 < x u → u ∈ σ}) :
    nullHomotopyJ Sj fj hSj (0, x) = inclW Sj fj (mapToW Sj fj hSj x) := by
  apply Subtype.ext; funext z
  dsimp only [nullHomotopyJ, inclW, mapToW, ContinuousMap.coe_mk]
  rw [if_pos (by norm_num)]
  have hcum0 : ∀ u : Fin m, 0 ≤ cumLt x.1 u := fun u => Finset.sum_nonneg fun v _ => x.2.1.1 v
  have hcum0' : ∀ u : Fin m, 0 ≤ cumLe x.1 u := fun u => Finset.sum_nonneg fun v _ => x.2.1.1 v
  cases z with
  | inl v =>
    dsimp only
    refine Finset.sum_congr rfl fun u _ => ?_
    have h0 : 2 * (0 : unitInterval).1 = 0 := by simp
    rw [h0, max_eq_left (hcum0 u), cumLe_eq_cumLt_add, add_sub_cancel_left, max_eq_right (x.2.1.1 u)]
  | inr o => cases o with
    | none => rfl
    | some u =>
      dsimp only
      have h0 : 2 * (0 : unitInterval).1 = 0 := by simp
      rw [h0, min_eq_right (hcum0' u), max_eq_left (by linarith [hcum0 u])]

private lemma nullHomotopyJ_one {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r)
    (hSj : ∀ σ ∈ Sj, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sj) ∧ σ.image fj ∈ wedgeW n r)
    (x : ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sj, ∀ u, 0 < x u → u ∈ σ}) :
    (nullHomotopyJ Sj fj hSj (1, x)).1 = fun | inr none => 1 | _ => 0 := by
  funext z
  dsimp only [nullHomotopyJ, ContinuousMap.coe_mk]
  rw [if_neg (by norm_num)]
  cases z with
  | inl _ => rfl
  | inr o => cases o with
    | none => norm_num
    | some u => simp

/-! ### Part 4: Disk-sweep handle-slide homotopy H : I × B → |Lj| and endpoint pinch-sum g' -/

private noncomputable def pinchSumW {n r : ℕ} (gk gjb : C(↥(simpB n), ↥(realW n r)))
    (γ : C(unitInterval, ↥(realW n r)))
    (hγ0 : γ 0 = gk ⟨bStar n, bStar_mem n⟩)
    (hγ1 : γ 1 = gjb ⟨bStar n, bStar_mem n⟩) :
    C(↥(simpB n), ↥(realW n r)) := by
  let fC : ↥(simpB n) → ↥(realW n r) := fun x => gk (q1Map n x)
  let fF : ↥(simpB n) → ↥(realW n r) := fun x =>
    if h : radU n x.1 ≤ 1 / 2 then
      γ ⟨2 * radU n x.1, by linarith [radU_nonneg x.2.1], by linarith⟩
    else
      gjb (q2Map n ⟨fun a => 2 * x.1 a - bStar n a,
        innerScale_mem x.2 (none_eq_zero_of_radU_pos x.2 (by linarith)) (le_of_not_ge h)⟩)
  have hfF_cont : ContinuousOn fF {x : ↥(simpB n) | x.1 none = 0} := by
    let g1 : ↥(simpB n) → ↥(realW n r) := fun x =>
      γ ⟨min 1 (2 * radU n x.1), le_min zero_le_one (by linarith [radU_nonneg x.2.1]), min_le_left _ _⟩
    let g2 : ↥(simpB n) → ↥(realW n r) := fun x =>
      if h : x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1 then
        gjb (q2Map n ⟨fun a => 2 * x.1 a - bStar n a, innerScale_mem x.2 h.1 h.2⟩)
      else gjb ⟨bStar n, bStar_mem n⟩
    have hg1_cont : Continuous g1 :=
      γ.continuous.comp (Continuous.subtype_mk
        (continuous_const.min (continuous_const.mul ((continuous_radU n).comp continuous_subtype_val))) _)
    have hg2_contOn : ContinuousOn g2 {x : ↥(simpB n) | x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1} := by
      let S := {x : ↥(simpB n) | x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1}
      have hinner : Continuous (fun x : ↥S =>
          (⟨fun a => 2 * x.1.1 a - bStar n a, innerScale_mem x.1.2 x.2.1 x.2.2⟩ : ↥(simpB n))) :=
        Continuous.subtype_mk (continuous_pi fun a =>
          (continuous_const.mul ((continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val))).sub
            continuous_const) _
      have hcomp : Continuous (fun x : ↥S => gjb (q2Map n ⟨fun a => 2 * x.1.1 a - bStar n a,
          innerScale_mem x.1.2 x.2.1 x.2.2⟩)) :=
        gjb.continuous.comp ((q2Map n).continuous.comp hinner)
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : S.domRestrict g2 = fun x : ↥S => gjb (q2Map n ⟨fun a => 2 * x.1.1 a - bStar n a,
          innerScale_mem x.1.2 x.2.1 x.2.2⟩) := by
        funext x; change g2 x.1 = _; dsimp only [g2]
        have hx2 : x.1.1 none = 0 ∧ 1 / 2 ≤ radU n x.1.1 := x.2
        rw [dif_pos hx2]
      exact hres ▸ hcomp
    have hS1 : IsClosed {x : ↥(simpB n) | x.1 none = 0 ∧ radU n x.1 ≤ 1 / 2} :=
      (isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const).inter
        (isClosed_le ((continuous_radU n).comp continuous_subtype_val) continuous_const)
    have hS2 : IsClosed {x : ↥(simpB n) | x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1} :=
      (isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const).inter
        (isClosed_le continuous_const ((continuous_radU n).comp continuous_subtype_val))
    have hunion : {x : ↥(simpB n) | x.1 none = 0} =
        {x : ↥(simpB n) | x.1 none = 0 ∧ radU n x.1 ≤ 1 / 2} ∪
        {x : ↥(simpB n) | x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1} := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro hx; rcases le_total (radU n x.1) (1 / 2) with h | h <;> tauto
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2
    · refine hg1_cont.continuousOn.congr fun x hx => ?_
      dsimp only [fF, g1]; rw [dif_pos hx.2]
      congr 1; apply Subtype.ext; dsimp; exact (min_eq_right (by linarith [hx.2])).symm
    · refine hg2_contOn.congr fun x hx => ?_
      have hx' : x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1 := hx
      dsimp only [fF, g2]; rw [dif_pos hx']
      by_cases hle : radU n x.1 ≤ 1 / 2
      · rw [dif_pos hle]
        have hu : radU n x.1 = 1 / 2 := le_antisymm hle hx'.2
        have h1 : (⟨2 * radU n x.1, by linarith [radU_nonneg x.2.1], by linarith⟩ : unitInterval) = 1 :=
          Subtype.ext (by dsimp; rw [hu]; norm_num)
        rw [h1, hγ1]
        congr 1; apply Subtype.ext
        dsimp only [q2Map, ContinuousMap.coe_mk]
        exact (q2Fun_of_radU_zero (by rw [radU_innerScale, hu]; norm_num)).symm
      · rw [dif_neg hle]
  let C1 := {x : ↥(simpB n) | radU n x.1 = 0}
  let C2 := {x : ↥(simpB n) | x.1 none = 0}
  have hC1 : IsClosed C1 := isClosed_eq ((continuous_radU n).comp continuous_subtype_val) continuous_const
  have hC2 : IsClosed C2 := isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const
  have hcov : C1 ∪ C2 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, C1, C2]
    by_cases hp : 0 < x.1 none
    · exact Or.inl (radU_eq_zero_of_pos_none x.2 hp)
    · exact Or.inr (le_antisymm (not_lt.mp hp) (x.2.1.1 none))
  let fn : ↥(simpB n) → ↥(realW n r) := fun x => if radU n x.1 = 0 then fC x else fF x
  have hcont : Continuous fn := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
    · refine (gk.continuous.comp (q1Map n).continuous).continuousOn.congr fun x hx => ?_
      have hx' : radU n x.1 = 0 := hx
      dsimp only [fn, fC]; rw [if_pos hx']; rfl
    · refine hfF_cont.congr fun x hx => ?_
      dsimp only [fn]
      by_cases hu : radU n x.1 = 0
      · rw [if_pos hu]
        dsimp only [fC, fF]
        rw [dif_pos (by linarith)]
        have hq : q1Map n x = ⟨bStar n, bStar_mem n⟩ := Subtype.ext (q1Fun_of_none_zero hx)
        have h0 : (⟨2 * radU n x.1, by linarith [radU_nonneg x.2.1], by linarith⟩ : unitInterval) = 0 :=
          Subtype.ext (by dsimp; rw [hu]; norm_num)
        rw [hq, h0, hγ0]
      · rw [if_neg hu]
  exact ⟨fn, hcont⟩

private noncomputable def handleSlideH {n r m : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r)
    (hSj : ∀ σ ∈ Sj, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sj) ∧ σ.image fj ∈ wedgeW n r)
    (gk : C(↥(simpB n), ↥(realW n r)))
    (gjb : C(↥(simpB n), ↥(realW n r)))
    (M : C(unitInterval × ↥(simpB n), ↥(realLj Sj fj)))
    (hM0 : ∀ y, M (0, y) = inclW Sj fj (gjb y))
    (hM1 : ∀ y, (M (1, y)).1 = fun | inr none => 1 | _ => 0)
    (γ : C(unitInterval, ↥(realW n r)))
    (hγ0 : γ 0 = gk ⟨bStar n, bStar_mem n⟩)
    (hγ1 : γ 1 = gjb ⟨bStar n, bStar_mem n⟩) :
    C(unitInterval × ↥(simpB n), ↥(realLj Sj fj)) := by
  let bS : ↥(simpB n) := ⟨bStar n, bStar_mem n⟩
  -- Stage 1: t ∈ [0, 1/3]
  let stage1 : unitInterval × ↥(simpB n) → ↥(realLj Sj fj) := fun p =>
    inclW Sj fj (gk ⟨phi1Fun n (min 1 (3 * (p.1 : ℝ))) p.2.1,
      phi1Fun_mem (le_min zero_le_one (by linarith [p.1.2.1])) (min_le_left _ _) p.2.2⟩)
  have hstage1_cont : Continuous stage1 := by
    have h1 : Continuous (fun p : unitInterval × ↥(simpB n) =>
        ((⟨min 1 (3 * (p.1 : ℝ)), le_min zero_le_one (by linarith [p.1.2.1]), min_le_left _ _⟩ : unitInterval), p.2)) :=
      (Continuous.subtype_mk (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) _).prodMk continuous_snd
    exact (inclW Sj fj).continuous.comp (gk.continuous.comp ((continuous_phi1 n).comp h1))
  -- Stage 2: t ∈ [1/3, 2/3], s = clamp(3t - 1)
  let s2 (t : unitInterval) : unitInterval :=
    ⟨min 1 (max 0 (3 * (t : ℝ) - 1)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hs2_cont : Continuous s2 :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.max
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _
  let stage2 : unitInterval × ↥(simpB n) → ↥(realLj Sj fj) := fun p =>
    if radU n p.2.1 = 0 then inclW Sj fj (gk (q1Map n p.2))
    else inclW Sj fj (γ ⟨min 1 (2 * radU n p.2.1) * (s2 p.1 : ℝ),
      mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg p.2.2.1])) (s2 p.1).2.1,
      mul_le_one₀ (min_le_left _ _) (s2 p.1).2.1 (s2 p.1).2.2⟩)
  have hstage2_cont : Continuous stage2 := by
    let C1 := {p : unitInterval × ↥(simpB n) | radU n p.2.1 = 0}
    let C2 := {p : unitInterval × ↥(simpB n) | p.2.1 none = 0}
    have hC1 : IsClosed C1 := isClosed_eq ((continuous_radU n).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hC2 : IsClosed C2 := isClosed_eq ((continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hcov : C1 ∪ C2 = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, C1, C2]
      by_cases hp : 0 < p.2.1 none
      · exact Or.inl (radU_eq_zero_of_pos_none p.2.2 hp)
      · exact Or.inr (le_antisymm (not_lt.mp hp) (p.2.2.1.1 none))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
    · refine ((inclW Sj fj).continuous.comp (gk.continuous.comp ((q1Map n).continuous.comp continuous_snd))).continuousOn.congr fun p hp => ?_
      have hp' : radU n p.2.1 = 0 := hp
      dsimp only [stage2]; rw [if_pos hp']; rfl
    · have hcont2 : Continuous (fun p : unitInterval × ↥(simpB n) =>
          inclW Sj fj (γ ⟨min 1 (2 * radU n p.2.1) * (s2 p.1 : ℝ),
            mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg p.2.2.1])) (s2 p.1).2.1,
            mul_le_one₀ (min_le_left _ _) (s2 p.1).2.1 (s2 p.1).2.2⟩)) :=
        (inclW Sj fj).continuous.comp (γ.continuous.comp (Continuous.subtype_mk
          ((continuous_const.min (continuous_const.mul ((continuous_radU n).comp (continuous_subtype_val.comp continuous_snd)))).mul
            (continuous_subtype_val.comp (hs2_cont.comp continuous_fst))) _))
      refine hcont2.continuousOn.congr fun p hp => ?_
      dsimp only [stage2]
      by_cases hu : radU n p.2.1 = 0
      · rw [if_pos hu]
        have hq : q1Map n p.2 = bS := Subtype.ext (q1Fun_of_none_zero hp)
        have h0 : (⟨min 1 (2 * radU n p.2.1) * (s2 p.1 : ℝ),
            mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg p.2.2.1])) (s2 p.1).2.1,
            mul_le_one₀ (min_le_left _ _) (s2 p.1).2.1 (s2 p.1).2.2⟩ : unitInterval) = 0 :=
          Subtype.ext (by dsimp; rw [hu]; simp)
        rw [hq, h0, hγ0]
      · rw [if_neg hu]
  -- Stage 3: t ∈ [2/3, 1], s = clamp(3t - 2)
  let s3 (t : unitInterval) : unitInterval :=
    ⟨min 1 (max 0 (3 * (t : ℝ) - 2)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hs3_cont : Continuous s3 :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.max
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _
  -- Inner disk sweep on D_inner = {p | p.2.1 none = 0 ∧ 1/2 ≤ radU n p.2.1}
  let D_inner := {p : unitInterval × ↥(simpB n) | p.2.1 none = 0 ∧ 1 / 2 ≤ radU n p.2.1}
  have hD_inner : IsClosed D_inner :=
    (isClosed_eq ((continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
      (isClosed_le continuous_const ((continuous_radU n).comp (continuous_subtype_val.comp continuous_snd)))
  let innerSweep : ↥D_inner → ↥(realLj Sj fj) := fun q =>
    let s := (s3 q.1.1 : ℝ)
    let x' : ↥(simpB n) := ⟨fun a => 2 * q.1.2.1 a - bStar n a, innerScale_mem q.1.2.2 q.2.1 q.2.2⟩
    let u' := radU n x'.1
    if hs : s ≤ 1 / 2 then
      M (⟨min 1 (2 * u') * (2 * s),
        mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg x'.2.1])) (by linarith [(s3 q.1.1).2.1]),
        mul_le_one₀ (min_le_left _ _) (by linarith [(s3 q.1.1).2.1]) (by linarith)⟩, bS)
    else
      let lam := 2 * s - 1
      if hu' : u' ≤ (1 - lam) / 2 then
        M (⟨2 * u', by linarith [radU_nonneg x'.2.1], by linarith [(s3 q.1.1).2.2]⟩, bS)
      else
        let x'' : ↥(simpB n) := ⟨fun a => (2 / (1 + lam)) * x'.1 a - ((1 - lam) / (1 + lam)) * bStar n a,
          sweepScale_mem x'.2 (by simp [x', bStar, q.2.1]) (by linarith) (by linarith [(s3 q.1.1).2.2]) (le_of_not_ge hu')⟩
        M (⟨1 - lam, by linarith [(s3 q.1.1).2.2], by linarith⟩, q2Map n x'')
  have hinner_cont : Continuous innerSweep := by
    let x'f : ↥D_inner → ↥(simpB n) := fun q =>
      ⟨fun a => 2 * q.1.2.1 a - bStar n a, innerScale_mem q.1.2.2 q.2.1 q.2.2⟩
    have hx'f_cont : Continuous x'f :=
      Continuous.subtype_mk (continuous_pi fun a =>
        (continuous_const.mul ((continuous_apply a).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).sub
          continuous_const) _
    let u'f : ↥D_inner → ℝ := fun q => radU n (x'f q).1
    have hu'f_cont : Continuous u'f := (continuous_radU n).comp (continuous_subtype_val.comp hx'f_cont)
    let sf : ↥D_inner → ℝ := fun q => (s3 q.1.1 : ℝ)
    have hsf_cont : Continuous sf := continuous_subtype_val.comp (hs3_cont.comp (continuous_fst.comp continuous_subtype_val))
    let A1 := {q : ↥D_inner | sf q ≤ 1 / 2}
    let A2 := {q : ↥D_inner | 1 / 2 ≤ sf q ∧ u'f q ≤ (1 - (2 * sf q - 1)) / 2}
    let A3 := {q : ↥D_inner | 1 / 2 ≤ sf q ∧ (1 - (2 * sf q - 1)) / 2 ≤ u'f q}
    have hA1 : IsClosed A1 := isClosed_le hsf_cont continuous_const
    have hA2 : IsClosed A2 := (isClosed_le continuous_const hsf_cont).inter
      (isClosed_le hu'f_cont ((continuous_const.sub ((continuous_const.mul hsf_cont).sub continuous_const)).div_const 2))
    have hA3 : IsClosed A3 := (isClosed_le continuous_const hsf_cont).inter
      (isClosed_le ((continuous_const.sub ((continuous_const.mul hsf_cont).sub continuous_const)).div_const 2) hu'f_cont)
    have hcovA : A1 ∪ (A2 ∪ A3) = Set.univ := by
      ext q; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, A1, A2, A3]
      rcases le_total (sf q) (1 / 2) with h | h
      · exact Or.inl h
      · rcases le_total (u'f q) ((1 - (2 * sf q - 1)) / 2) with hu | hu
        · exact Or.inr (Or.inl ⟨h, hu⟩)
        · exact Or.inr (Or.inr ⟨h, hu⟩)
    rw [← continuousOn_univ, ← hcovA]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA1 (hA2.union hA3)
    · have hc1 : Continuous (fun q : ↥D_inner =>
          M (⟨min 1 (min 1 (2 * u'f q) * (2 * sf q)),
            le_min zero_le_one (mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg (x'f q).2.1])) (by linarith [(s3 q.1.1).2.1])),
            min_le_left _ _⟩, bS)) :=
        M.continuous.comp ((Continuous.subtype_mk
          (continuous_const.min ((continuous_const.min (continuous_const.mul hu'f_cont)).mul
            (continuous_const.mul hsf_cont))) _).prodMk continuous_const)
      refine hc1.continuousOn.congr fun q hq => ?_
      have hq' : sf q ≤ 1 / 2 := hq
      dsimp only [innerSweep]; rw [dif_pos hq']
      refine congrArg M (Prod.ext (Subtype.ext ?_) rfl)
      dsimp
      have hle1 : min 1 (2 * u'f q) * (2 * sf q) ≤ 1 :=
        mul_le_one₀ (min_le_left _ _) (by linarith [(s3 q.1.1).2.1]) (by linarith)
      exact (min_eq_right hle1).symm
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hA2 hA3
      · have hc2 : Continuous (fun q : ↥D_inner =>
            M (⟨min 1 (2 * u'f q), le_min zero_le_one (by linarith [radU_nonneg (x'f q).2.1]), min_le_left _ _⟩, bS)) :=
          M.continuous.comp ((Continuous.subtype_mk
            (continuous_const.min (continuous_const.mul hu'f_cont)) _).prodMk continuous_const)
        refine hc2.continuousOn.congr fun q hq => ?_
        have hq' : 1 / 2 ≤ sf q ∧ u'f q ≤ (1 - (2 * sf q - 1)) / 2 := hq
        dsimp only [innerSweep]
        have hle1 : 2 * u'f q ≤ 1 := by linarith [hq'.1, hq'.2]
        by_cases hs : sf q ≤ 1 / 2
        · rw [dif_pos hs]
          have hseq : sf q = 1 / 2 := le_antisymm hs hq'.1
          refine congrArg M (Prod.ext (Subtype.ext ?_) rfl)
          dsimp
          change min 1 (2 * u'f q) * (2 * sf q) = min 1 (2 * u'f q)
          rw [hseq]; ring
        · rw [dif_neg hs, dif_pos hq'.2]
          refine congrArg M (Prod.ext (Subtype.ext ?_) rfl)
          dsimp
          exact (min_eq_right hle1).symm
      · have hc3 : ContinuousOn (fun q : ↥D_inner =>
            if h : 1 / 2 ≤ sf q ∧ (1 - (2 * sf q - 1)) / 2 ≤ u'f q then
              let lam := 2 * sf q - 1
              let x'' : ↥(simpB n) := ⟨fun a => (2 / (1 + lam)) * (x'f q).1 a - ((1 - lam) / (1 + lam)) * bStar n a,
                sweepScale_mem (x'f q).2 (by simp [x'f, bStar, q.2.1]) (by linarith [h.1]) (by linarith [(s3 q.1.1).2.2]) h.2⟩
              M (⟨1 - lam, by linarith [(s3 q.1.1).2.2], by linarith [h.1]⟩, q2Map n x'')
            else M (0, bS)) A3 := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h1l : ∀ q : ↥A3, 1 + (2 * sf q.1 - 1) ≠ 0 := fun q => by linarith [q.2.1]
          have hx'' : Continuous (fun q : ↥A3 =>
              (⟨fun a => (2 / (1 + (2 * sf q.1 - 1))) * (x'f q.1).1 a -
                ((1 - (2 * sf q.1 - 1)) / (1 + (2 * sf q.1 - 1))) * bStar n a,
                sweepScale_mem (x'f q.1).2 (by simp [x'f, bStar, q.1.2.1])
                  (by linarith [q.2.1]) (by linarith [(s3 q.1.1.1).2.2]) q.2.2⟩ : ↥(simpB n))) := by
            refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
            have hsf' : Continuous (fun q : ↥A3 => sf q.1) := hsf_cont.comp continuous_subtype_val
            have hden : Continuous (fun q : ↥A3 => 1 + (2 * sf q.1 - 1)) :=
              continuous_const.add ((continuous_const.mul hsf').sub continuous_const)
            refine Continuous.sub ?_ ?_
            · exact (continuous_const.div hden h1l).mul
                ((continuous_apply a).comp (continuous_subtype_val.comp (hx'f_cont.comp continuous_subtype_val)))
            · exact ((continuous_const.sub ((continuous_const.mul hsf').sub continuous_const)).div hden h1l).mul
                continuous_const
          have htau : Continuous (fun q : ↥A3 =>
              (⟨1 - (2 * sf q.1 - 1), by linarith [(s3 q.1.1.1).2.2], by linarith [q.2.1]⟩ : unitInterval)) :=
            Continuous.subtype_mk (continuous_const.sub ((continuous_const.mul (hsf_cont.comp continuous_subtype_val)).sub continuous_const)) _
          have hcomp : Continuous (fun q : ↥A3 =>
              M (⟨1 - (2 * sf q.1 - 1), by linarith [(s3 q.1.1.1).2.2], by linarith [q.2.1]⟩,
                q2Map n ⟨fun a => (2 / (1 + (2 * sf q.1 - 1))) * (x'f q.1).1 a -
                  ((1 - (2 * sf q.1 - 1)) / (1 + (2 * sf q.1 - 1))) * bStar n a,
                  sweepScale_mem (x'f q.1).2 (by simp [x'f, bStar, q.1.2.1])
                    (by linarith [q.2.1]) (by linarith [(s3 q.1.1.1).2.2]) q.2.2⟩)) :=
            M.continuous.comp (htau.prodMk ((q2Map n).continuous.comp hx''))
          have hres : A3.domRestrict (fun q : ↥D_inner =>
              if h : 1 / 2 ≤ sf q ∧ (1 - (2 * sf q - 1)) / 2 ≤ u'f q then
                let lam := 2 * sf q - 1
                let x'' : ↥(simpB n) := ⟨fun a => (2 / (1 + lam)) * (x'f q).1 a - ((1 - lam) / (1 + lam)) * bStar n a,
                  sweepScale_mem (x'f q).2 (by simp [x'f, bStar, q.2.1]) (by linarith [h.1]) (by linarith [(s3 q.1.1).2.2]) h.2⟩
                M (⟨1 - lam, by linarith [(s3 q.1.1).2.2], by linarith [h.1]⟩, q2Map n x'')
              else M (0, bS)) = fun q : ↥A3 =>
              M (⟨1 - (2 * sf q.1 - 1), by linarith [(s3 q.1.1.1).2.2], by linarith [q.2.1]⟩,
                q2Map n ⟨fun a => (2 / (1 + (2 * sf q.1 - 1))) * (x'f q.1).1 a -
                  ((1 - (2 * sf q.1 - 1)) / (1 + (2 * sf q.1 - 1))) * bStar n a,
                  sweepScale_mem (x'f q.1).2 (by simp [x'f, bStar, q.1.2.1])
                    (by linarith [q.2.1]) (by linarith [(s3 q.1.1.1).2.2]) q.2.2⟩) := by
            funext q; change (if h : _ then _ else _) = _
            have hq2 : 1 / 2 ≤ sf q.1 ∧ (1 - (2 * sf q.1 - 1)) / 2 ≤ u'f q.1 := q.2
            rw [dif_pos hq2]
          exact hres ▸ hcomp
        refine hc3.congr fun q hq => ?_
        have hq' : 1 / 2 ≤ sf q ∧ (1 - (2 * sf q - 1)) / 2 ≤ u'f q := hq
        dsimp only [innerSweep]; rw [dif_pos hq']
        by_cases hs : sf q ≤ 1 / 2
        · rw [dif_pos hs]
          have hseq : sf q = 1 / 2 := le_antisymm hs hq.1
          have hu'ge : 1 / 2 ≤ u'f q := by linarith [hq.2, hseq]
          have ht1 : (⟨min 1 (2 * u'f q) * (2 * sf q),
              mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg (x'f q).2.1])) (by linarith [(s3 q.1.1).2.1]),
              mul_le_one₀ (min_le_left _ _) (by linarith [(s3 q.1.1).2.1]) (by linarith)⟩ : unitInterval) = 1 :=
            Subtype.ext (by dsimp; change min 1 (2 * u'f q) * (2 * sf q) = 1; rw [hseq, min_eq_left (by linarith)]; norm_num)
          have ht2 : (⟨1 - (2 * sf q - 1), by linarith [(s3 q.1.1).2.2], by linarith [hq.1]⟩ : unitInterval) = 1 :=
            Subtype.ext (by dsimp; rw [hseq]; norm_num)
          rw [ht1, ht2]
          apply Subtype.ext; rw [hM1, hM1]
        · rw [dif_neg hs]
          by_cases hu' : u'f q ≤ (1 - (2 * sf q - 1)) / 2
          · rw [dif_pos hu']
            have hueq : u'f q = (1 - (2 * sf q - 1)) / 2 := le_antisymm hu' hq.2
            have ht_eq : (⟨2 * u'f q, by linarith [radU_nonneg (x'f q).2.1], by linarith [(s3 q.1.1).2.2]⟩ : unitInterval) =
                ⟨1 - (2 * sf q - 1), by linarith [(s3 q.1.1).2.2], by linarith [hq.1]⟩ :=
              Subtype.ext (by dsimp; linarith)
            have hq2_eq : q2Map n ⟨fun a => (2 / (1 + (2 * sf q - 1))) * (x'f q).1 a -
                ((1 - (2 * sf q - 1)) / (1 + (2 * sf q - 1))) * bStar n a,
                sweepScale_mem (x'f q).2 (by simp [x'f, bStar, q.2.1])
                  (by linarith [hq.1]) (by linarith [(s3 q.1.1).2.2]) hq.2⟩ = bS := by
              apply Subtype.ext; dsimp only [q2Map, ContinuousMap.coe_mk, bS]
              refine q2Fun_of_radU_zero ?_
              rw [radU_sweepScale (x'f q).1 (by linarith [hq.1])]
              change (2 * u'f q - (1 - (2 * sf q - 1))) / (1 + (2 * sf q - 1)) = 0
              rw [hueq]; ring
            rw [ht_eq, hq2_eq]
          · rw [dif_neg hu']
  -- Combine Stage 3 on all of I × B
  let stage3 : unitInterval × ↥(simpB n) → ↥(realLj Sj fj) := fun p =>
    if radU n p.2.1 = 0 then inclW Sj fj (gk (q1Map n p.2))
    else if h : p.2.1 none = 0 ∧ 1 / 2 ≤ radU n p.2.1 then innerSweep ⟨p, h⟩
    else inclW Sj fj (γ ⟨min 1 (2 * radU n p.2.1),
      le_min zero_le_one (by linarith [radU_nonneg p.2.2.1]), min_le_left _ _⟩)
  have hstage3_cont : Continuous stage3 := by
    let B1 := {p : unitInterval × ↥(simpB n) | radU n p.2.1 = 0}
    let B2 := {p : unitInterval × ↥(simpB n) | p.2.1 none = 0 ∧ radU n p.2.1 ≤ 1 / 2}
    have hB1 : IsClosed B1 := isClosed_eq ((continuous_radU n).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hB2 : IsClosed B2 := (isClosed_eq ((continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
      (isClosed_le ((continuous_radU n).comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
    have hcovB : B1 ∪ (B2 ∪ D_inner) = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, B1, B2, D_inner]
      by_cases hp : 0 < p.2.1 none
      · exact Or.inl (radU_eq_zero_of_pos_none p.2.2 hp)
      · have hx0 : p.2.1 none = 0 := le_antisymm (not_lt.mp hp) (p.2.2.1.1 none)
        rcases le_total (radU n p.2.1) (1 / 2) with hu | hu
        · exact Or.inr (Or.inl ⟨hx0, hu⟩)
        · exact Or.inr (Or.inr ⟨hx0, hu⟩)
    rw [← continuousOn_univ, ← hcovB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB1 (hB2.union hD_inner)
    · refine ((inclW Sj fj).continuous.comp (gk.continuous.comp ((q1Map n).continuous.comp continuous_snd))).continuousOn.congr fun p hp => ?_
      have hp' : radU n p.2.1 = 0 := hp
      dsimp only [stage3]; rw [if_pos hp']; rfl
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hB2 hD_inner
      · have hcB2 : Continuous (fun p : unitInterval × ↥(simpB n) =>
            inclW Sj fj (γ ⟨min 1 (2 * radU n p.2.1),
              le_min zero_le_one (by linarith [radU_nonneg p.2.2.1]), min_le_left _ _⟩)) :=
          (inclW Sj fj).continuous.comp (γ.continuous.comp (Continuous.subtype_mk
            (continuous_const.min (continuous_const.mul ((continuous_radU n).comp (continuous_subtype_val.comp continuous_snd)))) _))
        refine hcB2.continuousOn.congr fun p hp => ?_
        dsimp only [stage3]
        by_cases hu0 : radU n p.2.1 = 0
        · rw [if_pos hu0]
          have hq : q1Map n p.2 = bS := Subtype.ext (q1Fun_of_none_zero hp.1)
          have h0 : (⟨min 1 (2 * radU n p.2.1),
              le_min zero_le_one (by linarith [radU_nonneg p.2.2.1]), min_le_left _ _⟩ : unitInterval) = 0 :=
            Subtype.ext (by dsimp; rw [hu0]; norm_num)
          rw [hq, h0, hγ0]
        · rw [if_neg hu0]
          by_cases hd : p.2.1 none = 0 ∧ 1 / 2 ≤ radU n p.2.1
          · rw [dif_pos hd]
            have hueq : radU n p.2.1 = 1 / 2 := le_antisymm hp.2 hd.2
            have hu'0 : radU n (fun a => 2 * p.2.1 a - bStar n a) = 0 := by rw [radU_innerScale, hueq]; norm_num
            have h1 : (⟨min 1 (2 * radU n p.2.1),
                le_min zero_le_one (by linarith [radU_nonneg p.2.2.1]), min_le_left _ _⟩ : unitInterval) = 1 :=
              Subtype.ext (by dsimp; rw [hueq]; norm_num)
            rw [h1, hγ1, ← hM0 bS]
            dsimp only [innerSweep]
            by_cases hs : (s3 p.1 : ℝ) ≤ 1 / 2
            · rw [dif_pos hs]; refine congrArg M (Prod.ext (Subtype.ext ?_) rfl); dsimp; rw [hu'0]; simp
            · rw [dif_neg hs, dif_pos (by rw [hu'0]; linarith [(s3 p.1).2.2])]
              refine congrArg M (Prod.ext (Subtype.ext ?_) rfl); dsimp; rw [hu'0]; simp
          · rw [dif_neg hd]
      · rw [continuousOn_iff_continuous_domRestrict]
        have hres : D_inner.domRestrict stage3 = innerSweep := by
          funext q
          change stage3 q.1 = innerSweep q
          dsimp only [stage3]
          have hq2 : q.1.2.1 none = 0 ∧ 1 / 2 ≤ radU n q.1.2.1 := q.2
          have hu_ne : radU n q.1.2.1 ≠ 0 := by linarith [hq2.2]
          rw [if_neg hu_ne, dif_pos hq2]
        exact hres ▸ hinner_cont
  -- Glue Stage 1, Stage 2, Stage 3
  let fn : unitInterval × ↥(simpB n) → ↥(realLj Sj fj) := fun p =>
    if (p.1 : ℝ) ≤ 1 / 3 then stage1 p
    else if (p.1 : ℝ) ≤ 2 / 3 then stage2 p
    else stage3 p
  have h12 : ∀ p : unitInterval × ↥(simpB n), (p.1 : ℝ) = 1 / 3 → stage1 p = stage2 p := by
    intro p hp
    have h3 : min 1 (3 * (p.1 : ℝ)) = 1 := by rw [hp]; norm_num
    have hs2_0 : s2 p.1 = 0 := Subtype.ext (by dsimp [s2]; rw [hp]; norm_num)
    dsimp only [stage1, stage2]
    by_cases hu : radU n p.2.1 = 0
    · rw [if_pos hu]; congr 2; apply Subtype.ext; dsimp [q1Map]; rw [h3, q1Fun_eq_phi1]
    · rw [if_neg hu]
      have hxn : p.2.1 none = 0 := none_eq_zero_of_radU_pos p.2.2 (lt_of_le_of_ne (radU_nonneg p.2.2.1) (Ne.symm hu))
      have hq : (⟨phi1Fun n (min 1 (3 * (p.1 : ℝ))) p.2.1,
          phi1Fun_mem (le_min zero_le_one (by linarith [p.1.2.1])) (min_le_left _ _) p.2.2⟩ : ↥(simpB n)) = bS := by
        apply Subtype.ext; dsimp only [bS]; rw [h3, ← q1Fun_eq_phi1]; exact q1Fun_of_none_zero hxn
      have h0 : (⟨min 1 (2 * radU n p.2.1) * (s2 p.1 : ℝ),
          mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg p.2.2.1])) (s2 p.1).2.1,
          mul_le_one₀ (min_le_left _ _) (s2 p.1).2.1 (s2 p.1).2.2⟩ : unitInterval) = 0 :=
        Subtype.ext (by dsimp; rw [hs2_0]; simp)
      rw [hq, h0, hγ0]
  have h23 : ∀ p : unitInterval × ↥(simpB n), (p.1 : ℝ) = 2 / 3 → stage2 p = stage3 p := by
    intro p hp
    have hs2_1 : s2 p.1 = 1 := Subtype.ext (by dsimp [s2]; rw [hp]; norm_num)
    have hs3_0 : s3 p.1 = 0 := Subtype.ext (by dsimp [s3]; rw [hp]; norm_num)
    dsimp only [stage2, stage3]
    by_cases hu : radU n p.2.1 = 0
    · rw [if_pos hu, if_pos hu]
    · rw [if_neg hu, if_neg hu]
      by_cases hd : p.2.1 none = 0 ∧ 1 / 2 ≤ radU n p.2.1
      · rw [dif_pos hd]
        have h1 : (⟨min 1 (2 * radU n p.2.1) * (s2 p.1 : ℝ),
            mul_nonneg (le_min zero_le_one (by linarith [radU_nonneg p.2.2.1])) (s2 p.1).2.1,
            mul_le_one₀ (min_le_left _ _) (s2 p.1).2.1 (s2 p.1).2.2⟩ : unitInterval) = 1 :=
          Subtype.ext (by dsimp; rw [hs2_1, min_eq_left (by linarith [hd.2])]; norm_num)
        rw [h1, hγ1, ← hM0 bS]
        dsimp only [innerSweep]
        rw [dif_pos (by rw [hs3_0]; norm_num)]
        refine congrArg M (Prod.ext (Subtype.ext ?_) rfl)
        dsimp; rw [hs3_0]; simp
      · rw [dif_neg hd]
        congr 2; apply Subtype.ext; dsimp; rw [hs2_1]; simp
  have hcont : Continuous fn := by
    have h23_cont : Continuous (fun p : unitInterval × ↥(simpB n) => if (p.1 : ℝ) ≤ 2 / 3 then stage2 p else stage3 p) :=
      continuous_if_le_of_continuousOn hstage2_cont.continuousOn hstage3_cont.continuousOn
        (continuous_subtype_val.comp continuous_fst) continuous_const h23
    exact continuous_if_le_of_continuousOn hstage1_cont.continuousOn h23_cont.continuousOn
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => by
        rw [if_pos (by linarith), h12 p hp]
  exact ⟨fn, hcont⟩

/-! ### Hypotheses of the sub-reduction -/

/-- H1: Simplicial approximation + Q-invariance for any continuous homotopy in |Lj|
    from |inl ∘ fk| ∘ hΨk⁻¹ to a map g' : B → |W|. -/
def H1 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let F N := Finset (Finset (Fin N))
  ∀ m (Sj Sk : F m) (fj fk : Fin m → BaseV n r),
  let U := BaseV n r ⊕ Option (Fin m)
  let Rk := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sk, ∀ u, 0 < x u → u ∈ σ}
  (∀ σ ∈ Sj, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sj) ∧ σ.image fj ∈ wedgeW n r) →
  (∀ σ ∈ Sk, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sk) ∧ σ.image fk ∈ wedgeW n r) →
  ∀ (ψk : Fin m → BaseO n → ℝ) (hΨk : C(↥Rk, ↥(simpB n))),
  (∀ σ ∈ Sk, ∃ a, ∀ u ∈ σ, ψk u a = 0) →
  (∀ x a, (hΨk x).1 a = ∑ u, x.1 u * ψk u a) →
  Bijective hΨk →
  ∀ (H : C(unitInterval × ↥(simpB n), ↥(realLj Sj fj))) (g' : C(↥(simpB n), ↥(realW n r))),
  (∀ x, (H (0, hΨk x)).1 = fun | inl v => ∑ u with fk u = v, x.1 u | inr _ => 0) →
  (∀ y, (H (1, y)).1 = fun | inl v => (g' y).1 v | inr _ => 0) →
  ∃ (m' : ℕ) (S' : F m') (f' : Fin m' → BaseV n r),
    let R' := {x : Fin m' → ℝ | x ∈ stdSimplex ℝ (Fin m') ∧ ∃ σ ∈ S', ∀ u, 0 < x u → u ∈ σ}
    (∀ σ ∈ S', σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S') ∧ σ.image f' ∈ wedgeW n r) ∧
    (∃ (ψ' : Fin m' → BaseO n → ℝ) (hΨ' : C(↥R', ↥(simpB n))) (hf' : C(↥R', ↥(realW n r))),
      (∀ σ ∈ S', ∃ a, ∀ u ∈ σ, ψ' u a = 0) ∧
      (∀ x a, (hΨ' x).1 a = ∑ u, x.1 u * ψ' u a) ∧
      Bijective hΨ' ∧
      (∀ x v, (hf' x).1 v = ∑ u with f' u = v, x.1 u) ∧
      ContinuousMap.Homotopic hf' (g'.comp hΨ')) ∧
    ∀ Q : ∀ N, F N → (Fin N → U) → Prop,
      (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T G1 G2, (∀ σ ∈ T, σ.image G1 ∈ coneLj Sj fj) → (∀ u, G2 (ι u) = G1 u) →
        (Q N1 T G1 ↔ Q N2 (T.image (Finset.image ι)) G2)) →
      (∀ {N} T G σ τ, (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image G ∈ coneLj Sj fj) →
        σ ∈ T → τ ∈ T → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
        (Q N T G ↔ Q N ((T.erase σ).erase τ) G)) → Q m' S' (inl ∘ f') → Q m Sk (inl ∘ fk)

/-- H2: Collared pinch-sum homology formula on B = ∂Δ^{n+1}:
    `(pinchSum α δ ρ)_* = α_* - δ_*` on integral singular homology `H_n(B)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  ∀ (α δ : C(↥(simpB n), ↥(simpB n))) (ρ : C(unitInterval, ↥(simpB n))) (hsum : C(↥(simpB n), ↥(simpB n))),
  (∀ x : ↥(simpB n), radU n x.1 = 0 → ∀ y : ↥(simpB n), y.1 = q1Fun n x.1 → hsum x = α y) →
  (∀ x : ↥(simpB n), ∀ t : unitInterval, x.1 none = 0 → radU n x.1 ≤ 1 / 2 → (t : ℝ) = 2 * radU n x.1 → hsum x = ρ t) →
  (∀ x : ↥(simpB n), x.1 none = 0 → 1 / 2 ≤ radU n x.1 → ∀ y : ↥(simpB n), y.1 = q2Fun n (fun a => 2 * x.1 a - bStar n a) → hsum x = δ y) →
  Hn.map (TopCat.ofHom hsum) = Hn.map (TopCat.ofHom α) - Hn.map (TopCat.ofHom δ)

private lemma singularHomology_const_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {n : ℕ} (hn : n ≠ 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let f : TopCat.of X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have he : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [he, Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hn
  have hf : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f = 0 :=
    hz.eq_of_tgt _ _
  rw [hf, Limits.zero_comp]

private noncomputable def q2InnerMap (n : ℕ) : C(↥(simpB n), ↥(simpB n)) := by
  let bS : ↥(simpB n) := ⟨bStar n, bStar_mem n⟩
  let fn : ↥(simpB n) → ↥(simpB n) := fun x =>
    if h : x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1 then
      q2Map n ⟨fun a => 2 * x.1 a - bStar n a, innerScale_mem x.2 h.1 h.2⟩
    else bS
  have hcont : Continuous fn := by
    let S1 := {x : ↥(simpB n) | radU n x.1 ≤ 1 / 2}
    let S2 := {x : ↥(simpB n) | x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1}
    have hS1 : IsClosed S1 := isClosed_le ((continuous_radU n).comp continuous_subtype_val) continuous_const
    have hS2 : IsClosed S2 := (isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const).inter
      (isClosed_le continuous_const ((continuous_radU n).comp continuous_subtype_val))
    have hcov : S1 ∪ S2 = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, S1, S2]
      rcases le_total (radU n x.1) (1 / 2) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨none_eq_zero_of_radU_pos x.2 (by linarith), h⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2
    · refine (continuous_const (y := bS)).continuousOn.congr fun x hx => ?_
      dsimp only [fn]
      by_cases hd : x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1
      · rw [dif_pos hd]
        have hu : radU n x.1 = 1 / 2 := le_antisymm hx hd.2
        apply Subtype.ext; dsimp only [q2Map, ContinuousMap.coe_mk, bS]
        exact q2Fun_of_radU_zero (by rw [radU_innerScale, hu]; norm_num)
      · rw [dif_neg hd]
    · rw [continuousOn_iff_continuous_domRestrict]
      have hinner : Continuous (fun x : ↥S2 =>
          (⟨fun a => 2 * x.1.1 a - bStar n a, innerScale_mem x.1.2 x.2.1 x.2.2⟩ : ↥(simpB n))) :=
        Continuous.subtype_mk (continuous_pi fun a =>
          (continuous_const.mul ((continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val))).sub
            continuous_const) _
      have hres : S2.domRestrict fn = fun x : ↥S2 => q2Map n ⟨fun a => 2 * x.1.1 a - bStar n a,
          innerScale_mem x.1.2 x.2.1 x.2.2⟩ := by
        funext x; change fn x.1 = _; dsimp only [fn]
        have hx2 : x.1.1 none = 0 ∧ 1 / 2 ≤ radU n x.1.1 := x.2
        rw [dif_pos hx2]
      exact hres ▸ ((q2Map n).continuous.comp hinner)
  exact ⟨fn, hcont⟩

theorem main : H1 → H2 → OMA.R_mo_361723_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_mo_361723_R1_H4_R1_H2_R1.H2
  intro n r hn2
  dsimp only
  intro m Sj Sk fj fk cj ck s hDj hDk
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  rcases hDj with ⟨hSj0, ψj, hΨj, hpfj, hψj0, hΨjeq, hΨjbij, hpfjeq, hdegj⟩
  rcases hDk with ⟨hSk0, ψk, hΨk, hpfk, hψk0, hΨkeq, hΨkbij, hpfkeq, hdegk⟩
  have hSj : ∀ σ ∈ Sj, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sj) ∧ σ.image fj ∈ wedgeW n r := by
    intro σ hσ; have h := hSj0 σ hσ
    exact ⟨h.1, h.2.1, by simpa only [wedgeW, mem_filter, mem_univ, true_and] using h.2.2⟩
  have hSk : ∀ σ ∈ Sk, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ Sk) ∧ σ.image fk ∈ wedgeW n r := by
    intro σ hσ; have h := hSk0 σ hσ
    exact ⟨h.1, h.2.1, by simpa only [wedgeW, mem_filter, mem_univ, true_and] using h.2.2⟩
  -- Build homeomorphism inverses for hΨj and hΨk
  let eJ := homeoOfBijective Sj n hΨj hΨjbij
  let eK := homeoOfBijective Sk n hΨk hΨkbij
  let invJ : C(↥(simpB n), ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sj, ∀ u, 0 < x u → u ∈ σ}) :=
    ⟨eJ.symm, eJ.symm.continuous⟩
  let invK : C(↥(simpB n), ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ Sk, ∀ u, 0 < x u → u ∈ σ}) :=
    ⟨eK.symm, eK.symm.continuous⟩
  have hinvJ_left : ∀ x, invJ (hΨj x) = x := fun x => eJ.symm_apply_apply x
  have hinvK_left : ∀ x, invK (hΨk x) = x := fun x => eK.symm_apply_apply x
  have hinvJ_right : ∀ y, hΨj (invJ y) = y := fun y => eJ.apply_symm_apply y
  have hinvK_right : ∀ y, hΨk (invK y) = y := fun y => eK.apply_symm_apply y
  -- Maps gk, gj : B -> |W|
  let gk : C(↥(simpB n), ↥(realW n r)) := (mapToW Sk fk hSk).comp invK
  let gj : C(↥(simpB n), ↥(realW n r)) := (mapToW Sj fj hSj).comp invJ
  -- Orientation modifier β : B -> B (q2InnerMap for s = true, id for s = false)
  let β : C(↥(simpB n), ↥(simpB n)) := if s then q2InnerMap n else ContinuousMap.id _
  let gjb : C(↥(simpB n), ↥(realW n r)) := gj.comp β
  -- Null-homotopy M : I × B -> |Lj| of inclW ∘ gjb
  let M : C(unitInterval × ↥(simpB n), ↥(realLj Sj fj)) :=
    (nullHomotopyJ Sj fj hSj).comp
      ⟨fun p => (p.1, invJ (β p.2)), continuous_fst.prodMk (invJ.continuous.comp (β.continuous.comp continuous_snd))⟩
  have hM0 : ∀ y, M (0, y) = inclW Sj fj (gjb y) := fun y => nullHomotopyJ_zero Sj fj hSj (invJ (β y))
  have hM1 : ∀ y, (M (1, y)).1 = fun | inr none => 1 | _ => 0 := fun y => nullHomotopyJ_one Sj fj hSj (invJ (β y))
  -- Path γ in |W| from gk bStar to gjb bStar
  let bS : ↥(simpB n) := ⟨bStar n, bStar_mem n⟩
  let γ : C(unitInterval, ↥(realW n r)) := pathInW hn2 (gk bS) (gjb bS)
  have hγ0 : γ 0 = gk bS := pathInW_zero hn2 _ _
  have hγ1 : γ 1 = gjb bS := pathInW_one hn2 _ _
  -- Endpoint map g' and handle-slide homotopy H
  let g' : C(↥(simpB n), ↥(realW n r)) := pinchSumW gk gjb γ hγ0 hγ1
  let H : C(unitInterval × ↥(simpB n), ↥(realLj Sj fj)) :=
    handleSlideH Sj fj hSj gk gjb M hM0 hM1 γ hγ0 hγ1
  have hH0 : ∀ x, (H (0, hΨk x)).1 = fun | inl v => ∑ u with fk u = v, x.1 u | inr _ => 0 := by
    intro x
    funext z
    dsimp only [H, handleSlideH, ContinuousMap.coe_mk]
    rw [if_pos (by norm_num)]
    have hphi0 : (⟨phi1Fun n (min 1 (3 * (0 : unitInterval).1)) (hΨk x).1,
        phi1Fun_mem (le_min zero_le_one (by norm_num)) (min_le_left _ _) (hΨk x).2⟩ : ↥(simpB n)) = hΨk x := by
      apply Subtype.ext; dsimp only
      have hm0 : min (1 : ℝ) (3 * (0 : unitInterval).1) = 0 := by simp
      rw [hm0]; exact phi1Fun_zero n (hΨk x).2
    rw [hphi0]
    dsimp only [gk, ContinuousMap.comp_apply]
    rw [hinvK_left x]
    cases z <;> rfl
  have hH1 : ∀ y, (H (1, y)).1 = fun | inl v => (g' y).1 v | inr _ => 0 := by
    intro y
    have hEq : H (1, y) = inclW Sj fj (g' y) := by
      dsimp only [H, handleSlideH, g', pinchSumW, ContinuousMap.coe_mk]
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      by_cases hu : radU n y.1 = 0
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu]
        have hyn : y.1 none = 0 := none_eq_zero_of_radU_pos y.2 (lt_of_le_of_ne (radU_nonneg y.2.1) (Ne.symm hu))
        by_cases hle : radU n y.1 ≤ 1 / 2
        · rw [dif_pos hle]
          by_cases hge : 1 / 2 ≤ radU n y.1
          · rw [dif_pos ⟨hyn, hge⟩]
            have hueq : radU n y.1 = 1 / 2 := le_antisymm hle hge
            have h1 : (⟨2 * radU n y.1, by linarith [radU_nonneg y.2.1], by linarith⟩ : unitInterval) = 1 :=
              Subtype.ext (by dsimp; rw [hueq]; norm_num)
            rw [h1, hγ1, ← hM0 bS]
            rw [dif_neg (by norm_num)]
            have hu'0 : radU n (fun a => 2 * y.1 a - bStar n a) = 0 := by rw [radU_innerScale, hueq]; norm_num
            rw [dif_pos (by rw [hu'0]; norm_num)]
            refine congrArg M (Prod.ext (Subtype.ext ?_) rfl); dsimp; rw [hu'0]; norm_num
          · rw [dif_neg (fun h => hge h.2)]
            refine congrArg (inclW Sj fj) (congrArg γ (Subtype.ext ?_))
            dsimp; exact min_eq_right (by linarith)
        · rw [dif_neg hle, dif_pos ⟨hyn, le_of_not_ge hle⟩]
          have hs3_1 : min (1 : ℝ) (max 0 (3 * (1 : unitInterval).1 - 2)) = 1 := by simp; norm_num
          rw [dif_neg (by rw [hs3_1]; norm_num)]
          have hu'pos : 0 < radU n (fun a => 2 * y.1 a - bStar n a) := by
            rw [radU_innerScale]; linarith [not_le.mp hle]
          rw [dif_neg (by rw [hs3_1]; linarith)]
          have harg : ((⟨1 - (2 * min 1 (max 0 (3 * (1 : unitInterval).1 - 2)) - 1),
              by rw [hs3_1]; norm_num, by rw [hs3_1]; norm_num⟩ : unitInterval),
            q2Map n ⟨fun a => (2 / (1 + (2 * min 1 (max 0 (3 * (1 : unitInterval).1 - 2)) - 1))) *
              (2 * y.1 a - bStar n a) - ((1 - (2 * min 1 (max 0 (3 * (1 : unitInterval).1 - 2)) - 1)) /
              (1 + (2 * min 1 (max 0 (3 * (1 : unitInterval).1 - 2)) - 1))) * bStar n a,
              sweepScale_mem (innerScale_mem y.2 hyn (le_of_not_ge hle)) (by simp [bStar, hyn])
                (by rw [hs3_1]; norm_num) (by rw [hs3_1]; norm_num) (by rw [hs3_1]; linarith)⟩) =
            (0, q2Map n ⟨fun a => 2 * y.1 a - bStar n a, innerScale_mem y.2 hyn (le_of_not_ge hle)⟩) := by
            refine Prod.ext (Subtype.ext (by dsimp only; rw [hs3_1]; norm_num)) (congrArg (q2Map n) (Subtype.ext ?_))
            funext a
            have hm1 : min (1 : ℝ) (max 0 (3 * (1 : unitInterval).1 - 2)) = 1 := hs3_1
            dsimp only
            rw [hm1]; ring
          exact (congrArg M harg).trans (hM0 _)
    rw [hEq]; funext z; cases z <;> rfl
  -- Apply H1 to obtain (m', S', f')
  obtain ⟨m', S', f', hS'f, ⟨ψ', hΨ', hf', hψ'0, hΨ'eq, hΨ'bij, hf'eq, hhom⟩, hQchain⟩ :=
    h1 n r hn2 m Sj Sk fj fk hSj hSk ψk hΨk hψk0 hΨkeq hΨkbij H g' hH0 hH1
  have hS'f0 : ∀ σ ∈ S', σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S') ∧
      σ.image f' ∈ univ.filter (fun s : Finset (BaseV n r) => s.Nonempty ∧ #s ≤ n + 1 ∧
        ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) := by
    intro σ hσ; have h := hS'f σ hσ
    exact ⟨h.1, h.2.1, by simpa only [wedgeW, mem_filter, mem_univ, true_and] using h.2.2⟩
  -- Build hpf' i := (projW i).comp hf'
  let hpf' : Fin r → C(↥{x : Fin m' → ℝ | x ∈ stdSimplex ℝ (Fin m') ∧ ∃ σ ∈ S', ∀ u, 0 < x u → u ∈ σ}, ↥(simpB n)) :=
    fun i => (projW i).comp hf'
  have hpf'eq : ∀ i x,
      let q t := ∑ u with f' u = some (i, t), x.1 u
      (hpf' i x).1 = fun | none => 1 - ∑ t, q t | some t => q t := by
    intro i x
    funext a
    cases a with
    | none => simp only [hpf', projW, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf'eq]
    | some t => simp only [hpf', projW, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf'eq]
  -- Compute Hn.map (q2InnerMap n) = -𝟙 using H2
  have hq2Inner_hom : Hn.map (TopCat.ofHom (q2InnerMap n)) = - 𝟙 (Hn.obj (TopCat.of ↥(simpB n))) := by
    have hres := h2 n hn2 (ContinuousMap.const _ bS) (ContinuousMap.id _) (ContinuousMap.const _ bS) (q2InnerMap n)
      (fun x hu y _ => by
        dsimp only [q2InnerMap, ContinuousMap.coe_mk, ContinuousMap.const_apply]
        rw [dif_neg (fun h => by linarith [h.2])])
      (fun x t hx0 hle _ => by
        dsimp only [q2InnerMap, ContinuousMap.coe_mk, ContinuousMap.const_apply]
        by_cases hge : 1 / 2 ≤ radU n x.1
        · rw [dif_pos ⟨hx0, hge⟩]
          have hueq : radU n x.1 = 1 / 2 := le_antisymm hle hge
          apply Subtype.ext; dsimp only [q2Map, ContinuousMap.coe_mk, bS]
          exact q2Fun_of_radU_zero (by rw [radU_innerScale, hueq]; norm_num)
        · rw [dif_neg (fun h => hge h.2)])
      (fun x hx0 hge y hy => by
        dsimp only [q2InnerMap, ContinuousMap.coe_mk, ContinuousMap.id_apply]
        rw [dif_pos ⟨hx0, hge⟩]
        apply Subtype.ext; exact hy.symm)
    rw [singularHomology_const_zero bS (by omega), zero_sub] at hres
    simpa only [TopCat.ofHom_id, CategoryTheory.Functor.map_id] using hres
  have hβ_hom : Hn.map (TopCat.ofHom β) = (if s then (-1 : ℤ) else 1) • 𝟙 (Hn.obj (TopCat.of ↥(simpB n))) := by
    cases s with
    | true =>
      dsimp only [β]
      rw [if_pos rfl, if_pos rfl, neg_one_smul]
      exact hq2Inner_hom
    | false =>
      dsimp only [β]
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, one_smul]
      exact CategoryTheory.Functor.map_id Hn (TopCat.of ↥(simpB n))
  -- Relate (projW i ∘ gk)_* = ck i • 𝟙 and (projW i ∘ gj)_* = cj i • 𝟙
  have hgk_hom : ∀ i : Fin r, Hn.map (TopCat.ofHom ((projW i).comp gk)) =
      ck i • 𝟙 (Hn.obj (TopCat.of ↥(simpB n))) := by
    intro i
    have hpfk_eq : (projW i).comp (mapToW Sk fk hSk) = hpfk i := by
      ext x a
      have := congrFun (hpfkeq i x) a
      cases a with
      | none => simpa [projW, mapToW] using this.symm
      | some t => simpa [projW, mapToW] using this.symm
    have hcomp_eq : ((projW i).comp gk) = (hpfk i).comp invK := by
      rw [← hpfk_eq]; rfl
    have htop1 : TopCat.ofHom ((hpfk i).comp invK) = TopCat.ofHom invK ≫ TopCat.ofHom (hpfk i) := rfl
    have htop2 : TopCat.ofHom invK ≫ TopCat.ofHom hΨk = 𝟙 (TopCat.of ↥(simpB n)) := by
      ext y a; exact congrFun (congrArg Subtype.val (hinvK_right y)) a
    rw [hcomp_eq, htop1, CategoryTheory.Functor.map_comp, hdegk i, Preadditive.comp_zsmul,
      ← CategoryTheory.Functor.map_comp, htop2, CategoryTheory.Functor.map_id]
  have hgj_hom : ∀ i : Fin r, Hn.map (TopCat.ofHom ((projW i).comp gj)) =
      cj i • 𝟙 (Hn.obj (TopCat.of ↥(simpB n))) := by
    intro i
    have hpfj_eq : (projW i).comp (mapToW Sj fj hSj) = hpfj i := by
      ext x a
      have := congrFun (hpfjeq i x) a
      cases a with
      | none => simpa [projW, mapToW] using this.symm
      | some t => simpa [projW, mapToW] using this.symm
    have hcomp_eq : ((projW i).comp gj) = (hpfj i).comp invJ := by
      rw [← hpfj_eq]; rfl
    have htop1 : TopCat.ofHom ((hpfj i).comp invJ) = TopCat.ofHom invJ ≫ TopCat.ofHom (hpfj i) := rfl
    have htop2 : TopCat.ofHom invJ ≫ TopCat.ofHom hΨj = 𝟙 (TopCat.of ↥(simpB n)) := by
      ext y a; exact congrFun (congrArg Subtype.val (hinvJ_right y)) a
    rw [hcomp_eq, htop1, CategoryTheory.Functor.map_comp, hdegj i, Preadditive.comp_zsmul,
      ← CategoryTheory.Functor.map_comp, htop2, CategoryTheory.Functor.map_id]
  -- Apply H2 to (projW i).comp g'
  have hg'_hom : ∀ i : Fin r, Hn.map (TopCat.ofHom ((projW i).comp g')) =
      (ck i + (if s then 1 else -1) * cj i) • 𝟙 (Hn.obj (TopCat.of ↥(simpB n))) := by
    intro i
    have hpinch := h2 n hn2 ((projW i).comp gk) ((projW i).comp gjb) ((projW i).comp γ) ((projW i).comp g')
      (fun x hu y hy => by
        dsimp only [g', pinchSumW, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [if_pos hu]
        congr 2; apply Subtype.ext; exact hy.symm)
      (fun x t hx0 hle ht => by
        dsimp only [g', pinchSumW, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        by_cases hu : radU n x.1 = 0
        · rw [if_pos hu]
          have hq : q1Map n x = bS := Subtype.ext (q1Fun_of_none_zero hx0)
          have ht0 : t = 0 := Subtype.ext (by rw [ht, hu]; norm_num)
          rw [hq, ht0, hγ0]
        · rw [if_neg hu, dif_pos hle]
          congr 2; apply Subtype.ext; exact ht.symm)
      (fun x hx0 hge y hy => by
        dsimp only [g', pinchSumW, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have hu : radU n x.1 ≠ 0 := by linarith [hge]
        rw [if_neg hu]
        by_cases hle : radU n x.1 ≤ 1 / 2
        · rw [dif_pos hle]
          have hueq : radU n x.1 = 1 / 2 := le_antisymm hle hge
          have h1 : (⟨2 * radU n x.1, by linarith [radU_nonneg x.2.1], by linarith⟩ : unitInterval) = 1 :=
            Subtype.ext (by dsimp; rw [hueq]; norm_num)
          have hyb : y = bS := Subtype.ext (hy.trans (q2Fun_of_radU_zero (by rw [radU_innerScale, hueq]; norm_num)))
          rw [h1, hγ1, hyb]
        · rw [dif_neg hle]
          congr 2; apply Subtype.ext; exact hy.symm)
    rw [hpinch, hgk_hom i]
    have hgjb_eq : TopCat.ofHom ((projW i).comp gjb) =
        TopCat.ofHom β ≫ TopCat.ofHom ((projW i).comp gj) := rfl
    rw [hgjb_eq, CategoryTheory.Functor.map_comp, hβ_hom, hgj_hom i, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.comp_id, smul_smul, ← sub_smul]
    congr 1
    cases s <;> simp <;> ring
  -- Combine with homotopy hf' ~ g' ∘ hΨ'
  refine ⟨m', S', f', ⟨hS'f0, ψ', hΨ', hpf', hψ'0, hΨ'eq, hΨ'bij, hpf'eq, fun i => ?_⟩, ?_⟩
  · obtain ⟨Hhom⟩ := hhom
    let Hhom_i : TopCat.Homotopy (TopCat.ofHom (hpf' i)) (TopCat.ofHom (((projW i).comp g').comp hΨ')) :=
      { toFun := fun p => projW i (Hhom p)
        continuous_toFun := (projW i).continuous.comp Hhom.continuous
        map_zero_left := fun x => congrArg (projW i) (Hhom.map_zero_left x)
        map_one_left := fun x => congrArg (projW i) (Hhom.map_one_left x) }
    have hmap_eq : Hn.map (TopCat.ofHom (hpf' i)) = Hn.map (TopCat.ofHom (((projW i).comp g').comp hΨ')) :=
      Hhom_i.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n
    have hcomp_top : TopCat.ofHom (((projW i).comp g').comp hΨ') =
        TopCat.ofHom hΨ' ≫ TopCat.ofHom ((projW i).comp g') := rfl
    change Hn.map (TopCat.ofHom (hpf' i)) = _ • Hn.map (TopCat.ofHom hΨ')
    rw [hmap_eq, hcomp_top, CategoryTheory.Functor.map_comp, hg'_hom i, Preadditive.comp_zsmul, Category.comp_id]
  · intro Q hQ1 hQ2 hQm'
    refine hQchain Q ?_ ?_ hQm'
    · intro N1 N2 ι T G1 G2 hT hG
      exact hQ1 ι T G1 G2 (fun σ hσ => by
        simpa only [coneLj, wedgeW, mem_filter, mem_univ, true_and, mem_image] using hT σ hσ) hG
    · intro N T G σ τ hT hσ hτ hτσ hcard hfree
      exact hQ2 T G σ τ (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, by
        simpa only [coneLj, wedgeW, mem_filter, mem_univ, true_and, mem_image] using (hT a ha).2.2⟩)
        hσ hτ hτσ hcard hfree

end OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1
end SectionR1

section SectionH1

-- Credit: @bigdegenenergy
/-!
Proof of mo-361723.R1.H4.R1.H2.R1.H2.R1.H1 (simplicial approximation and Q-invariance
for any continuous homotopy in |Lj| from |inl ∘ fk| ∘ hΨk⁻¹ to a map g' : B → |W|).

Structure:
1. Downward closedness of wedgeW and coneLj, and batch-collapse Q-invariance.
2. Vertex-swap and contiguity Q-invariance (via Fin N ↪o Fin (N + N)).
3. Single stellar subdivision: combinatorial Q-invariance (two batch collapses),
   exact algebraic realization bijection, face-support invariant, and zero-coordinate invariant.
4. Iterated barycentric subdivision via descending-cardinality stellar subdivisions,
   proving mesh contraction mesh(sd(T)) ≤ ((M - 1) / M) * mesh(T) with constant M.
5. Lebesgue number simplicial approximation along H : I × B → |Lj|, straight-line
   homotopy hf' ~ g' ∘ hΨ' in |W|, and contiguity chain from G_L down to G_0 = inl ∘ f_0.
-/

open Finset Sum Function
open OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1

namespace OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepH1

open Classical

/-! ### Part 1: Complex validity, downward closedness, and batch collapse -/

private lemma wedgeW_down {n r : ℕ} {s t : Finset (BaseV n r)}
    (hs : s ∈ wedgeW n r) (hts : t ⊆ s) (ht : t.Nonempty) : t ∈ wedgeW n r := by
  simp only [wedgeW, mem_filter, mem_univ, true_and] at hs ⊢
  exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩

private lemma coneLj_down {n r m : ℕ} {Sj : Finset (Finset (Fin m))} {fj : Fin m → BaseV n r}
    {u v : Finset (BaseV n r ⊕ Option (Fin m))}
    (hu : u ∈ coneLj Sj fj) (hvu : v ⊆ u) (hv : v.Nonempty) : v ∈ coneLj Sj fj := by
  simp only [coneLj, mem_filter, mem_univ, true_and] at hu ⊢
  refine ⟨hv, ?_⟩
  rcases hu.2 with hW | ⟨σ, hσ, hcone | ⟨t, hcyl⟩⟩
  · left
    obtain ⟨s, hsW, rfl⟩ := Finset.mem_image.mp hW
    let s' := s.filter fun w => inl w ∈ v
    have hs'img : s'.image inl = v := by
      ext z
      simp only [Finset.mem_image, s', Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
      · intro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hvu hz)
        exact ⟨w, ⟨hw, hz⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨s', wedgeW_down hsW (Finset.filter_subset _ _) ?_, hs'img⟩
    obtain ⟨z, hz⟩ := hv
    rw [← hs'img] at hz
    obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hz
    exact ⟨w, hw⟩
  · exact Or.inr ⟨σ, hσ, Or.inl (hvu.trans hcone)⟩
  · exact Or.inr ⟨σ, hσ, Or.inr ⟨t, hvu.trans hcyl⟩⟩

private def IsSimp {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def IsValid {n r m N : ℕ} (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r)
    (C : Finset (Finset (Fin N))) (G : Fin N → BaseV n r ⊕ Option (Fin m)) : Prop :=
  ∀ a ∈ C, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ C) ∧ a.image G ∈ coneLj Sj fj

private lemma isSimp_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimp C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimp ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ; subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ; subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma isValid_collapse {n r m N : ℕ} {Sj : Finset (Finset (Fin m))} {fj : Fin m → BaseV n r}
    {C : Finset (Finset (Fin N))} {G : Fin N → BaseV n r ⊕ Option (Fin m)}
    (hC : IsValid Sj fj C G) {σ τ : Finset (Fin N)}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsValid Sj fj ((C.erase σ).erase τ) G := by
  have hS : IsSimp ((C.erase σ).erase τ) :=
    isSimp_collapse (fun s hs => ⟨(hC s hs).1, (hC s hs).2.1⟩) hτσ hfree
  intro s hs
  have hsC : s ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  exact ⟨(hS s hs).1, (hS s hs).2, (hC s hsC).2.2⟩

private lemma batch_collapse_Q {n r m : ℕ} {Sj : Finset (Finset (Fin m))} {fj : Fin m → BaseV n r}
    (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → BaseV n r ⊕ Option (Fin m)) → Prop)
    (hQ2 : ∀ {N} (T : Finset (Finset (Fin N))) (G : Fin N → BaseV n r ⊕ Option (Fin m)) σ τ,
      IsValid Sj fj T G → σ ∈ T → τ ∈ T → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q N T G ↔ Q N ((T.erase σ).erase τ) G))
    {N : ℕ} (G : Fin N → BaseV n r ⊕ Option (Fin m)) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset (Fin N))) (x : Fin N),
      S.card = k → IsValid Sj fj C G → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (Q N C G ↔ Q N (C \ (S ∪ S.image (insert x))) G) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS; simp
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : #σ = #τ + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          rcases Finset.mem_insert.mp (hτρ.1 ha) with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub (hτmax τ' hτ'S)
        rw [← heq]
    have hstep := hQ2 C G σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsValid Sj fj C' G := isValid_collapse hC hτσ hfree
    have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ; subst hsσ; exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h; dsimp only [σ] at h; apply ht'.1
        ext a; constructor
        · intro ha
          rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem ha) with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_of_mem ha) with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · exact Or.inl (Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩)
      · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Or.inr (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩)
        intro huτ; subst huτ; exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

/-! ### Part 2: Vertex swap and contiguity Q-invariance -/

private lemma vertex_swap_Q {n r m N : ℕ} {Sj : Finset (Finset (Fin m))} {fj : Fin m → BaseV n r}
    (Q : ∀ M, Finset (Finset (Fin M)) → (Fin M → BaseV n r ⊕ Option (Fin m)) → Prop)
    (hQ2 : ∀ {M} (T : Finset (Finset (Fin M))) (G : Fin M → BaseV n r ⊕ Option (Fin m)) σ τ,
      IsValid Sj fj T G → σ ∈ T → τ ∈ T → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q M T G ↔ Q M ((T.erase σ).erase τ) G))
    (T : Finset (Finset (Fin N))) (G : Fin N → BaseV n r ⊕ Option (Fin m))
    (hT : IsValid Sj fj T G) (u v : Fin N) (huv : u ≠ v)
    (hv_fresh : ∀ σ ∈ T, v ∉ σ)
    (hjoin : ∀ σ ∈ T, u ∈ σ → insert (G v) (σ.image G) ∈ coneLj Sj fj) :
    Q N T G ↔ Q N (T.image fun σ => if u ∈ σ then insert v (σ.erase u) else σ) G := by
  let T' : Finset (Finset (Fin N)) := T.image fun σ => if u ∈ σ then insert v (σ.erase u) else σ
  let J : Finset (Finset (Fin N)) := (T.filter fun σ => u ∈ σ).image (insert v)
  let Tmid : Finset (Finset (Fin N)) := T ∪ T' ∪ J
  have hT'_no_u : ∀ ρ ∈ T', u ∉ ρ := by
    intro ρ hρ
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hρ
    split_ifs with hu
    · simp [huv]
    · exact hu
  have hTmid_valid : IsValid Sj fj Tmid G := by
    intro ρ hρ
    have hρ' : ρ ∈ T ∨ ρ ∈ T' ∨ ρ ∈ J := by
      simpa only [Tmid, Finset.mem_union, or_assoc] using hρ
    have hmem_Tmid : ∀ τ : Finset (Fin N), (τ ∈ T ∨ τ ∈ T' ∨ τ ∈ J) → τ ∈ Tmid := by
      intro τ h; simpa only [Tmid, Finset.mem_union, or_assoc] using h
    rcases hρ' with hρT | hρT' | hρJ
    · refine ⟨(hT ρ hρT).1, fun τ hτρ hτne => hmem_Tmid τ (Or.inl ((hT ρ hρT).2.1 τ hτρ hτne)), (hT ρ hρT).2.2⟩
    · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT'
      by_cases hu : u ∈ σ
      · rw [if_pos hu]
        refine ⟨⟨v, Finset.mem_insert_self _ _⟩, fun τ hτ hτne => ?_, ?_⟩
        · by_cases hv : v ∈ τ
          · let σ0 := insert u (τ.erase v)
            have hσ0sub : σ0 ⊆ σ := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact hu
              · have ha1 := hτ (Finset.mem_of_mem_erase ha')
                rcases Finset.mem_insert.mp ha1 with rfl | ha2
                · exact absurd rfl (Finset.ne_of_mem_erase ha')
                · exact Finset.mem_of_mem_erase ha2
            have hσ0T : σ0 ∈ T := (hT σ hσT).2.1 σ0 hσ0sub ⟨u, Finset.mem_insert_self _ _⟩
            have hu_not : u ∉ τ.erase v := fun h => by
              have h1 := hτ (Finset.mem_of_mem_erase h)
              rcases Finset.mem_insert.mp h1 with h2 | h2
              · exact huv h2
              · exact (Finset.notMem_erase u σ) h2
            have hτeq : insert v (σ0.erase u) = τ := by
              ext a; simp only [σ0, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨hau, rfl | ⟨_, haτ⟩⟩)
                · exact hv
                · exact absurd rfl hau
                · exact haτ
              · intro haτ
                by_cases hav : a = v
                · exact Or.inl hav
                · right
                  have hau : a ≠ u := fun h => hu_not (Finset.mem_erase.mpr ⟨h ▸ hav, h ▸ haτ⟩)
                  exact ⟨hau, Or.inr ⟨hav, haτ⟩⟩
            exact hmem_Tmid τ (Or.inr (Or.inl (Finset.mem_image.mpr
              ⟨σ0, hσ0T, by rw [if_pos (Finset.mem_insert_self _ _), hτeq]⟩)))
          · have hτsub : τ ⊆ σ := fun a ha => by
              rcases Finset.mem_insert.mp (hτ ha) with rfl | ha2
              · exact absurd ha hv
              · exact Finset.mem_of_mem_erase ha2
            exact hmem_Tmid τ (Or.inl ((hT σ hσT).2.1 τ hτsub hτne))
        · refine coneLj_down (hjoin σ hσT hu) ?_ ((Finset.insert_nonempty v _).image G)
          rw [Finset.image_insert]
          exact Finset.insert_subset_insert (G v) (Finset.image_subset_image (Finset.erase_subset u σ))
      · rw [if_neg hu]
        exact ⟨(hT σ hσT).1, fun τ hτ hτne => hmem_Tmid τ (Or.inl ((hT σ hσT).2.1 τ hτ hτne)), (hT σ hσT).2.2⟩
    · obtain ⟨σ, hσF, rfl⟩ := Finset.mem_image.mp hρJ
      obtain ⟨hσT, huσ⟩ := Finset.mem_filter.mp hσF
      refine ⟨⟨v, Finset.mem_insert_self _ _⟩, fun τ hτ hτne => ?_, ?_⟩
      · by_cases hv : v ∈ τ
        · by_cases hu : u ∈ τ
          · have hτsub : τ.erase v ⊆ σ := fun a ha => by
              rcases Finset.mem_insert.mp (hτ (Finset.mem_of_mem_erase ha)) with rfl | ha2
              · exact absurd rfl (Finset.ne_of_mem_erase ha)
              · exact ha2
            have hu' : u ∈ τ.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
            have hτT : τ.erase v ∈ T := (hT σ hσT).2.1 (τ.erase v) hτsub ⟨u, hu'⟩
            exact hmem_Tmid τ (Or.inr (Or.inr (Finset.mem_image.mpr
              ⟨τ.erase v, Finset.mem_filter.mpr ⟨hτT, hu'⟩, Finset.insert_erase hv⟩)))
          · let σ0 := insert u (τ.erase v)
            have hσ0sub : σ0 ⊆ σ := fun a ha => by
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact huσ
              · rcases Finset.mem_insert.mp (hτ (Finset.mem_of_mem_erase ha')) with rfl | ha2
                · exact absurd rfl (Finset.ne_of_mem_erase ha')
                · exact ha2
            have hσ0T : σ0 ∈ T := (hT σ hσT).2.1 σ0 hσ0sub ⟨u, Finset.mem_insert_self _ _⟩
            have hτeq : insert v (σ0.erase u) = τ := by
              ext a; simp only [σ0, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨hau, rfl | ⟨_, haτ⟩⟩)
                · exact hv
                · exact absurd rfl hau
                · exact haτ
              · intro haτ
                by_cases hav : a = v
                · exact Or.inl hav
                · right
                  have hau : a ≠ u := fun h => hu (h ▸ haτ)
                  exact ⟨hau, Or.inr ⟨hav, haτ⟩⟩
            exact hmem_Tmid τ (Or.inr (Or.inl (Finset.mem_image.mpr
              ⟨σ0, hσ0T, by rw [if_pos (Finset.mem_insert_self _ _), hτeq]⟩)))
        · have hτsub : τ ⊆ σ := fun a ha => by
            rcases Finset.mem_insert.mp (hτ ha) with rfl | ha2
            · exact absurd ha hv
            · exact ha2
          exact hmem_Tmid τ (Or.inl ((hT σ hσT).2.1 τ hτsub hτne))
      · rw [Finset.image_insert]; exact hjoin σ hσT huσ
  -- Collapse 1: Tmid -> T using x = u and S1 = T'.filter (v ∈ ·)
  let S1 := T'.filter fun τ => v ∈ τ
  have hcol1 := batch_collapse_Q Q hQ2 G S1.card Tmid S1 u rfl hTmid_valid
    (fun τ hτ => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hτ).1))
    (fun τ hτ => by
      obtain ⟨hτT', hvτ⟩ := Finset.mem_filter.mp hτ
      have huτ : u ∉ τ := hT'_no_u τ hτT'
      obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hτT'
      have huσ : u ∈ σ := by
        by_contra hnu; rw [if_neg hnu] at hσeq; subst hσeq; exact hv_fresh σ hσT hvτ
      rw [if_pos huσ] at hσeq
      have hins : insert u τ = insert v σ := by
        rw [← hσeq]; ext a; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, ha⟩)
          · exact Or.inr huσ
          · exact Or.inl rfl
          · exact Or.inr ha
        · rintro (rfl | ha)
          · exact Or.inr (Or.inl rfl)
          · by_cases hau : a = u
            · exact Or.inl hau
            · exact Or.inr (Or.inr ⟨hau, ha⟩)
      refine ⟨huτ, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr ⟨hσT, huσ⟩, hins.symm⟩), fun h =>
        hT'_no_u (insert u τ) (Finset.mem_filter.mp h).1 (Finset.mem_insert_self _ _)⟩)
    (fun τ hτ ρ hρ hτρ => by
      have hvρ : v ∈ ρ := hτρ.1 (Finset.mem_filter.mp hτ).2
      have hρ' : ρ ∈ T ∨ ρ ∈ T' ∨ ρ ∈ J := by simpa only [Tmid, Finset.mem_union, or_assoc] using hρ
      rcases hρ' with hρT | hρT' | hρJ
      · exact absurd hvρ (hv_fresh ρ hρT)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρT', hvρ⟩)
      · obtain ⟨σ, hσF, rfl⟩ := Finset.mem_image.mp hρJ
        obtain ⟨hσT, huσ⟩ := Finset.mem_filter.mp hσF
        let τ0 := insert v (σ.erase u)
        have hτ0S1 : τ0 ∈ S1 := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨σ, hσT, by rw [if_pos huσ]⟩, Finset.mem_insert_self _ _⟩
        refine Or.inr (Finset.mem_image.mpr ⟨τ0, hτ0S1, ?_⟩)
        ext a; simp only [τ0, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, ha⟩)
          · exact Or.inr huσ
          · exact Or.inl rfl
          · exact Or.inr ha
        · rintro (rfl | ha)
          · exact Or.inr (Or.inl rfl)
          · by_cases hau : a = u
            · exact Or.inl hau
            · exact Or.inr (Or.inr ⟨hau, ha⟩))
  have hset1 : Tmid \ (S1 ∪ S1.image (insert u)) = T := by
    ext ρ
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S1, Finset.mem_filter, Tmid]
    constructor
    · rintro ⟨(hρT | hρT') | hρJ, hnot⟩
      · exact hρT
      · by_cases hv : v ∈ ρ
        · exact absurd (Or.inl ⟨hρT', hv⟩) hnot
        · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT'
          by_cases hu : u ∈ σ
          · rw [if_pos hu] at hσeq; subst hσeq; exact absurd (Finset.mem_insert_self _ _) hv
          · rw [if_neg hu] at hσeq; subst hσeq; exact hσT
      · obtain ⟨σ, hσF, rfl⟩ := Finset.mem_image.mp hρJ
        obtain ⟨hσT, huσ⟩ := Finset.mem_filter.mp hσF
        exfalso; apply hnot; right
        refine ⟨insert v (σ.erase u), ⟨Finset.mem_image.mpr ⟨σ, hσT, by rw [if_pos huσ]⟩,
          Finset.mem_insert_self _ _⟩, ?_⟩
        ext a; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, ha⟩)
          · exact Or.inr huσ
          · exact Or.inl rfl
          · exact Or.inr ha
        · rintro (rfl | ha)
          · exact Or.inr (Or.inl rfl)
          · by_cases hau : a = u
            · exact Or.inl hau
            · exact Or.inr (Or.inr ⟨hau, ha⟩)
    · intro hρT
      refine ⟨Or.inl (Or.inl hρT), ?_⟩
      rintro (⟨_, hv⟩ | ⟨τ, ⟨_, hv⟩, rfl⟩)
      · exact hv_fresh ρ hρT hv
      · exact hv_fresh (insert u τ) hρT (Finset.mem_insert_of_mem hv)
  rw [hset1] at hcol1
  -- Collapse 2: Tmid -> T' using x = v and S2 = T.filter (u ∈ ·)
  let S2 := T.filter fun τ => u ∈ τ
  have hcol2 := batch_collapse_Q Q hQ2 G S2.card Tmid S2 v rfl hTmid_valid
    (fun τ hτ => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hτ).1))
    (fun τ hτ => by
      obtain ⟨hτT, huτ⟩ := Finset.mem_filter.mp hτ
      exact ⟨hv_fresh τ hτT,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩),
        fun h => hv_fresh (insert v τ) (Finset.mem_filter.mp h).1 (Finset.mem_insert_self _ _)⟩)
    (fun τ hτ ρ hρ hτρ => by
      have huρ : u ∈ ρ := hτρ.1 (Finset.mem_filter.mp hτ).2
      have hρ' : ρ ∈ T ∨ ρ ∈ T' ∨ ρ ∈ J := by simpa only [Tmid, Finset.mem_union, or_assoc] using hρ
      rcases hρ' with hρT | hρT' | hρJ
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρT, huρ⟩)
      · exact absurd huρ (hT'_no_u ρ hρT')
      · exact Or.inr hρJ)
  have hset2 : Tmid \ (S2 ∪ S2.image (insert v)) = T' := by
    ext ρ
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S2, Finset.mem_filter, Tmid, J]
    constructor
    · rintro ⟨(hρT | hρT') | hρJ, hnot⟩
      · by_cases hu : u ∈ ρ
        · exact absurd (Or.inl ⟨hρT, hu⟩) hnot
        · exact Finset.mem_image.mpr ⟨ρ, hρT, if_neg hu⟩
      · exact hρT'
      · exact absurd (Or.inr hρJ) hnot
    · intro hρT'
      refine ⟨Or.inl (Or.inr hρT'), ?_⟩
      rintro (⟨_, hu⟩ | ⟨τ, ⟨_, hu⟩, rfl⟩)
      · exact hT'_no_u ρ hρT' hu
      · exact hT'_no_u (insert v τ) hρT' (Finset.mem_insert_of_mem hu)
  rw [hset2] at hcol2
  exact hcol1.symm.trans hcol2

private lemma contiguity_Q {n r m N : ℕ} {Sj : Finset (Finset (Fin m))} {fj : Fin m → BaseV n r}
    (Q : ∀ M, Finset (Finset (Fin M)) → (Fin M → BaseV n r ⊕ Option (Fin m)) → Prop)
    (hQ1 : ∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) (T : Finset (Finset (Fin N1)))
      (G1 : Fin N1 → BaseV n r ⊕ Option (Fin m)) (G2 : Fin N2 → BaseV n r ⊕ Option (Fin m)),
      (∀ σ ∈ T, σ.image G1 ∈ coneLj Sj fj) → (∀ u, G2 (ι u) = G1 u) →
      (Q N1 T G1 ↔ Q N2 (T.image (Finset.image ι)) G2))
    (hQ2 : ∀ {M} (T : Finset (Finset (Fin M))) (G : Fin M → BaseV n r ⊕ Option (Fin m)) σ τ,
      IsValid Sj fj T G → σ ∈ T → τ ∈ T → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q M T G ↔ Q M ((T.erase σ).erase τ) G))
    (T : Finset (Finset (Fin N))) (G1 G2 : Fin N → BaseV n r ⊕ Option (Fin m))
    (hT : IsSimp T) (hcontig : ∀ σ ∈ T, σ.image G1 ∪ σ.image G2 ∈ coneLj Sj fj) :
    Q N T G1 ↔ Q N T G2 := by
  let ιL : Fin N ↪o Fin (N + N) :=
    ⟨⟨Fin.castAdd N, Fin.castAdd_injective N _⟩, fun {_ _} => Iff.rfl⟩
  let ιR : Fin N ↪o Fin (N + N) :=
    ⟨⟨Fin.natAdd N, Fin.natAdd_injective N _⟩, fun {a b} => by change N + a.1 ≤ N + b.1 ↔ a.1 ≤ b.1; omega⟩
  let G : Fin (N + N) → BaseV n r ⊕ Option (Fin m) := fun w =>
    if h : w.1 < N then G1 ⟨w.1, h⟩ else G2 ⟨w.1 - N, by omega⟩
  have hGL : ∀ u, G (ιL u) = G1 u := fun u => by
    change (if h : (Fin.castAdd N u).1 < N then G1 ⟨(Fin.castAdd N u).1, h⟩ else _) = G1 u
    have hlt : (Fin.castAdd N u).1 < N := u.2
    rw [dif_pos hlt]; rfl
  have hGR : ∀ u, G (ιR u) = G2 u := fun u => by
    change (if h : (Fin.natAdd N u).1 < N then _ else G2 ⟨(Fin.natAdd N u).1 - N, _⟩) = G2 u
    have hnot : ¬ (Fin.natAdd N u).1 < N := by simp [Fin.natAdd]
    rw [dif_neg hnot]; congr 1; apply Fin.ext; simp [Fin.natAdd]
  let φ : ℕ → Fin N → Fin (N + N) := fun k i => if i.1 < k then ιR i else ιL i
  have hφ_inj : ∀ k, Function.Injective (φ k) := by
    intro k a b hab
    dsimp only [φ] at hab
    split_ifs at hab with ha hb hb
    · exact ιR.injective hab
    · have h1 := congrArg Fin.val hab; dsimp [ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
    · have h1 := congrArg Fin.val hab; dsimp [ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
    · exact ιL.injective hab
  let Tk : ℕ → Finset (Finset (Fin (N + N))) := fun k => T.image (Finset.image (φ k))
  have hTk_valid : ∀ k, IsValid Sj fj (Tk k) G := by
    intro k ρ hρ
    obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρ
    refine ⟨(hT σ hσT).1.image _, fun τ hτ hτne => ?_, ?_⟩
    · let σ' := σ.filter fun i => φ k i ∈ τ
      have hσ'img : σ'.image (φ k) = τ := by
        ext w; simp only [Finset.mem_image, σ', Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
        · intro hw
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hτ hw)
          exact ⟨i, ⟨hi, hw⟩, rfl⟩
      have hσ'ne : σ'.Nonempty := by
        obtain ⟨w, hw⟩ := hτne; rw [← hσ'img] at hw
        obtain ⟨i, hi, _⟩ := Finset.mem_image.mp hw; exact ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨σ', (hT σ hσT).2 σ' (Finset.filter_subset _ _) hσ'ne, hσ'img⟩
    · refine coneLj_down (hcontig σ hσT) ?_ (((hT σ hσT).1.image _).image G)
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      dsimp only [φ]; split_ifs
      · rw [hGR]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem G2 hi)
      · rw [hGL]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem G1 hi)
  have hstep : ∀ k (hk : k < N), Q (N + N) (Tk k) G ↔ Q (N + N) (Tk (k + 1)) G := by
    intro k hk
    let i0 : Fin N := ⟨k, hk⟩
    let u := ιL i0
    let v := ιR i0
    have huv : u ≠ v := fun h => by
      have h1 := congrArg Fin.val h; dsimp [u, v, ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
    have hv_fresh : ∀ ρ ∈ Tk k, v ∉ ρ := by
      intro ρ hρ hvρ
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvρ
      dsimp only [φ, v] at hi
      split_ifs at hi with hlt
      · have heq := ιR.injective hi; subst heq; exact lt_irrefl k hlt
      · have h1 := congrArg Fin.val hi; dsimp [ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
    have hjoin : ∀ ρ ∈ Tk k, u ∈ ρ → insert (G v) (ρ.image G) ∈ coneLj Sj fj := by
      intro ρ hρ huρ
      obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρ
      have hi0σ : i0 ∈ σ := by
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp huρ
        dsimp only [φ, u] at heq
        split_ifs at heq with hlt
        · have h1 := congrArg Fin.val heq; dsimp [ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
        · have : i = i0 := ιL.injective heq; subst this; exact hi
      refine coneLj_down (hcontig σ hσT) ?_ (Finset.insert_nonempty _ _)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [hGR]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem G2 hi0σ)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        dsimp only [φ]; split_ifs
        · rw [hGR]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem G2 hi)
        · rw [hGL]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem G1 hi)
    have hswap := vertex_swap_Q Q hQ2 (Tk k) G (hTk_valid k) u v huv hv_fresh hjoin
    have hTk_succ : (Tk k).image (fun ρ => if u ∈ ρ then insert v (ρ.erase u) else ρ) = Tk (k + 1) := by
      ext ρ; simp only [Tk, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨σ, hσT, rfl⟩, rfl⟩
        refine ⟨σ, hσT, ?_⟩
        by_cases hi0 : i0 ∈ σ
        · have huin : u ∈ σ.image (φ k) := Finset.mem_image.mpr ⟨i0, hi0, by simp [φ, u, i0]⟩
          rw [if_pos huin]
          ext w; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases hieq : i = i0
            · subst hieq; left; simp [φ, v, i0]
            · right
              have hne : φ (k + 1) i = φ k i := by
                dsimp only [φ]
                have hne' : i.1 ≠ k := fun h => hieq (Fin.ext h)
                by_cases hlt : i.1 < k
                · rw [if_pos (by omega), if_pos hlt]
                · rw [if_neg (by omega), if_neg hlt]
              rw [hne]
              refine ⟨fun h => hieq (hφ_inj k (by simpa [φ, u, i0] using h)), ⟨i, hi, rfl⟩⟩
          · rintro (rfl | ⟨hwu, ⟨i, hi, rfl⟩⟩)
            · exact ⟨i0, hi0, by simp [φ, v, i0]⟩
            · have hieq : i ≠ i0 := fun h => hwu (by subst h; simp [φ, u, i0])
              refine ⟨i, hi, ?_⟩
              dsimp only [φ]
              have hne' : i.1 ≠ k := fun h => hieq (Fin.ext h)
              by_cases hlt : i.1 < k
              · rw [if_pos (by omega), if_pos hlt]
              · rw [if_neg (by omega), if_neg hlt]
        · have hunot : u ∉ σ.image (φ k) := by
            intro h; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
            dsimp only [φ, u] at heq
            split_ifs at heq with hlt
            · have h1 := congrArg Fin.val heq; dsimp [ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
            · exact hi0 (ιL.injective heq ▸ hi)
          rw [if_neg hunot]
          refine Finset.image_congr fun i hi => ?_
          have hne' : i.1 ≠ k := fun h => hi0 ((Fin.ext h : i = i0) ▸ hi)
          dsimp only [φ]
          by_cases hlt : i.1 < k
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      · rintro ⟨σ, hσT, rfl⟩
        refine ⟨σ.image (φ k), ⟨σ, hσT, rfl⟩, ?_⟩
        by_cases hi0 : i0 ∈ σ
        · have huin : u ∈ σ.image (φ k) := Finset.mem_image.mpr ⟨i0, hi0, by simp [φ, u, i0]⟩
          rw [if_pos huin]
          ext w; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwu, ⟨i, hi, rfl⟩⟩)
            · exact ⟨i0, hi0, by simp [φ, v, i0]⟩
            · have hieq : i ≠ i0 := fun h => hwu (by subst h; simp [φ, u, i0])
              refine ⟨i, hi, ?_⟩
              dsimp only [φ]
              have hne' : i.1 ≠ k := fun h => hieq (Fin.ext h)
              by_cases hlt : i.1 < k
              · rw [if_pos (by omega), if_pos hlt]
              · rw [if_neg (by omega), if_neg hlt]
          · rintro ⟨i, hi, rfl⟩
            by_cases hieq : i = i0
            · subst hieq; left; simp [φ, v, i0]
            · right
              have hne : φ (k + 1) i = φ k i := by
                dsimp only [φ]
                have hne' : i.1 ≠ k := fun h => hieq (Fin.ext h)
                by_cases hlt : i.1 < k
                · rw [if_pos (by omega), if_pos hlt]
                · rw [if_neg (by omega), if_neg hlt]
              rw [hne]
              refine ⟨fun h => hieq (hφ_inj k (by simpa [φ, u, i0] using h)), ⟨i, hi, rfl⟩⟩
        · have hunot : u ∉ σ.image (φ k) := by
            intro h; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
            dsimp only [φ, u] at heq
            split_ifs at heq with hlt
            · have h1 := congrArg Fin.val heq; dsimp [ιL, ιR, Fin.castAdd, Fin.natAdd] at h1; omega
            · exact hi0 (ιL.injective heq ▸ hi)
          rw [if_neg hunot]
          refine Finset.image_congr fun i hi => ?_
          have hne' : i.1 ≠ k := fun h => hi0 ((Fin.ext h : i = i0) ▸ hi)
          dsimp only [φ]
          by_cases hlt : i.1 < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
    rw [hTk_succ] at hswap
    exact hswap
  have hchain : ∀ k, k ≤ N → (Q (N + N) (Tk 0) G ↔ Q (N + N) (Tk k) G) := by
    intro k; induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k (by omega))
  have hT0 : Tk 0 = T.image (Finset.image ιL) := by
    ext ρ; simp [Tk, φ]
  have hTN : Tk N = T.image (Finset.image ιR) := by
    ext ρ; simp only [Tk, Finset.mem_image]
    constructor <;> rintro ⟨σ, hσ, rfl⟩ <;> refine ⟨σ, hσ, Finset.image_congr fun i _ => ?_⟩
    · simp [φ, i.2]
    · simp [φ, i.2]
  have hG1_valid : ∀ σ ∈ T, σ.image G1 ∈ coneLj Sj fj := fun σ hσ =>
    coneLj_down (hcontig σ hσ) Finset.subset_union_left ((hT σ hσ).1.image G1)
  have hG2_valid : ∀ σ ∈ T, σ.image G2 ∈ coneLj Sj fj := fun σ hσ =>
    coneLj_down (hcontig σ hσ) Finset.subset_union_right ((hT σ hσ).1.image G2)
  have hL := hQ1 ιL T G1 G hG1_valid hGL
  have hR := hQ1 ιR T G2 G hG2_valid hGR
  rw [← hT0] at hL; rw [← hTN] at hR
  exact hL.trans ((hchain N le_rfl).trans hR.symm)

/-! ### Part 3: Single stellar subdivision (combinatorial and geometric) -/

private def castSuccEmb (N : ℕ) : Fin N ↪o Fin (N + 1) :=
  ⟨⟨Fin.castSucc, Fin.castSucc_injective N⟩, fun {_ _} => Iff.rfl⟩

private noncomputable def stellarBig {N : ℕ} (T : Finset (Finset (Fin N))) (α : Finset (Fin N)) :
    Finset (Finset (Fin (N + 1))) :=
  let T_emb := T.image (Finset.image Fin.castSucc)
  let α_emb := α.image Fin.castSucc
  univ.filter fun ρ => ρ.Nonempty ∧
    ((Fin.last N ∉ ρ ∧ ρ ∈ T_emb) ∨
     (Fin.last N ∈ ρ ∧ (ρ.erase (Fin.last N) ∪ α_emb) ∈ T_emb))

private noncomputable def stellarSubdiv {N : ℕ} (T : Finset (Finset (Fin N))) (α : Finset (Fin N)) :
    Finset (Finset (Fin (N + 1))) :=
  let T_emb := T.image (Finset.image Fin.castSucc)
  let α_emb := α.image Fin.castSucc
  univ.filter fun ρ => ρ.Nonempty ∧
    ((Fin.last N ∉ ρ ∧ ρ ∈ T_emb ∧ ¬ α_emb ⊆ ρ) ∨
     (Fin.last N ∈ ρ ∧ ¬ α_emb ⊆ ρ.erase (Fin.last N) ∧ (ρ.erase (Fin.last N) ∪ α_emb) ∈ T_emb))

private lemma mem_stellarSubdiv {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    {ρ : Finset (Fin (N + 1))} :
    ρ ∈ stellarSubdiv T α ↔ ρ.Nonempty ∧
      ((Fin.last N ∉ ρ ∧ ρ ∈ T.image (Finset.image Fin.castSucc) ∧ ¬ α.image Fin.castSucc ⊆ ρ) ∨
       (Fin.last N ∈ ρ ∧ ¬ α.image Fin.castSucc ⊆ ρ.erase (Fin.last N) ∧
        (ρ.erase (Fin.last N) ∪ α.image Fin.castSucc) ∈ T.image (Finset.image Fin.castSucc))) := by
  simp only [stellarSubdiv, mem_filter, mem_univ, true_and]

private lemma last_notMem_image_castSucc {N : ℕ} (σ : Finset (Fin N)) :
    Fin.last N ∉ σ.image Fin.castSucc := by
  intro h; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
  exact (Fin.castSucc_lt_last u).ne hu

private lemma isSimp_image_castSucc {N : ℕ} {T : Finset (Finset (Fin N))} (hT : IsSimp T) :
    IsSimp (T.image (Finset.image Fin.castSucc)) := by
  intro ρ hρ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hρ
  refine ⟨(hT σ hσ).1.image _, fun τ hτ hτne => ?_⟩
  let σ' := σ.filter fun u => Fin.castSucc u ∈ τ
  have hσ'img : σ'.image Fin.castSucc = τ := by
    ext w; simp only [Finset.mem_image, σ', Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
    · intro hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hτ hw); exact ⟨u, ⟨hu, hw⟩, rfl⟩
  have hσ'ne : σ'.Nonempty := by
    obtain ⟨w, hw⟩ := hτne; rw [← hσ'img] at hw
    obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hw; exact ⟨u, hu⟩
  exact Finset.mem_image.mpr ⟨σ', (hT σ hσ).2 σ' (Finset.filter_subset _ _) hσ'ne, hσ'img⟩

private lemma isSimp_stellarSubdiv {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hT : IsSimp T) (hαne : α.Nonempty) : IsSimp (stellarSubdiv T α) := by
  have hTe := isSimp_image_castSucc hT
  intro ρ hρ
  simp only [stellarSubdiv, mem_filter, mem_univ, true_and] at hρ
  refine ⟨hρ.1, fun τ hτρ hτne => ?_⟩
  simp only [stellarSubdiv, mem_filter, mem_univ, true_and]
  refine ⟨hτne, ?_⟩
  rcases hρ.2 with ⟨hv, hρT, hna⟩ | ⟨hv, hna, hρT⟩
  · left
    exact ⟨fun h => hv (hτρ h), (hTe ρ hρT).2 τ hτρ hτne, fun h => hna (h.trans hτρ)⟩
  · by_cases hvτ : Fin.last N ∈ τ
    · right
      have her : τ.erase (Fin.last N) ⊆ ρ.erase (Fin.last N) := Finset.erase_subset_erase _ hτρ
      refine ⟨hvτ, fun h => hna (h.trans her),
        (hTe _ hρT).2 _ (Finset.union_subset_union_left her)
          (Finset.Nonempty.mono Finset.subset_union_right (hαne.image _))⟩
    · left
      have hτsub : τ ⊆ ρ.erase (Fin.last N) := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ ha), hτρ ha⟩
      exact ⟨hvτ, (hTe _ hρT).2 τ (hτsub.trans Finset.subset_union_left) hτne, fun h => hna (h.trans hτsub)⟩

private lemma stellar_Q_iff {n r m N : ℕ} {Sj : Finset (Finset (Fin m))} {fj : Fin m → BaseV n r}
    (Q : ∀ M, Finset (Finset (Fin M)) → (Fin M → BaseV n r ⊕ Option (Fin m)) → Prop)
    (hQ1 : ∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) (T : Finset (Finset (Fin N1)))
      (G1 : Fin N1 → BaseV n r ⊕ Option (Fin m)) (G2 : Fin N2 → BaseV n r ⊕ Option (Fin m)),
      (∀ σ ∈ T, σ.image G1 ∈ coneLj Sj fj) → (∀ u, G2 (ι u) = G1 u) →
      (Q N1 T G1 ↔ Q N2 (T.image (Finset.image ι)) G2))
    (hQ2 : ∀ {M} (T : Finset (Finset (Fin M))) (G : Fin M → BaseV n r ⊕ Option (Fin m)) σ τ,
      IsValid Sj fj T G → σ ∈ T → τ ∈ T → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q M T G ↔ Q M ((T.erase σ).erase τ) G))
    (T : Finset (Finset (Fin N))) (α : Finset (Fin N)) (hT : IsSimp T) (hα : α ∈ T)
    (u0 : Fin N) (hu0 : u0 ∈ α)
    (G : Fin N → BaseV n r ⊕ Option (Fin m)) (hG : ∀ σ ∈ T, σ.image G ∈ coneLj Sj fj) :
    let G' : Fin (N + 1) → BaseV n r ⊕ Option (Fin m) := Fin.snoc G (G u0)
    Q N T G ↔ Q (N + 1) (stellarSubdiv T α) G' := by
  intro G'
  let v := Fin.last N
  let u0' := Fin.castSucc u0
  let T_emb := T.image (Finset.image Fin.castSucc)
  let α_emb := α.image Fin.castSucc
  have hTe : IsSimp T_emb := isSimp_image_castSucc hT
  have hαne : α_emb.Nonempty := ⟨u0', Finset.mem_image_of_mem _ hu0⟩
  have hG'_cast : ∀ u, G' (Fin.castSucc u) = G u := fun u => by simp [G']
  have hG'_last : G' v = G u0 := by simp [G', v]
  have hG'_emb : ∀ ρ ∈ T_emb, ρ.image G' ∈ coneLj Sj fj := by
    intro ρ hρ; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hρ
    have heq : (σ.image Fin.castSucc).image G' = σ.image G := by
      rw [Finset.image_image]; exact Finset.image_congr fun u _ => hG'_cast u
    rw [heq]; exact hG σ hσ
  have hbig_valid : IsValid Sj fj (stellarBig T α) G' := by
    intro ρ hρ
    simp only [stellarBig, mem_filter, mem_univ, true_and] at hρ
    refine ⟨hρ.1, fun τ hτρ hτne => ?_, ?_⟩
    · simp only [stellarBig, mem_filter, mem_univ, true_and]
      refine ⟨hτne, ?_⟩
      rcases hρ.2 with ⟨hv, hρT⟩ | ⟨hv, hρT⟩
      · exact Or.inl ⟨fun h => hv (hτρ h), (hTe ρ hρT).2 τ hτρ hτne⟩
      · by_cases hvτ : v ∈ τ
        · exact Or.inr ⟨hvτ, (hTe _ hρT).2 _ (Finset.union_subset_union_left (Finset.erase_subset_erase _ hτρ))
            (Finset.Nonempty.mono Finset.subset_union_right hαne)⟩
        · have hτsub : τ ⊆ ρ.erase v := fun a ha => Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ ha), hτρ ha⟩
          exact Or.inl ⟨hvτ, (hTe _ hρT).2 τ (hτsub.trans Finset.subset_union_left) hτne⟩
    · rcases hρ.2 with ⟨_, hρT⟩ | ⟨hv, hρT⟩
      · exact hG'_emb ρ hρT
      · refine coneLj_down (hG'_emb _ hρT) ?_ (hρ.1.image G')
        intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        by_cases hwv : w = v
        · subst hwv
          refine Finset.mem_image.mpr ⟨u0', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu0), ?_⟩
          rw [hG'_cast, hG'_last]
        · exact Finset.mem_image_of_mem G' (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩))
  -- Step 1: Q N T G <-> Q (N+1) T_emb G'
  have h1 : Q N T G ↔ Q (N + 1) T_emb G' := hQ1 (castSuccEmb N) T G G' hG hG'_cast
  -- Step 2: stellarBig -> T_emb via x = u0' and S1 = {τ ∈ stellarBig | v ∈ τ ∧ u0' ∉ τ}
  let S1 := (stellarBig T α).filter fun τ => v ∈ τ ∧ u0' ∉ τ
  have hcol1 := batch_collapse_Q Q hQ2 G' S1.card (stellarBig T α) S1 u0' rfl hbig_valid
    (Finset.filter_subset _ _)
    (fun τ hτ => by
      obtain ⟨hτB, hvτ, hu0'τ⟩ := Finset.mem_filter.mp hτ
      have hτB' := (Finset.mem_filter.mp hτB).2
      have hρT : (τ.erase v ∪ α_emb) ∈ T_emb := by
        rcases hτB'.2 with ⟨hnv, _⟩ | ⟨_, h⟩
        · exact absurd hvτ hnv
        · exact h
      have hne_vu : u0' ≠ v := (Fin.castSucc_lt_last u0).ne
      have her : (insert u0' τ).erase v = insert u0' (τ.erase v) := Finset.erase_insert_of_ne hne_vu
      have hunion : insert u0' (τ.erase v) ∪ α_emb = τ.erase v ∪ α_emb := by
        ext a; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | ha) | ha)
          · exact Or.inr (Finset.mem_image_of_mem _ hu0)
          · exact Or.inl ha
          · exact Or.inr ha
        · rintro (ha | ha)
          · exact Or.inl (Or.inr ha)
          · exact Or.inr ha
      refine ⟨hu0'τ, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
      simp only [stellarBig, mem_filter, mem_univ, true_and]
      exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨Finset.mem_insert_of_mem hvτ, by rw [her, hunion]; exact hρT⟩⟩)
    (fun τ hτ ρ hρ hτρ => by
      have hvρ : v ∈ ρ := hτρ.1 (Finset.mem_filter.mp hτ).2.1
      by_cases hu0'ρ : u0' ∈ ρ
      · right
        let τ0 := ρ.erase u0'
        have hne_vu : u0' ≠ v := (Fin.castSucc_lt_last u0).ne
        have hvτ0 : v ∈ τ0 := Finset.mem_erase.mpr ⟨hne_vu.symm, hvρ⟩
        have hτ0B : τ0 ∈ stellarBig T α := (hbig_valid ρ hρ).2.1 τ0 (Finset.erase_subset _ _) ⟨v, hvτ0⟩
        exact Finset.mem_image.mpr ⟨τ0, Finset.mem_filter.mpr ⟨hτ0B, hvτ0, Finset.notMem_erase _ _⟩,
          Finset.insert_erase hu0'ρ⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hvρ, hu0'ρ⟩))
  have hset1 : stellarBig T α \ (S1 ∪ S1.image (insert u0')) = T_emb := by
    ext ρ
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S1, Finset.mem_filter]
    constructor
    · rintro ⟨hρB, hnot⟩
      have hρB' := (Finset.mem_filter.mp hρB).2
      rcases hρB'.2 with ⟨_, hρT⟩ | ⟨hvρ, _⟩
      · exact hρT
      · exfalso
        by_cases hu0'ρ : u0' ∈ ρ
        · have hne_vu : u0' ≠ v := (Fin.castSucc_lt_last u0).ne
          have hvτ0 : v ∈ ρ.erase u0' := Finset.mem_erase.mpr ⟨hne_vu.symm, hvρ⟩
          have hτ0B : ρ.erase u0' ∈ stellarBig T α :=
            (hbig_valid ρ hρB).2.1 (ρ.erase u0') (Finset.erase_subset _ _) ⟨v, hvτ0⟩
          exact hnot (Or.inr ⟨ρ.erase u0', ⟨hτ0B, hvτ0, Finset.notMem_erase _ _⟩, Finset.insert_erase hu0'ρ⟩)
        · exact hnot (Or.inl ⟨hρB, hvρ, hu0'ρ⟩)
    · intro hρT
      have hnv : v ∉ ρ := by
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hρT; exact last_notMem_image_castSucc σ
      refine ⟨Finset.mem_filter.mpr ⟨mem_univ _, (hTe ρ hρT).1, Or.inl ⟨hnv, hρT⟩⟩, ?_⟩
      rintro (⟨_, hv, _⟩ | ⟨τ, ⟨_, hv, _⟩, rfl⟩)
      · exact hnv hv
      · exact hnv (Finset.mem_insert_of_mem hv)
  rw [hset1] at hcol1
  -- Step 3: stellarBig -> stellarSubdiv via x = v and S2 = {τ ∈ T_emb | α_emb ⊆ τ}
  let S2 := T_emb.filter fun τ => α_emb ⊆ τ
  have hcol2 := batch_collapse_Q Q hQ2 G' S2.card (stellarBig T α) S2 v rfl hbig_valid
    (fun τ hτ => by
      obtain ⟨hτT, _⟩ := Finset.mem_filter.mp hτ
      have hnv : v ∉ τ := by obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hτT; exact last_notMem_image_castSucc σ
      exact Finset.mem_filter.mpr ⟨mem_univ _, (hTe τ hτT).1, Or.inl ⟨hnv, hτT⟩⟩)
    (fun τ hτ => by
      obtain ⟨hτT, hατ⟩ := Finset.mem_filter.mp hτ
      have hnv : v ∉ τ := by obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hτT; exact last_notMem_image_castSucc σ
      refine ⟨hnv, ?_, fun h => by
        obtain ⟨σ, _, hσeq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
        exact last_notMem_image_castSucc σ (hσeq ▸ Finset.mem_insert_self _ _)⟩
      simp only [stellarBig, mem_filter, mem_univ, true_and]
      refine ⟨Finset.insert_nonempty _ _, Or.inr ⟨Finset.mem_insert_self _ _, ?_⟩⟩
      rw [Finset.erase_insert hnv, Finset.union_eq_left.mpr hατ]; exact hτT)
    (fun τ hτ ρ hρ hτρ => by
      have hατ := (Finset.mem_filter.mp hτ).2
      have hαρ : α_emb ⊆ ρ := hατ.trans hτρ.1
      have hρB' := (Finset.mem_filter.mp hρ).2
      rcases hρB'.2 with ⟨_, hρT⟩ | ⟨hvρ, hρT⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρT, hαρ⟩)
      · right
        have hnv_α : v ∉ α_emb := last_notMem_image_castSucc α
        have hαer : α_emb ⊆ ρ.erase v := fun a ha =>
          Finset.mem_erase.mpr ⟨fun h => hnv_α (h ▸ ha), hαρ ha⟩
        have herT : ρ.erase v ∈ T_emb := by
          rwa [Finset.union_eq_left.mpr hαer] at hρT
        exact Finset.mem_image.mpr ⟨ρ.erase v, Finset.mem_filter.mpr ⟨herT, hαer⟩, Finset.insert_erase hvρ⟩)
  have hset2 : stellarBig T α \ (S2 ∪ S2.image (insert v)) = stellarSubdiv T α := by
    ext ρ
    simp only [Finset.mem_sdiff, Finset.mem_union, S2, Finset.mem_filter,
      stellarBig, stellarSubdiv, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hρne, ⟨hnv, hρT⟩ | ⟨hvρ, hρT⟩⟩, hnot⟩
      · refine ⟨hρne, Or.inl ⟨hnv, hρT, fun h => hnot (Or.inl ⟨hρT, h⟩)⟩⟩
      · refine ⟨hρne, Or.inr ⟨hvρ, fun h => ?_, hρT⟩⟩
        have herT : ρ.erase v ∈ T_emb := by rwa [Finset.union_eq_left.mpr h] at hρT
        exact hnot (Or.inr (Finset.mem_image.mpr ⟨ρ.erase v, Finset.mem_filter.mpr ⟨herT, h⟩, Finset.insert_erase hvρ⟩))
    · rintro ⟨hρne, ⟨hnv, hρT, hna⟩ | ⟨hvρ, hna, hρT⟩⟩
      · refine ⟨⟨hρne, Or.inl ⟨hnv, hρT⟩⟩, ?_⟩
        rintro (⟨_, h⟩ | himg)
        · exact hna h
        · obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp himg
          exact hnv (Finset.mem_insert_self _ _)
      · refine ⟨⟨hρne, Or.inr ⟨hvρ, hρT⟩⟩, ?_⟩
        rintro (⟨hρT', _⟩ | himg)
        · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hρT'
          exact last_notMem_image_castSucc σ hvρ
        · obtain ⟨τ, hτF, rfl⟩ := Finset.mem_image.mp himg
          obtain ⟨hτT, hατ⟩ := Finset.mem_filter.mp hτF
          have hnv : v ∉ τ := by obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hτT; exact last_notMem_image_castSucc σ
          rw [Finset.erase_insert hnv] at hna
          exact hna hατ
  rw [hset2] at hcol2
  exact h1.trans (hcol1.symm.trans hcol2)

/-! ### Geometric realization of a simplicial complex and stellar bijection -/

private def RealC {N : ℕ} (T : Finset (Finset (Fin N))) : Set (Fin N → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin N) ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ}

private noncomputable def stellarFwdFun {N : ℕ} (α : Finset (Fin N)) (x' : Fin (N + 1) → ℝ) (u : Fin N) : ℝ :=
  x' (Fin.castSucc u) + if u ∈ α then x' (Fin.last N) / (#α : ℝ) else 0

private noncomputable def stellarBwdFun {N : ℕ} (α : Finset (Fin N)) (hαne : α.Nonempty)
    (x : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  let lam := α.inf' hαne x
  Fin.snoc (fun u => if u ∈ α then x u - lam else x u) ((#α : ℝ) * lam)

private lemma stellarFwd_mem {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hαne : α.Nonempty) {x' : Fin (N + 1) → ℝ} (hx' : x' ∈ RealC (stellarSubdiv T α)) :
    stellarFwdFun α x' ∈ RealC T := by
  have hcard_pos : (0 : ℝ) < (#α : ℝ) := Nat.cast_pos.mpr hαne.card_pos
  have hcard_ne : (#α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  obtain ⟨hx's, ρ, hρS, hρx⟩ := hx'
  refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
  · unfold stellarFwdFun
    refine add_nonneg (hx's.1 _) ?_
    split_ifs
    · exact div_nonneg (hx's.1 _) (le_of_lt hcard_pos)
    · exact le_rfl
  · simp only [stellarFwdFun, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hmul : (#α : ℝ) * (x' (Fin.last N) / (#α : ℝ)) = x' (Fin.last N) := by field_simp [hcard_ne]
    rw [hmul, ← Fin.sum_univ_castSucc]
    exact hx's.2
  · simp only [stellarSubdiv, mem_filter, mem_univ, true_and] at hρS
    rcases hρS.2 with ⟨hv, hρT, _⟩ | ⟨_, _, hρT⟩
    · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
      refine ⟨σ, hσT, fun u hu => ?_⟩
      have hlast0 : x' (Fin.last N) = 0 :=
        le_antisymm (not_lt.mp fun h => hv (hρx _ h)) (hx's.1 _)
      unfold stellarFwdFun at hu
      rw [hlast0, zero_div, ite_self, add_zero] at hu
      obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp (hρx _ hu)
      exact (Fin.castSucc_injective N heq) ▸ hu'σ
    · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
      refine ⟨σ, hσT, fun u hu => ?_⟩
      have hmem : Fin.castSucc u ∈ ρ.erase (Fin.last N) ∪ α.image Fin.castSucc := by
        unfold stellarFwdFun at hu
        by_cases huα : u ∈ α
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ huα)
        · rw [if_neg huα, add_zero] at hu
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last u).ne, hρx _ hu⟩)
      rw [← hσeq] at hmem
      obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp hmem
      exact (Fin.castSucc_injective N heq) ▸ hu'σ

private lemma stellarBwd_mem {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hT : IsSimp T) (hαne : α.Nonempty) {x : Fin N → ℝ} (hx : x ∈ RealC T) :
    stellarBwdFun α hαne x ∈ RealC (stellarSubdiv T α) := by
  obtain ⟨hxs, σ, hσT, hσx⟩ := hx
  let lam := α.inf' hαne x
  have hlam0 : 0 ≤ lam := Finset.le_inf' _ _ fun u _ => hxs.1 u
  have hlam_le : ∀ u ∈ α, lam ≤ x u := fun u hu => Finset.inf'_le _ hu
  refine ⟨⟨fun w => ?_, ?_⟩, ?_⟩
  · refine Fin.lastCases ?_ ?_ w
    · simp only [stellarBwdFun, Fin.snoc_last]
      exact mul_nonneg (Nat.cast_nonneg _) hlam0
    · intro u; simp only [stellarBwdFun, Fin.snoc_castSucc]
      split_ifs with hu
      · linarith [hlam_le u hu]
      · exact hxs.1 u
  · rw [Fin.sum_univ_castSucc]
    simp only [stellarBwdFun, Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit : ∑ u : Fin N, (if u ∈ α then x u - lam else x u) =
        (∑ u : Fin N, x u) - (#α : ℝ) * lam := by
      have h1 : ∀ u : Fin N, (if u ∈ α then x u - lam else x u) = x u - if u ∈ α then lam else 0 := by
        intro u; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hxs.2]; ring
  · obtain ⟨u0, hu0α, hu0eq⟩ := Finset.exists_mem_eq_inf' hαne x
    by_cases hlam_pos : 0 < lam
    · have hασ : α ⊆ σ := fun u hu => hσx u (lt_of_lt_of_le hlam_pos (hlam_le u hu))
      let ρ := insert (Fin.last N) ((σ.erase u0).image Fin.castSucc)
      refine ⟨ρ, ?_, fun w hw => ?_⟩
      · simp only [stellarSubdiv, mem_filter, mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩⟩
        · rw [Finset.erase_insert (last_notMem_image_castSucc _)]
          intro hsub
          have hmem := hsub (Finset.mem_image_of_mem Fin.castSucc hu0α)
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
          exact (Finset.ne_of_mem_erase hu) (Fin.castSucc_injective N heq)
        · rw [Finset.erase_insert (last_notMem_image_castSucc _)]
          have hun : (σ.erase u0).image Fin.castSucc ∪ α.image Fin.castSucc = σ.image Fin.castSucc := by
            rw [← Finset.image_union]; congr 1
            ext u; simp only [Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (⟨_, hu⟩ | hu); exact hu; exact hασ hu
            · intro hu; by_cases h : u = u0; exact Or.inr (h ▸ hu0α); exact Or.inl ⟨h, hu⟩
          rw [hun]; exact Finset.mem_image_of_mem _ hσT
      · refine Fin.lastCases (fun _ => Finset.mem_insert_self _ _) (fun u hu => ?_) w hw
        simp only [stellarBwdFun, Fin.snoc_castSucc] at hu
        have hu_ne : u ≠ u0 := by
          intro h; subst h; rw [if_pos hu0α, hu0eq] at hu; linarith
        have hxu : 0 < x u := by
          by_cases huα : u ∈ α
          · rw [if_pos huα] at hu; linarith
          · rw [if_neg huα] at hu; exact hu
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu_ne, hσx u hxu⟩))
    · have hlam_z : lam = 0 := le_antisymm (not_lt.mp hlam_pos) hlam0
      have hxu0 : x u0 = 0 := hu0eq.symm.trans hlam_z
      let σ' := σ.filter fun u => 0 < x u
      have hσ'ne : σ'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∀ u : Fin N, x u = 0 := fun u => by
          by_contra hne
          have hpos : 0 < x u := lt_of_le_of_ne (hxs.1 u) (Ne.symm hne)
          have hmem : u ∈ σ' := Finset.mem_filter.mpr ⟨hσx u hpos, hpos⟩
          rw [hempty] at hmem; simp at hmem
        have : ∑ u : Fin N, x u = 0 := Finset.sum_eq_zero fun u _ => hzero u
        linarith [hxs.2]
      have hσ'T : σ' ∈ T := (hT σ hσT).2 σ' (Finset.filter_subset _ _) hσ'ne
      refine ⟨σ'.image Fin.castSucc, ?_, fun w hw => ?_⟩
      · simp only [stellarSubdiv, mem_filter, mem_univ, true_and]
        refine ⟨hσ'ne.image _, Or.inl ⟨last_notMem_image_castSucc _, Finset.mem_image_of_mem _ hσ'T, ?_⟩⟩
        intro hsub
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem Fin.castSucc hu0α))
        have hu' := Finset.mem_filter.mp hu
        have : u = u0 := Fin.castSucc_injective N heq
        subst this; linarith
      · refine Fin.lastCases (fun hl => ?_) (fun u hu => ?_) w hw
        · simp only [stellarBwdFun, Fin.snoc_last] at hl; linarith [show (#α : ℝ) * lam = 0 by rw [hlam_z, mul_zero]]
        · simp only [stellarBwdFun, Fin.snoc_castSucc] at hu
          have hxu : 0 < x u := by
            by_cases huα : u ∈ α
            · rw [if_pos huα] at hu; linarith
            · rw [if_neg huα] at hu; exact hu
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hσx u hxu, hxu⟩)

private lemma stellarFwd_bwd {N : ℕ} (α : Finset (Fin N)) (hαne : α.Nonempty) (x : Fin N → ℝ) :
    stellarFwdFun α (stellarBwdFun α hαne x) = x := by
  have hcard_ne : (#α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hαne.card_pos)
  funext u
  simp only [stellarFwdFun, stellarBwdFun, Fin.snoc_castSucc, Fin.snoc_last]
  split_ifs
  · field_simp [hcard_ne]; ring
  · ring

private lemma stellarBwd_fwd {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hαne : α.Nonempty) {x' : Fin (N + 1) → ℝ} (hx' : x' ∈ RealC (stellarSubdiv T α)) :
    stellarBwdFun α hαne (stellarFwdFun α x') = x' := by
  have hcard_ne : (#α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hαne.card_pos)
  obtain ⟨hx's, ρ, hρS, hρx⟩ := hx'
  have hna : ¬ α.image Fin.castSucc ⊆ ρ := by
    simp only [stellarSubdiv, mem_filter, mem_univ, true_and] at hρS
    rcases hρS.2 with ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact h
    · intro hsub; apply h; intro a ha
      exact Finset.mem_erase.mpr ⟨fun heq => last_notMem_image_castSucc α (heq ▸ ha), hsub ha⟩
  obtain ⟨w0, hw0α, hw0ρ⟩ := Finset.not_subset.mp hna
  obtain ⟨u0, hu0α, rfl⟩ := Finset.mem_image.mp hw0α
  have hx'u0 : x' (Fin.castSucc u0) = 0 :=
    le_antisymm (not_lt.mp fun h => hw0ρ (hρx _ h)) (hx's.1 _)
  have hlam : α.inf' hαne (stellarFwdFun α x') = x' (Fin.last N) / (#α : ℝ) := by
    apply le_antisymm
    · refine (Finset.inf'_le (f := stellarFwdFun α x') hu0α).trans_eq ?_
      simp [stellarFwdFun, hu0α, hx'u0]
    · refine Finset.le_inf' _ _ fun u hu => ?_
      simp only [stellarFwdFun, if_pos hu]
      linarith [hx's.1 (Fin.castSucc u)]
  funext w
  refine Fin.lastCases ?_ (fun u => ?_) w
  · simp only [stellarBwdFun, Fin.snoc_last, hlam]; field_simp [hcard_ne]
  · simp only [stellarBwdFun, Fin.snoc_castSucc, hlam, stellarFwdFun]
    split_ifs <;> ring

private lemma stellarFwd_bij {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hT : IsSimp T) (hαne : α.Nonempty) :
    Bijective (fun x' : ↥(RealC (stellarSubdiv T α)) =>
      (⟨stellarFwdFun α x'.1, stellarFwd_mem hαne x'.2⟩ : ↥(RealC T))) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => ⟨stellarBwdFun α hαne x.1, stellarBwd_mem hT hαne x.2⟩,
     fun x' => Subtype.ext (stellarBwd_fwd hαne x'.2),
     fun x => Subtype.ext (stellarFwd_bwd α hαne x.1)⟩

private noncomputable def baryPsi {n N : ℕ} (ψ : Fin N → BaseO n → ℝ) (α : Finset (Fin N)) (a : BaseO n) : ℝ :=
  (1 / (#α : ℝ)) * ∑ u ∈ α, ψ u a

private lemma stellar_hPsi_eq {n N : ℕ} (α : Finset (Fin N)) (ψ : Fin N → BaseO n → ℝ)
    (x' : Fin (N + 1) → ℝ) (a : BaseO n) :
    ∑ w : Fin (N + 1), x' w * (Fin.snoc ψ (baryPsi ψ α) : Fin (N + 1) → BaseO n → ℝ) w a =
    ∑ u : Fin N, stellarFwdFun α x' u * ψ u a := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, baryPsi, stellarFwdFun, add_mul, Finset.sum_add_distrib]
  congr 1
  have h1 : ∑ u : Fin N, (if u ∈ α then x' (Fin.last N) / (#α : ℝ) else 0) * ψ u a =
      ∑ u ∈ α, (x' (Fin.last N) / (#α : ℝ)) * ψ u a := by
    rw [← Finset.sum_subset (subset_univ α)]
    · exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
    · intro u _ hu; rw [if_neg hu, zero_mul]
  rw [h1, ← Finset.mul_sum]; ring

/-! ### Part 4: Barycentric subdivision via descending stellar subdivisions -/

/-- State bundled during subdivisions of (Sk, fk, ψk, hΨk). -/
private structure SubState (n r m : ℕ) (Sk : Finset (Finset (Fin m))) (fk : Fin m → BaseV n r)
    (hΨk : C(↥(RealC Sk), ↥(simpB n))) where
  N : ℕ
  T : Finset (Finset (Fin N))
  f : Fin N → BaseV n r
  ψ : Fin N → BaseO n → ℝ
  hT : IsSimp T
  hfW : ∀ σ ∈ T, σ.image f ∈ wedgeW n r
  hψ0 : ∀ σ ∈ T, ∃ a, ∀ u ∈ σ, ψ u a = 0
  φ : ↥(RealC T) → ↥(RealC Sk)
  hφ_bij : Bijective φ
  hΨ_eq : ∀ x a, (hΨk (φ x)).1 a = ∑ u, x.1 u * ψ u a
  hsupp : ∀ x : ↥(RealC T), ∀ w, 0 < x.1 w → ∃ u : Fin m, 0 < (φ x).1 u ∧ fk u = f w
  hQ : ∀ (Sj : Finset (Finset (Fin m))) (fj : Fin m → BaseV n r)
      (Q : ∀ M, Finset (Finset (Fin M)) → (Fin M → BaseV n r ⊕ Option (Fin m)) → Prop),
      (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) C G1 G2, (∀ σ ∈ C, σ.image G1 ∈ coneLj Sj fj) → (∀ u, G2 (ι u) = G1 u) →
        (Q N1 C G1 ↔ Q N2 (C.image (Finset.image ι)) G2)) →
      (∀ {M} C G σ τ, IsValid Sj fj C G → σ ∈ C → τ ∈ C → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (Q M C G ↔ Q M ((C.erase σ).erase τ) G)) →
      (Q N T (inl ∘ f) ↔ Q m Sk (inl ∘ fk))

private noncomputable def stellarState {n r m : ℕ} {Sk : Finset (Finset (Fin m))} {fk : Fin m → BaseV n r}
    {hΨk : C(↥(RealC Sk), ↥(simpB n))}
    (st : SubState n r m Sk fk hΨk) (α : Finset (Fin st.N)) (hα : α ∈ st.T) :
    SubState n r m Sk fk hΨk :=
  let hαne : α.Nonempty := (st.hT α hα).1
  let u0 : Fin st.N := Classical.choose hαne
  let hu0 : u0 ∈ α := Classical.choose_spec hαne
  let T' := stellarSubdiv st.T α
  let f' : Fin (st.N + 1) → BaseV n r := Fin.snoc st.f (st.f u0)
  let ψ' : Fin (st.N + 1) → BaseO n → ℝ := Fin.snoc st.ψ (baryPsi st.ψ α)
  let fwd : ↥(RealC T') → ↥(RealC st.T) := fun x' => ⟨stellarFwdFun α x'.1, stellarFwd_mem hαne x'.2⟩
  { N := st.N + 1
    T := T'
    f := f'
    ψ := ψ'
    hT := isSimp_stellarSubdiv st.hT hαne
    hfW := fun ρ hρ => by
      simp only [T', stellarSubdiv, mem_filter, mem_univ, true_and] at hρ
      rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨_, _, hρT⟩
      · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
        have heq : (σ.image Fin.castSucc).image f' = σ.image st.f := by
          rw [Finset.image_image]; exact Finset.image_congr fun u _ => by simp [f']
        rw [heq]; exact st.hfW σ hσT
      · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
        refine wedgeW_down (st.hfW σ hσT) ?_ (hρ.1.image f')
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        by_cases hwv : w = Fin.last st.N
        · subst hwv
          have hu0σ : u0 ∈ σ := by
            have hm : Fin.castSucc u0 ∈ ρ.erase (Fin.last st.N) ∪ α.image Fin.castSucc :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu0)
            rw [← hσeq] at hm
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
            exact Fin.castSucc_injective _ heq ▸ hu
          simpa [f', Fin.snoc_last] using Finset.mem_image_of_mem st.f hu0σ
        · have hm : w ∈ ρ.erase (Fin.last st.N) ∪ α.image Fin.castSucc :=
            Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)
          rw [← hσeq] at hm
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
          simpa [f', Fin.snoc_castSucc] using Finset.mem_image_of_mem st.f hu
    hψ0 := fun ρ hρ => by
      simp only [T', stellarSubdiv, mem_filter, mem_univ, true_and] at hρ
      rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨_, _, hρT⟩
      · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
        obtain ⟨a, ha⟩ := st.hψ0 σ hσT
        refine ⟨a, fun w hw => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        simpa [ψ', Fin.snoc_castSucc] using ha u hu
      · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
        obtain ⟨a, ha⟩ := st.hψ0 σ hσT
        refine ⟨a, fun w hw => ?_⟩
        by_cases hwv : w = Fin.last st.N
        · subst hwv
          simp only [ψ', Fin.snoc_last, baryPsi]
          have hzero : ∀ u ∈ α, st.ψ u a = 0 := fun u hu => by
            have hm : Fin.castSucc u ∈ ρ.erase (Fin.last st.N) ∪ α.image Fin.castSucc :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
            rw [← hσeq] at hm
            obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hm
            exact ha u (Fin.castSucc_injective _ heq ▸ hu')
          rw [Finset.sum_eq_zero hzero, mul_zero]
        · have hm : w ∈ ρ.erase (Fin.last st.N) ∪ α.image Fin.castSucc :=
            Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)
          rw [← hσeq] at hm
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
          simpa [ψ', Fin.snoc_castSucc] using ha u hu
    φ := st.φ ∘ fwd
    hφ_bij := st.hφ_bij.comp (stellarFwd_bij st.hT hαne)
    hΨ_eq := fun x' a => by
      change (hΨk (st.φ (fwd x'))).1 a = _
      rw [st.hΨ_eq (fwd x') a, ← stellar_hPsi_eq α st.ψ x'.1 a]
    hsupp := fun x' w hw => by
      refine Fin.lastCases (fun hlast => ?_) (fun u hu => ?_) w hw
      · have hpos : 0 < (fwd x').1 u0 := by
          change 0 < stellarFwdFun α x'.1 u0
          unfold stellarFwdFun
          rw [if_pos hu0]
          have h1 : 0 ≤ x'.1 (Fin.castSucc u0) := x'.2.1.1 _
          have h2 : 0 < x'.1 (Fin.last st.N) / (#α : ℝ) :=
            div_pos hlast (Nat.cast_pos.mpr hαne.card_pos)
          linarith
        obtain ⟨uk, huk, heq⟩ := st.hsupp (fwd x') u0 hpos
        exact ⟨uk, huk, by simpa [f', Fin.snoc_last] using heq⟩
      · have hpos : 0 < (fwd x').1 u := by
          change 0 < stellarFwdFun α x'.1 u
          unfold stellarFwdFun
          have h2 : 0 ≤ (if u ∈ α then x'.1 (Fin.last st.N) / (#α : ℝ) else 0) := by
            split_ifs
            · exact div_nonneg (x'.2.1.1 _) (Nat.cast_nonneg _)
            · exact le_rfl
          linarith
        obtain ⟨uk, huk, heq⟩ := st.hsupp (fwd x') u hpos
        exact ⟨uk, huk, by simpa [f', Fin.snoc_castSucc] using heq⟩
    hQ := fun Sj fj Q hQ1 hQ2 => by
      have hG : ∀ σ ∈ st.T, σ.image (inl ∘ st.f) ∈ coneLj Sj fj := fun σ hσ => by
        simp only [coneLj, mem_filter, mem_univ, true_and]
        refine ⟨(st.hT σ hσ).1.image _, Or.inl ?_⟩
        rw [← Finset.image_image]
        exact Finset.mem_image_of_mem _ (st.hfW σ hσ)
      have hstep := stellar_Q_iff Q hQ1 hQ2 st.T α st.hT hα u0 hu0 (inl ∘ st.f) hG
      have hf'_eq : Fin.snoc (inl ∘ st.f) ((inl ∘ st.f) u0) = (inl ∘ f' : Fin (st.N + 1) → BaseV n r ⊕ Option (Fin m)) := by
        funext w
        refine Fin.lastCases ?_ (fun u => ?_) w
        · simp [f', Fin.snoc_last]
        · simp [f', Fin.snoc_castSucc]
      rw [hf'_eq] at hstep
      exact hstep.symm.trans (st.hQ Sj fj Q hQ1 hQ2) }

/-- Geometric mesh of a complex (in the ℓ_∞ metric on BaseO n → ℝ). -/
private def MeshBound {n N : ℕ} (T : Finset (Finset (Fin N))) (ψ : Fin N → BaseO n → ℝ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ σ ∈ T, ∀ u ∈ σ, ∀ v ∈ σ, ∀ a : BaseO n, |ψ u a - ψ v a| ≤ D

private def CardBound {N : ℕ} (T : Finset (Finset (Fin N))) (M : ℕ) : Prop :=
  2 ≤ M ∧ ∀ σ ∈ T, #σ ≤ M

/-- Single barycentric subdivision step: contracts mesh by (M - 1) / M and preserves CardBound M. -/
private lemma barySubdiv_step {n r m : ℕ} {Sk : Finset (Finset (Fin m))} {fk : Fin m → BaseV n r}
    {hΨk : C(↥(RealC Sk), ↥(simpB n))}
    (st : SubState n r m Sk fk hΨk) {M : ℕ} {D : ℝ}
    (hM : CardBound st.T M) (hD : MeshBound st.T st.ψ D) :
    ∃ st' : SubState n r m Sk fk hΨk,
      CardBound st'.T M ∧ MeshBound st'.T st'.ψ ((((M : ℝ) - 1) / (M : ℝ)) * D) := by
  let Big : Finset (Finset (Fin st.N)) := st.T.filter fun α => 2 ≤ #α
  -- Invariant over a subset Done ⊆ Big that is upward-closed in st.T.
  let Inv (Done : Finset (Finset (Fin st.N))) (cur : SubState n r m Sk fk hΨk) : Prop :=
    ∃ (emb : Fin st.N → Fin cur.N) (face : Fin cur.N → Finset (Fin st.N)),
      Function.Injective emb ∧
      (∀ u, face (emb u) = {u}) ∧
      (∀ w, w ∉ (univ : Finset (Fin st.N)).image emb → face w ∈ Done) ∧
      (∀ w, (∃ ρ ∈ cur.T, w ∈ ρ) → ∀ a, cur.ψ w a = baryPsi st.ψ (face w) a) ∧
      (∀ ρ ∈ cur.T, (ρ.biUnion face) ∈ st.T) ∧
      (∀ ρ ∈ cur.T, ∀ w1 ∈ ρ, ∀ w2 ∈ ρ, face w1 ∈ Done → face w2 ∈ Done → face w1 ⊆ face w2 ∨ face w2 ⊆ face w1) ∧
      (∀ ρ ∈ cur.T, ∀ u : Fin st.N, emb u ∈ ρ → ∀ w ∈ ρ, face w ∈ Done → u ∈ face w) ∧
      (∀ α ∈ Big \ Done, α.image emb ∈ cur.T) ∧
      (∀ ρ ∈ cur.T, ∀ β ∈ Done, ¬ β.image emb ⊆ ρ) ∧
      (∀ w1 w2, (∃ ρ ∈ cur.T, w1 ∈ ρ) → (∃ ρ ∈ cur.T, w2 ∈ ρ) → face w1 = face w2 → w1 = w2)
  have hInv_init : Inv ∅ st := by
    refine ⟨id, fun u => {u}, injective_id, fun _ => rfl,
      fun w hw => absurd (Finset.mem_image_of_mem id (mem_univ w)) hw,
      fun w _ a => by simp [baryPsi],
      fun ρ hρ => by convert hρ; ext u; simp,
      fun _ _ _ _ _ _ h => by simp at h,
      fun _ _ _ _ _ _ h => by simp at h,
      fun α hα => by
        have hα' := (Finset.mem_sdiff.mp hα).1
        simpa using (Finset.mem_filter.mp hα').1,
      fun _ _ _ h => by simp at h,
      fun w1 w2 _ _ h => Finset.singleton_injective h⟩
  have hInv_step : ∀ (k : ℕ) (Done : Finset (Finset (Fin st.N))) (cur : SubState n r m Sk fk hΨk),
      Done ⊆ Big →
      (∀ β ∈ Done, ∀ γ ∈ st.T, β ⊂ γ → γ ∈ Done) →
      (Big \ Done).card = k →
      Inv Done cur →
      ∃ cur' : SubState n r m Sk fk hΨk, Inv Big cur' := by
    intro k
    induction k with
    | zero =>
      intro Done cur hDB _ hk hInv
      have hempty : Big \ Done = ∅ := Finset.card_eq_zero.mp hk
      have hBeq : Done = Big := Finset.Subset.antisymm hDB (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      subst hBeq; exact ⟨cur, hInv⟩
    | succ k ih =>
      intro Done cur hDB hup hk hInv
      have hne : (Big \ Done).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨α, hαRem, hαmax⟩ := Finset.exists_max_image (Big \ Done) Finset.card hne
      obtain ⟨hαBig, hαNotDone⟩ := Finset.mem_sdiff.mp hαRem
      obtain ⟨hαT, hαcard2⟩ := Finset.mem_filter.mp hαBig
      obtain ⟨emb, face, hemb_inj, hface_emb, hface_new, hpsi_bary, hbiU, hchainDD, horigD, hremIn, hnoDone, hface_inj⟩ := hInv
      have hαInCur : α.image emb ∈ cur.T := hremIn α hαRem
      let cur1 := stellarState cur (α.image emb) hαInCur
      let emb1 : Fin st.N → Fin (cur.N + 1) := Fin.castSucc ∘ emb
      let face1 : Fin (cur.N + 1) → Finset (Fin st.N) := Fin.snoc face α
      let Done1 := insert α Done
      have hcur1T : ∀ ρ : Finset (Fin cur1.N), ρ ∈ cur1.T ↔
          (ρ : Finset (Fin (cur.N + 1))).Nonempty ∧
          ((Fin.last cur.N ∉ (ρ : Finset (Fin (cur.N + 1))) ∧
            (ρ : Finset (Fin (cur.N + 1))) ∈ cur.T.image (Finset.image Fin.castSucc) ∧
            ¬ (α.image emb).image Fin.castSucc ⊆ (ρ : Finset (Fin (cur.N + 1)))) ∨
           (Fin.last cur.N ∈ (ρ : Finset (Fin (cur.N + 1))) ∧
            ¬ (α.image emb).image Fin.castSucc ⊆ (ρ : Finset (Fin (cur.N + 1))).erase (Fin.last cur.N) ∧
            ((ρ : Finset (Fin (cur.N + 1))).erase (Fin.last cur.N) ∪ (α.image emb).image Fin.castSucc) ∈
              cur.T.image (Finset.image Fin.castSucc))) :=
        fun ρ => mem_stellarSubdiv (ρ := ρ)
      have hcur1ψ : ∀ w : Fin (cur.N + 1), cur1.ψ w = (Fin.snoc cur.ψ (baryPsi cur.ψ (α.image emb)) : Fin (cur.N + 1) → BaseO n → ℝ) w :=
        fun _ => rfl
      have hup1 : ∀ β ∈ Done1, ∀ γ ∈ st.T, β ⊂ γ → γ ∈ Done1 := by
        intro β hβ γ hγ hβγ
        rcases Finset.mem_insert.mp hβ with rfl | hβD
        · apply Finset.mem_insert_of_mem
          have hγBig : γ ∈ Big := Finset.mem_filter.mpr ⟨hγ, by have := Finset.card_lt_card hβγ; omega⟩
          by_contra hγND
          have hle := hαmax γ (Finset.mem_sdiff.mpr ⟨hγBig, hγND⟩)
          have hlt := Finset.card_lt_card hβγ
          omega
        · exact Finset.mem_insert_of_mem (hup β hβD γ hγ hβγ)
      have hDone1_sub : Done1 ⊆ Big := Finset.insert_subset hαBig hDB
      have hcard1 : (Big \ Done1).card = k := by
        have heq : Big \ Done1 = (Big \ Done).erase α := by
          ext x; simp only [Done1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [heq, Finset.card_erase_of_mem hαRem, hk]; simp
      -- Prove Inv Done1 cur1
      have hInv1 : Inv Done1 cur1 := by
        refine ⟨emb1, face1, (Fin.castSucc_injective cur.N).comp hemb_inj,
          fun u => by simp [emb1, face1, Fin.snoc_castSucc, hface_emb u],
          fun w hw => ?_, fun w hw a => ?_, fun ρ hρ => ?_, fun ρ hρ w1 hw1 w2 hw2 h1 h2 => ?_,
          fun ρ hρ u hu w hw hwd => ?_, fun α' hα' => ?_, fun ρ hρ β hβ => ?_, fun w1 w2 hw1 hw2 heq => ?_⟩
        · refine Fin.lastCases (fun _ => ?_) (fun u hu => ?_) w hw
          · change (Fin.snoc face α : Fin (cur.N + 1) → Finset (Fin st.N)) (Fin.last cur.N) ∈ Done1
            rw [Fin.snoc_last]; exact Finset.mem_insert_self _ _
          · change (Fin.snoc face α : Fin (cur.N + 1) → Finset (Fin st.N)) (Fin.castSucc u) ∈ Done1
            rw [Fin.snoc_castSucc]
            apply Finset.mem_insert_of_mem
            refine hface_new u fun hmem => hu ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
            exact Finset.mem_image_of_mem emb1 hi
        · refine Fin.lastCases (fun _ => ?_) (fun u hu => ?_) w hw
          · rw [hcur1ψ]
            change (Fin.snoc cur.ψ (baryPsi cur.ψ (α.image emb)) : Fin (cur.N + 1) → BaseO n → ℝ) (Fin.last cur.N) a =
              baryPsi st.ψ ((Fin.snoc face α : Fin (cur.N + 1) → Finset (Fin st.N)) (Fin.last cur.N)) a
            rw [Fin.snoc_last, Fin.snoc_last]
            unfold baryPsi
            have hcard_eq : #(α.image emb) = #α := Finset.card_image_of_injective α hemb_inj
            rw [hcard_eq]
            congr 1
            rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [hpsi_bary (emb u) ⟨α.image emb, hαInCur, Finset.mem_image_of_mem emb hu⟩ a, hface_emb u]
            simp [baryPsi]
          · rw [hcur1ψ]
            change (Fin.snoc cur.ψ (baryPsi cur.ψ (α.image emb)) : Fin (cur.N + 1) → BaseO n → ℝ) (Fin.castSucc u) a =
              baryPsi st.ψ ((Fin.snoc face α : Fin (cur.N + 1) → Finset (Fin st.N)) (Fin.castSucc u)) a
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            obtain ⟨ρ, hρ, huρ⟩ := hu
            rw [hcur1T] at hρ
            have huCur : ∃ σ ∈ cur.T, u ∈ σ := by
              rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨_, _, hρT⟩
              · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
                obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp huρ
                exact ⟨σ, hσT, Fin.castSucc_injective _ heq ▸ hu'⟩
              · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
                have hm : Fin.castSucc u ∈ ρ.erase (Fin.last cur.N) ∪ (α.image emb).image Fin.castSucc :=
                  Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last u).ne, huρ⟩)
                rw [← hσeq] at hm
                obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hm
                exact ⟨σ, hσT, Fin.castSucc_injective _ heq ▸ hu'⟩
            exact hpsi_bary u huCur a
        · rw [hcur1T] at hρ
          rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨hvρ, _, hρT⟩
          · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
            have heq : (σ.image Fin.castSucc).biUnion face1 = σ.biUnion face := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩; exact ⟨u, hu, by simpa [face1, Fin.snoc_castSucc] using hx⟩
              · rintro ⟨u, hu, hx⟩; exact ⟨Fin.castSucc u, ⟨u, hu, rfl⟩, by simpa [face1, Fin.snoc_castSucc] using hx⟩
            exact heq.symm ▸ hbiU σ hσT
          · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
            let ρ' : Finset (Fin (cur.N + 1)) := ρ
            have hσeq' : σ.image Fin.castSucc = ρ'.erase (Fin.last cur.N) ∪ (α.image emb).image Fin.castSucc := hσeq
            have heq : ρ'.biUnion face1 = σ.biUnion face := by
              ext x; simp only [Finset.mem_biUnion]
              constructor
              · rintro ⟨w, hw, hx⟩
                by_cases hwv : w = Fin.last cur.N
                · subst hwv
                  simp only [face1, Fin.snoc_last] at hx
                  have hm : Fin.castSucc (emb x) ∈ ρ'.erase (Fin.last cur.N) ∪ (α.image emb).image Fin.castSucc :=
                    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx))
                  rw [← hσeq'] at hm
                  obtain ⟨u, hu, heq'⟩ := Finset.mem_image.mp hm
                  have hu_eq : u = emb x := Fin.castSucc_injective _ heq'
                  subst hu_eq
                  exact ⟨emb x, hu, by simp [hface_emb]⟩
                · have hm : w ∈ ρ'.erase (Fin.last cur.N) ∪ (α.image emb).image Fin.castSucc :=
                    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)
                  rw [← hσeq'] at hm
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
                  exact ⟨u, hu, by simpa [face1, Fin.snoc_castSucc] using hx⟩
              · rintro ⟨u, hu, hx⟩
                have hm : Fin.castSucc u ∈ ρ'.erase (Fin.last cur.N) ∪ (α.image emb).image Fin.castSucc := by
                  rw [← hσeq']; exact Finset.mem_image_of_mem _ hu
                rcases Finset.mem_union.mp hm with hm1 | hm2
                · exact ⟨Fin.castSucc u, Finset.mem_of_mem_erase hm1, by simpa [face1, Fin.snoc_castSucc] using hx⟩
                · obtain ⟨u', hu', heq'⟩ := Finset.mem_image.mp hm2
                  have h1 : u = u' := Fin.castSucc_injective _ heq'.symm
                  subst h1
                  obtain ⟨y, hyα, rfl⟩ := Finset.mem_image.mp hu'
                  rw [hface_emb] at hx
                  have hxy : x = y := Finset.mem_singleton.mp hx
                  subst hxy
                  exact ⟨Fin.last cur.N, hvρ, by simpa [face1, Fin.snoc_last] using hyα⟩
            exact heq.symm ▸ hbiU σ hσT
        · -- Pairwise nestedness for Done1
          have hcast_not_alpha : ∀ u : Fin cur.N, (∃ σ ∈ cur.T, u ∈ σ) → face u ≠ α := by
            intro u ⟨σ, hσ, hu⟩ heq
            by_cases horig : u ∈ (univ : Finset (Fin st.N)).image emb
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp horig
              rw [hface_emb] at heq
              have hcard := congrArg Finset.card heq; simp at hcard; omega
            · exact hαNotDone (heq ▸ hface_new u horig)
          rw [hcur1T] at hρ
          rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨hvρ, _, hρT⟩
          · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
            obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hw1
            obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hw2
            simp only [face1, Fin.snoc_castSucc] at h1 h2 ⊢
            have h1' : face u1 ∈ Done := (Finset.mem_insert.mp h1).resolve_left (hcast_not_alpha u1 ⟨σ, hσT, hu1⟩)
            have h2' : face u2 ∈ Done := (Finset.mem_insert.mp h2).resolve_left (hcast_not_alpha u2 ⟨σ, hσT, hu2⟩)
            exact hchainDD σ hσT u1 hu1 u2 hu2 h1' h2'
          · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
            have hαsub_σ : α.image emb ⊆ σ := fun u hu => by
              have hm : Fin.castSucc u ∈ σ.image Fin.castSucc := by
                rw [hσeq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
              obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hm
              exact Fin.castSucc_injective _ heq ▸ hu'
            have hsub_of_ne : ∀ w ∈ ρ, w ≠ Fin.last cur.N → face1 w ∈ Done1 →
                ∃ u ∈ σ, w = Fin.castSucc u ∧ face u ∈ Done := by
              intro w hw hne hwd
              have hm : w ∈ σ.image Fin.castSucc := by
                rw [hσeq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hw⟩)
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
              simp only [face1, Fin.snoc_castSucc] at hwd
              exact ⟨u, hu, rfl, (Finset.mem_insert.mp hwd).resolve_left (hcast_not_alpha u ⟨σ, hσT, hu⟩)⟩
            by_cases h1v : w1 = Fin.last cur.N
            · subst h1v
              by_cases h2v : w2 = Fin.last cur.N
              · subst h2v; exact Or.inl Subset.rfl
              · obtain ⟨u2, hu2, rfl, h2D⟩ := hsub_of_ne w2 hw2 h2v h2
                left; simp only [face1, Fin.snoc_last, Fin.snoc_castSucc]
                intro x hxα
                exact horigD σ hσT x (hαsub_σ (Finset.mem_image_of_mem emb hxα)) u2 hu2 h2D
            · by_cases h2v : w2 = Fin.last cur.N
              · subst h2v
                obtain ⟨u1, hu1, rfl, h1D⟩ := hsub_of_ne w1 hw1 h1v h1
                right; simp only [face1, Fin.snoc_last, Fin.snoc_castSucc]
                intro x hxα
                exact horigD σ hσT x (hαsub_σ (Finset.mem_image_of_mem emb hxα)) u1 hu1 h1D
              · obtain ⟨u1, hu1, rfl, h1D⟩ := hsub_of_ne w1 hw1 h1v h1
                obtain ⟨u2, hu2, rfl, h2D⟩ := hsub_of_ne w2 hw2 h2v h2
                simp only [face1, Fin.snoc_castSucc]
                exact hchainDD σ hσT u1 hu1 u2 hu2 h1D h2D
        · -- Original vertex u inside face1 w (where face1 w ∈ Done1)
          have hcast_not_alpha : ∀ v : Fin cur.N, (∃ σ ∈ cur.T, v ∈ σ) → face v ≠ α := by
            intro v ⟨σ, hσ, hv⟩ heq
            by_cases horig : v ∈ (univ : Finset (Fin st.N)).image emb
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp horig
              rw [hface_emb] at heq
              have hcard := congrArg Finset.card heq; simp at hcard; omega
            · exact hαNotDone (heq ▸ hface_new v horig)
          rw [hcur1T] at hρ
          rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨hvρ, _, hρT⟩
          · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
            obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu
            have hu_eq : u' = emb u := Fin.castSucc_injective _ heq
            subst hu_eq
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
            simp only [face1, Fin.snoc_castSucc] at hwd ⊢
            have hvD : face v ∈ Done := (Finset.mem_insert.mp hwd).resolve_left (hcast_not_alpha v ⟨σ, hσT, hv⟩)
            exact horigD σ hσT u hu' v hv hvD
          · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
            have huσ : emb u ∈ σ := by
              have hm : emb1 u ∈ σ.image Fin.castSucc := by
                rw [hσeq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last _).ne, hu⟩)
              obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hm
              exact Fin.castSucc_injective _ heq ▸ hv
            by_cases hwv : w = Fin.last cur.N
            · subst hwv
              simp only [face1, Fin.snoc_last]
              by_contra hu_not_α
              let γ := insert u α
              have hαγ : α ⊂ γ := Finset.ssubset_insert hu_not_α
              have hαsub_σ : α.image emb ⊆ σ := fun v hv => by
                have hm : Fin.castSucc v ∈ σ.image Fin.castSucc := by
                  rw [hσeq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
                obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hm
                exact Fin.castSucc_injective _ heq ▸ hv'
              have hγsub_biU : γ ⊆ σ.biUnion face := by
                intro x hx
                rcases Finset.mem_insert.mp hx with hx1 | hxα
                · rw [hx1]; exact Finset.mem_biUnion.mpr ⟨emb u, huσ, by simp [hface_emb]⟩
                · exact Finset.mem_biUnion.mpr ⟨emb x, hαsub_σ (Finset.mem_image_of_mem emb hxα), by simp [hface_emb]⟩
              have hγT : γ ∈ st.T := (st.hT _ (hbiU σ hσT)).2 γ hγsub_biU (Finset.insert_nonempty _ _)
              have hγBig : γ ∈ Big := Finset.mem_filter.mpr ⟨hγT, by have := Finset.card_lt_card hαγ; omega⟩
              have hγDone : γ ∈ Done := by
                by_contra hγND
                have hle := hαmax γ (Finset.mem_sdiff.mpr ⟨hγBig, hγND⟩)
                have hlt := Finset.card_lt_card hαγ
                omega
              have hγemb_sub : γ.image emb ⊆ σ := by
                intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
                rcases Finset.mem_insert.mp hx with rfl | hxα
                · exact huσ
                · exact hαsub_σ (Finset.mem_image_of_mem emb hxα)
              exact hnoDone σ hσT γ hγDone hγemb_sub
            · have hm : w ∈ σ.image Fin.castSucc := by
                rw [hσeq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
              simp only [face1, Fin.snoc_castSucc] at hwd ⊢
              have hvD : face v ∈ Done := (Finset.mem_insert.mp hwd).resolve_left (hcast_not_alpha v ⟨σ, hσT, hv⟩)
              exact horigD σ hσT u huσ v hv hvD
        · -- Remaining α' ∈ Big \ Done1 still in cur1.T
          obtain ⟨hα'Big, hα'ND1⟩ := Finset.mem_sdiff.mp hα'
          have hα'ne : α' ≠ α := fun h => hα'ND1 (Finset.mem_insert.mpr (Or.inl h))
          have hα'ND : α' ∉ Done := fun h => hα'ND1 (Finset.mem_insert.mpr (Or.inr h))
          have hα'In : α'.image emb ∈ cur.T := hremIn α' (Finset.mem_sdiff.mpr ⟨hα'Big, hα'ND⟩)
          have hnot_sub : ¬ α ⊆ α' := by
            intro hsub
            have hss : α ⊂ α' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hα'ne.symm⟩
            have hle := hαmax α' (Finset.mem_sdiff.mpr ⟨hα'Big, hα'ND⟩)
            have hlt := Finset.card_lt_card hss
            omega
          have himg : α'.image emb1 = (α'.image emb).image Fin.castSucc := by
            rw [Finset.image_image]
          change α'.image emb1 ∈ cur1.T
          rw [himg]
          refine (hcur1T ((α'.image emb).image Fin.castSucc)).mpr ?_
          refine ⟨((st.hT α' (Finset.mem_filter.mp hα'Big).1).1.image _).image _,
            Or.inl ⟨last_notMem_image_castSucc _, Finset.mem_image_of_mem _ hα'In, fun hsub => hnot_sub ?_⟩⟩
          intro x hx
          have hm := hsub (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx))
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact (hemb_inj (Fin.castSucc_injective _ heq)) ▸ hz
        · -- No β ∈ Done1 has β.image emb1 ⊆ ρ ∈ cur1.T
          intro hsub0
          have hsub : (β.image emb).image Fin.castSucc ⊆ (ρ : Finset (Fin (cur.N + 1))) := by
            have heq : (β.image emb).image Fin.castSucc = β.image emb1 := Finset.image_image
            exact heq ▸ hsub0
          rw [hcur1T] at hρ
          rcases hρ.2 with ⟨_, hρT, hna⟩ | ⟨_, hna, hρT⟩
          · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
            rcases Finset.mem_insert.mp hβ with rfl | hβD
            · exact hna hsub
            · apply hnoDone σ hσT β hβD
              intro v hv
              have hm := hsub (Finset.mem_image_of_mem Fin.castSucc hv)
              obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hm
              exact Fin.castSucc_injective _ heq ▸ hv'
          · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
            have hsub_er : (β.image emb).image Fin.castSucc ⊆ ρ.erase (Fin.last cur.N) := fun a ha =>
              Finset.mem_erase.mpr ⟨fun heq => last_notMem_image_castSucc _ (heq ▸ ha), hsub ha⟩
            rcases Finset.mem_insert.mp hβ with rfl | hβD
            · exact hna hsub_er
            · apply hnoDone σ hσT β hβD
              intro v hv
              have hm : Fin.castSucc v ∈ σ.image Fin.castSucc := by
                rw [hσeq]; exact Finset.mem_union_left _ (hsub_er (Finset.mem_image_of_mem Fin.castSucc hv))
              obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hm
              exact Fin.castSucc_injective _ heq ▸ hv'
        · -- Injectivity of face1 on active vertices of cur1.T
          have hcast_active : ∀ u : Fin cur.N, (∃ ρ ∈ cur1.T, Fin.castSucc u ∈ ρ) → ∃ σ ∈ cur.T, u ∈ σ := by
            intro u ⟨ρ, hρ, huρ⟩
            rw [hcur1T] at hρ
            rcases hρ.2 with ⟨_, hρT, _⟩ | ⟨_, _, hρT⟩
            · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
              obtain ⟨u', hu', heq'⟩ := Finset.mem_image.mp huρ
              exact ⟨σ, hσT, Fin.castSucc_injective _ heq' ▸ hu'⟩
            · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
              have hm : Fin.castSucc u ∈ σ.image Fin.castSucc := by
                rw [hσeq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last u).ne, huρ⟩)
              obtain ⟨u', hu', heq'⟩ := Finset.mem_image.mp hm
              exact ⟨σ, hσT, Fin.castSucc_injective _ heq' ▸ hu'⟩
          have hcast_not_alpha : ∀ u : Fin cur.N, (∃ σ ∈ cur.T, u ∈ σ) → face u ≠ α := by
            intro u ⟨σ, hσ, hu⟩ heq'
            by_cases horig : u ∈ (univ : Finset (Fin st.N)).image emb
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp horig
              rw [hface_emb] at heq'
              have hcard := congrArg Finset.card heq'; simp at hcard; omega
            · exact hαNotDone (heq' ▸ hface_new u horig)
          revert hw1 hw2 heq
          refine Fin.lastCases (fun hw1 => ?_) (fun u1 hu1 => ?_) w1
          · refine Fin.lastCases (fun _ _ => rfl) (fun u2 hu2 heq' => ?_) w2
            simp only [face1, Fin.snoc_last, Fin.snoc_castSucc] at heq'
            exact absurd heq'.symm (hcast_not_alpha u2 (hcast_active u2 hu2))
          · refine Fin.lastCases (fun _ heq' => ?_) (fun u2 hu2 heq' => ?_) w2
            · simp only [face1, Fin.snoc_last, Fin.snoc_castSucc] at heq'
              exact absurd heq' (hcast_not_alpha u1 (hcast_active u1 hu1))
            · simp only [face1, Fin.snoc_castSucc] at heq'
              exact congrArg Fin.castSucc (hface_inj u1 u2 (hcast_active u1 hu1) (hcast_active u2 hu2) heq')
      exact ih Done1 cur1 hDone1_sub hup1 hcard1 hInv1
  obtain ⟨st', emb, face, hemb_inj, hface_emb, hface_new, hpsi_bary, hbiU, hchainDD, horigD, _, hnoDone, hface_inj⟩ :=
    hInv_step Big.card ∅ st (Finset.empty_subset _) (fun _ h => by simp at h) (by simp) hInv_init
  -- Every simplex ρ ∈ st'.T has pairwise comparable faces!
  have hcomp : ∀ ρ ∈ st'.T, ∀ w1 ∈ ρ, ∀ w2 ∈ ρ, face w1 ⊆ face w2 ∨ face w2 ⊆ face w1 := by
    intro ρ hρ w1 hw1 w2 hw2
    by_cases h1 : w1 ∈ (univ : Finset (Fin st.N)).image emb
    · obtain ⟨u1, _, hu1eq⟩ := Finset.mem_image.mp h1
      subst hu1eq
      by_cases h2 : w2 ∈ (univ : Finset (Fin st.N)).image emb
      · obtain ⟨u2, _, hu2eq⟩ := Finset.mem_image.mp h2
        subst hu2eq
        by_cases hu : u1 = u2
        · subst hu; exact Or.inl Subset.rfl
        · exfalso
          let pair : Finset (Fin st.N) := {u1, u2}
          have hp_sub : pair ⊆ ρ.biUnion face := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hx1 | hx2
            · rw [hx1]; exact Finset.mem_biUnion.mpr ⟨emb u1, hw1, by simp [hface_emb]⟩
            · rw [Finset.mem_singleton.mp hx2]
              exact Finset.mem_biUnion.mpr ⟨emb u2, hw2, by simp [hface_emb]⟩
          have hpT : pair ∈ st.T := (st.hT _ (hbiU ρ hρ)).2 pair hp_sub (Finset.insert_nonempty _ _)
          have hpCard : #pair = 2 := Finset.card_pair hu
          have hpBig : pair ∈ Big := Finset.mem_filter.mpr ⟨hpT, by omega⟩
          have hpEmb : pair.image emb ⊆ ρ := by
            intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hw1
            · rw [Finset.mem_singleton.mp hx2]; exact hw2
          exact hnoDone ρ hρ pair hpBig hpEmb
      · left; rw [hface_emb]
        exact Finset.singleton_subset_iff.mpr (horigD ρ hρ u1 hw1 w2 hw2 (hface_new w2 h2))
    · by_cases h2 : w2 ∈ (univ : Finset (Fin st.N)).image emb
      · obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp h2
        right; rw [hface_emb]
        exact Finset.singleton_subset_iff.mpr (horigD ρ hρ u2 hw2 w1 hw1 (hface_new w1 h1))
      · exact hchainDD ρ hρ w1 hw1 w2 hw2 (hface_new w1 h1) (hface_new w2 h2)
  -- Every vertex w ∈ ρ ∈ st'.T has (face w).Nonempty and face w ⊆ ρ.biUnion face ∈ st.T
  have hface_ne : ∀ w, (∃ ρ ∈ st'.T, w ∈ ρ) → (face w).Nonempty := by
    intro w _
    by_cases hw : w ∈ (univ : Finset (Fin st.N)).image emb
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; rw [hface_emb]; exact Finset.singleton_nonempty u
    · exact (st.hT _ (Finset.mem_filter.mp (hface_new w hw)).1).1
  have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM.1
  refine ⟨st', ⟨hM.1, fun ρ hρ => ?_⟩, ⟨mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg M)) hD.1, fun ρ hρ w1 hw1 w2 hw2 a => ?_⟩⟩
  · -- CardBound: map w ∈ ρ to #(face w) ∈ Icc 1 #(ρ.biUnion face)
    have htop := hbiU ρ hρ
    have htop_card : #(ρ.biUnion face) ≤ M := hM.2 _ htop
    have hinj_card : Set.InjOn (fun w => #(face w)) (ρ : Set (Fin st'.N)) := by
      intro w1 hw1 w2 hw2 hceq
      have hsub := hcomp ρ hρ w1 hw1 w2 hw2
      rcases hsub with h12 | h21
      · exact hface_inj w1 w2 ⟨ρ, hρ, hw1⟩ ⟨ρ, hρ, hw2⟩ (Finset.eq_of_subset_of_card_le h12 (le_of_eq hceq.symm))
      · exact (hface_inj w2 w1 ⟨ρ, hρ, hw2⟩ ⟨ρ, hρ, hw1⟩ (Finset.eq_of_subset_of_card_le h21 (le_of_eq hceq))).symm
    have himg_sub : ρ.image (fun w => #(face w)) ⊆ Finset.Icc 1 #(ρ.biUnion face) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨(hface_ne w ⟨ρ, hρ, hw⟩).card_pos,
        Finset.card_le_card (Finset.subset_biUnion_of_mem face hw)⟩
    calc #ρ = #(ρ.image fun w => #(face w)) := (Finset.card_image_of_injOn hinj_card).symm
      _ ≤ #(Finset.Icc 1 #(ρ.biUnion face)) := Finset.card_le_card himg_sub
      _ = #(ρ.biUnion face) := by simp
      _ ≤ M := htop_card
  · -- MeshBound: |bary(β1) - bary(β2)| ≤ ((M - 1) / M) * D
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hcoeff_nn : 0 ≤ (((M : ℝ) - 1) / (M : ℝ)) * D :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hMpos)) hD.1
    rw [hpsi_bary w1 ⟨ρ, hρ, hw1⟩ a, hpsi_bary w2 ⟨ρ, hρ, hw2⟩ a]
    have hbound : ∀ β1 β2 : Finset (Fin st.N), β1.Nonempty → β1 ⊆ β2 → β2 ∈ st.T →
        |baryPsi st.ψ β2 a - baryPsi st.ψ β1 a| ≤ (((M : ℝ) - 1) / (M : ℝ)) * D := by
      intro β1 β2 hβ1ne h12 hβ2T
      by_cases heq : β1 = β2
      · subst heq; rw [sub_self, abs_zero]; exact hcoeff_nn
      · have hss : β1 ⊂ β2 := Finset.ssubset_iff_subset_ne.mpr ⟨h12, heq⟩
        have hdiff_ne : (β2 \ β1).Nonempty := Finset.sdiff_nonempty.mpr (not_subset.mpr ⟨Classical.choose (Finset.exists_of_ssubset hss), (Classical.choose_spec (Finset.exists_of_ssubset hss)).1, (Classical.choose_spec (Finset.exists_of_ssubset hss)).2⟩)
        have hp_nat : 1 ≤ #β1 := hβ1ne.card_pos
        have hq_nat : #β1 < #β2 := Finset.card_lt_card hss
        have hqM_nat : #β2 ≤ M := hM.2 β2 hβ2T
        have hd_nat : #(β2 \ β1) = #β2 - #β1 := Finset.card_sdiff_of_subset h12
        have hp_pos : (0 : ℝ) < (#β1 : ℝ) := by exact_mod_cast hp_nat
        have hq_pos : (0 : ℝ) < (#β2 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_pos : (0 : ℝ) < (#(β2 \ β1) : ℝ) := Nat.cast_pos.mpr hdiff_ne.card_pos
        have hsum_split : ∑ u ∈ β2, st.ψ u a = (∑ u ∈ β1, st.ψ u a) + ∑ u ∈ β2 \ β1, st.ψ u a := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h12]
        have hd_real : (#(β2 \ β1) : ℝ) = (#β2 : ℝ) - (#β1 : ℝ) := by
          rw [hd_nat, Nat.cast_sub (le_of_lt hq_nat)]
        have hdiff_id : baryPsi st.ψ β2 a - baryPsi st.ψ β1 a =
            (1 / ((#β2 : ℝ) * (#β1 : ℝ))) *
              ∑ u ∈ β2 \ β1, ∑ v ∈ β1, (st.ψ u a - st.ψ v a) := by
          unfold baryPsi
          rw [hsum_split]
          have hdbl : ∑ u ∈ β2 \ β1, ∑ v ∈ β1, (st.ψ u a - st.ψ v a) =
              (#β1 : ℝ) * (∑ u ∈ β2 \ β1, st.ψ u a) - (#(β2 \ β1) : ℝ) * (∑ v ∈ β1, st.ψ v a) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          rw [hdbl, hd_real]
          have hp_ne : (#β1 : ℝ) ≠ 0 := ne_of_gt hp_pos
          have hq_ne : (#β2 : ℝ) ≠ 0 := ne_of_gt hq_pos
          field_simp [hp_ne, hq_ne]; ring
        rw [hdiff_id, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos hq_pos hp_pos))]
        have hsum_abs : |∑ u ∈ β2 \ β1, ∑ v ∈ β1, (st.ψ u a - st.ψ v a)| ≤
            (#(β2 \ β1) : ℝ) * (#β1 : ℝ) * D := by
          calc |∑ u ∈ β2 \ β1, ∑ v ∈ β1, (st.ψ u a - st.ψ v a)|
              ≤ ∑ u ∈ β2 \ β1, |∑ v ∈ β1, (st.ψ u a - st.ψ v a)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u ∈ β2 \ β1, ∑ v ∈ β1, |st.ψ u a - st.ψ v a| :=
                Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ β2 \ β1, ∑ _v ∈ β1, D :=
                Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
                  hD.2 β2 hβ2T u (Finset.sdiff_subset hu) v (h12 hv) a
            _ = (#(β2 \ β1) : ℝ) * (#β1 : ℝ) * D := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
        calc 1 / ((#β2 : ℝ) * (#β1 : ℝ)) * |∑ u ∈ β2 \ β1, ∑ v ∈ β1, (st.ψ u a - st.ψ v a)|
            ≤ 1 / ((#β2 : ℝ) * (#β1 : ℝ)) * ((#(β2 \ β1) : ℝ) * (#β1 : ℝ) * D) :=
              mul_le_mul_of_nonneg_left hsum_abs (le_of_lt (one_div_pos.mpr (mul_pos hq_pos hp_pos)))
          _ = (((#β2 : ℝ) - (#β1 : ℝ)) / (#β2 : ℝ)) * D := by
              rw [hd_real]; have hp_ne : (#β1 : ℝ) ≠ 0 := ne_of_gt hp_pos
              have hq_ne : (#β2 : ℝ) ≠ 0 := ne_of_gt hq_pos
              field_simp [hp_ne, hq_ne]
          _ ≤ (((M : ℝ) - 1) / (M : ℝ)) * D := by
              refine mul_le_mul_of_nonneg_right ?_ hD.1
              have hp1 : (1 : ℝ) ≤ (#β1 : ℝ) := by exact_mod_cast hp_nat
              have hqM : (#β2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqM_nat
              rw [div_le_div_iff₀ hq_pos hMpos]
              nlinarith
    have htop := hbiU ρ hρ
    have h1T : face w1 ∈ st.T := (st.hT _ htop).2 _ (Finset.subset_biUnion_of_mem face hw1) (hface_ne w1 ⟨ρ, hρ, hw1⟩)
    have h2T : face w2 ∈ st.T := (st.hT _ htop).2 _ (Finset.subset_biUnion_of_mem face hw2) (hface_ne w2 ⟨ρ, hρ, hw2⟩)
    rcases hcomp ρ hρ w1 hw1 w2 hw2 with h12 | h21
    · rw [abs_sub_comm]; exact hbound (face w1) (face w2) (hface_ne w1 ⟨ρ, hρ, hw1⟩) h12 h2T
    · exact hbound (face w2) (face w1) (hface_ne w2 ⟨ρ, hρ, hw2⟩) h21 h1T

private lemma barySubdiv_iter {n r m : ℕ} {Sk : Finset (Finset (Fin m))} {fk : Fin m → BaseV n r}
    {hΨk : C(↥(RealC Sk), ↥(simpB n))}
    (st : SubState n r m Sk fk hΨk) {M : ℕ} {D : ℝ}
    (hM : CardBound st.T M) (hD : MeshBound st.T st.ψ D) :
    ∀ p : ℕ, ∃ st' : SubState n r m Sk fk hΨk,
      CardBound st'.T M ∧ MeshBound st'.T st'.ψ ((((M : ℝ) - 1) / (M : ℝ)) ^ p * D) := by
  intro p
  induction p with
  | zero => exact ⟨st, hM, by simpa using hD⟩
  | succ p ih =>
    obtain ⟨st1, hM1, hD1⟩ := ih
    obtain ⟨st2, hM2, hD2⟩ := barySubdiv_step st1 hM1 hD1
    refine ⟨st2, hM2, ?_⟩
    convert hD2 using 1
    rw [pow_succ']; ring

/-! ### Part 5: Lebesgue number simplicial approximation and main proof of H1 -/

private lemma exists_pos_of_sum_one {α : Type*} [Fintype α] {x : α → ℝ} (hx : ∑ a, x a = 1) :
    ∃ a, 0 < x a := by
  by_contra hall; push Not at hall
  have hle : ∑ a, x a ≤ 0 := Finset.sum_nonpos fun a _ => hall a
  linarith

private lemma realC_compact {N : ℕ} (T : Finset (Finset (Fin N))) : IsCompact (RealC T) := by
  have hclosed : IsClosed (RealC T) := by
    have heq : RealC T = stdSimplex ℝ (Fin N) ∩ ⋃ σ ∈ T, ⋂ u ∈ (univ \ σ), {x : Fin N → ℝ | x u = 0} := by
      ext x
      simp only [RealC, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
        Finset.mem_sdiff, Finset.mem_univ, true_and, exists_prop]
      refine and_congr_right fun hx => exists_congr fun σ => and_congr_right fun _ => ?_
      constructor
      · intro h u hu; by_contra hne
        exact hu (h u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
      · intro h u hpos; by_contra hu; linarith [h u hu]
    rw [heq]
    refine (isClosed_stdSimplex ℝ (Fin N)).inter ?_
    refine Set.Finite.isClosed_biUnion T.finite_toSet fun σ _ => ?_
    exact isClosed_biInter fun u _ => isClosed_eq (continuous_apply u) continuous_const
  exact (isCompact_stdSimplex ℝ (Fin N)).of_isClosed_subset hclosed fun _ hx => hx.1

private lemma simpB_compact (n : ℕ) : IsCompact (simpB n) := by
  have hclosed : IsClosed (simpB n) := by
    have heq : simpB n = stdSimplex ℝ (BaseO n) ∩ ⋃ a : BaseO n, {x : BaseO n → ℝ | x a = 0} := by
      ext x; simp [simpB]
    rw [heq]
    exact (isClosed_stdSimplex ℝ (BaseO n)).inter (isClosed_iUnion_of_finite fun a =>
      isClosed_eq (continuous_apply a) continuous_const)
  exact (isCompact_stdSimplex ℝ (BaseO n)).of_isClosed_subset hclosed fun _ hx => hx.1

private lemma dist_simplex_vert_le_mesh {n N : ℕ} {T : Finset (Finset (Fin N))}
    {ψ : Fin N → BaseO n → ℝ} {D : ℝ} (hD : MeshBound T ψ D)
    {x : ↥(RealC T)} {σ : Finset (Fin N)} (hσ : σ ∈ T) (hxσ : ∀ u, 0 < x.1 u → u ∈ σ)
    {u0 : Fin N} (hu0 : u0 ∈ σ) :
    dist (fun a => ∑ u : Fin N, x.1 u * ψ u a) (ψ u0) ≤ D := by
  rw [dist_pi_le_iff hD.1]
  intro a
  rw [Real.dist_eq]
  have hdiff : (∑ u : Fin N, x.1 u * ψ u a) - ψ u0 a = ∑ u ∈ σ, x.1 u * (ψ u a - ψ u0 a) := by
    have hsumσ : ∑ u ∈ σ, x.1 u = 1 := by
      rw [← x.2.1.2]
      exact Finset.sum_subset (subset_univ σ) fun u _ hu =>
        le_antisymm (not_lt.mp fun h => hu (hxσ u h)) (x.2.1.1 u)
    have hsum1 : ∑ u : Fin N, x.1 u * ψ u a = ∑ u ∈ σ, x.1 u * ψ u a := by
      symm
      exact Finset.sum_subset (subset_univ σ) fun u _ hu => by
        have h0 : x.1 u = 0 := le_antisymm (not_lt.mp fun h => hu (hxσ u h)) (x.2.1.1 u)
        rw [h0, zero_mul]
    rw [hsum1]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumσ, one_mul]
  rw [hdiff]
  calc |∑ u ∈ σ, x.1 u * (ψ u a - ψ u0 a)|
      ≤ ∑ u ∈ σ, |x.1 u * (ψ u a - ψ u0 a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ σ, x.1 u * |ψ u a - ψ u0 a| :=
        Finset.sum_congr rfl fun u _ => by rw [abs_mul, abs_of_nonneg (x.2.1.1 u)]
    _ ≤ ∑ u ∈ σ, x.1 u * D :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hD.2 σ hσ u hu u0 hu0 a) (x.2.1.1 u)
    _ = (∑ u ∈ σ, x.1 u) * D := (Finset.sum_mul _ _ _).symm
    _ = D := by
        have hsumσ : ∑ u ∈ σ, x.1 u = 1 := by
          rw [← x.2.1.2]
          exact Finset.sum_subset (subset_univ σ) fun u _ hu =>
            le_antisymm (not_lt.mp fun h => hu (hxσ u h)) (x.2.1.1 u)
        rw [hsumσ, one_mul]

private lemma barycenter_mem_realC {N : ℕ} {T : Finset (Finset (Fin N))} {σ : Finset (Fin N)}
    (hT : IsSimp T) (hσ : σ ∈ T) :
    (fun u : Fin N => if u ∈ σ then 1 / (#σ : ℝ) else 0) ∈ RealC T := by
  have hne : σ.Nonempty := (hT σ hσ).1
  have hpos : (0 : ℝ) < (#σ : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (#σ : ℝ) ≠ 0 := ne_of_gt hpos
  refine ⟨⟨fun u => by dsimp only; split_ifs; exact le_of_lt (one_div_pos.mpr hpos); exact le_rfl, ?_⟩,
    σ, hσ, fun u hu => by dsimp only at hu; by_contra h; rw [if_neg h] at hu; linarith⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_ne]

private lemma vert_mem_realC {N : ℕ} {T : Finset (Finset (Fin N))} (hT : IsSimp T)
    {σ : Finset (Fin N)} (hσ : σ ∈ T) {u : Fin N} (hu : u ∈ σ) :
    (fun w : Fin N => if w = u then (1 : ℝ) else 0) ∈ RealC T := by
  refine ⟨⟨fun w => by dsimp only; split_ifs <;> norm_num, by simp⟩,
    {u}, (hT σ hσ).2 {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u),
    fun w hw => by dsimp only at hw; split_ifs at hw with h; exact Finset.mem_singleton.mpr h; linarith⟩

theorem simp_approx_H1 : OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1.H1 := by
  intro n r hn2
  dsimp only
  intro m Sj Sk fj fk hSj hSk ψk hΨk hψk0 hΨkeq hΨkbij H g' hH0 hH1
  let U := BaseV n r ⊕ Option (Fin m)
  have hSk_simp : IsSimp Sk := fun σ hσ => ⟨(hSk σ hσ).1, (hSk σ hσ).2.1⟩
  have hSk_W : ∀ σ ∈ Sk, σ.image fk ∈ wedgeW n r := fun σ hσ => (hSk σ hσ).2.2
  -- Initial SubState
  let st0 : SubState n r m Sk fk hΨk :=
    { N := m
      T := Sk
      f := fk
      ψ := ψk
      hT := hSk_simp
      hfW := hSk_W
      hψ0 := hψk0
      φ := id
      hφ_bij := bijective_id
      hΨ_eq := hΨkeq
      hsupp := fun x w hw => ⟨w, hw, rfl⟩
      hQ := fun _ _ _ _ _ => Iff.rfl }
  -- Step 1: Lebesgue number lemma on compact unitInterval × simpB n
  haveI : CompactSpace ↥(simpB n) := isCompact_iff_compactSpace.mp (simpB_compact n)
  let cov : U → Set (unitInterval × ↥(simpB n)) := fun z => {p | 0 < (H p).1 z}
  have hcov_open : ∀ z : U, IsOpen (cov z) := fun z =>
    isOpen_lt continuous_const ((continuous_apply z).comp (continuous_subtype_val.comp H.continuous))
  have hcov_univ : (Set.univ : Set (unitInterval × ↥(simpB n))) ⊆ ⋃ z : U, cov z := by
    intro p _
    obtain ⟨z, hz⟩ := exists_pos_of_sum_one (H p).2.1.2
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  obtain ⟨δ, hδpos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hcov_open hcov_univ
  -- Step 2: Choose L ≥ 1 with 1 / L < δ, and p with ((M-1)/M)^p * D0 < δ
  obtain ⟨L0, hL0⟩ := exists_nat_gt (1 / δ)
  let L : ℕ := max L0 1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right L0 1))
  have hL_inv : 1 / (L : ℝ) < δ := by
    rw [div_lt_iff₀ hLpos]
    have h1 : 1 / δ < (L0 : ℝ) := hL0
    have h2 : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left L0 1
    have h3 : 1 / δ < (L : ℝ) := lt_of_lt_of_le h1 h2
    linarith [(div_lt_iff₀ hδpos).mp h3]
  -- Mesh and card bounds for Sk
  let M : ℕ := max 2 (Sk.sup Finset.card)
  have hM0 : CardBound st0.T M := ⟨le_max_left _ _, fun σ hσ => (Finset.le_sup hσ).trans (le_max_right _ _)⟩
  let D0 : ℝ := 1 + ∑ u : Fin m, ∑ v : Fin m, ∑ a : BaseO n, |ψk u a - ψk v a|
  have hD0_pos : 0 < D0 := by
    have hnn : 0 ≤ ∑ u : Fin m, ∑ v : Fin m, ∑ a : BaseO n, |ψk u a - ψk v a| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hD0 : MeshBound st0.T st0.ψ D0 := by
    refine ⟨le_of_lt hD0_pos, fun _ _ u _ v _ a => ?_⟩
    have h1 : |ψk u a - ψk v a| ≤ ∑ a' : BaseO n, |ψk u a' - ψk v a'| :=
      Finset.single_le_sum (f := fun a' : BaseO n => |ψk u a' - ψk v a'|) (fun _ _ => abs_nonneg _) (mem_univ a)
    have h2 : ∑ a' : BaseO n, |ψk u a' - ψk v a'| ≤ ∑ v' : Fin m, ∑ a' : BaseO n, |ψk u a' - ψk v' a'| :=
      Finset.single_le_sum (f := fun v' : Fin m => ∑ a' : BaseO n, |ψk u a' - ψk v' a'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ v)
    have h3 : ∑ v' : Fin m, ∑ a' : BaseO n, |ψk u a' - ψk v' a'| ≤
        ∑ u' : Fin m, ∑ v' : Fin m, ∑ a' : BaseO n, |ψk u' a' - ψk v' a'| :=
      Finset.single_le_sum (f := fun u' : Fin m => ∑ v' : Fin m, ∑ a' : BaseO n, |ψk u' a' - ψk v' a'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)
    linarith
  -- Find p such that ((M - 1) / M)^p * D0 < δ
  have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM0.1
  have hratio_nn : 0 ≤ ((M : ℝ) - 1) / (M : ℝ) :=
    div_nonneg (by linarith) (by linarith)
  have hratio_lt : ((M : ℝ) - 1) / (M : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (div_pos hδpos hD0_pos) hratio_lt
  have hmesh_lt : (((M : ℝ) - 1) / (M : ℝ)) ^ p * D0 < δ := (lt_div_iff₀ hD0_pos).mp hp
  obtain ⟨st', _, hD'⟩ := barySubdiv_iter st0 hM0 hD0 p
  -- Build hΨ' : C(RealC st'.T, simpB n)
  let hΨ' : C(↥(RealC st'.T), ↥(simpB n)) :=
    ⟨fun x => hΨk (st'.φ x), by
      have hcont_val : Continuous (fun x : ↥(RealC st'.T) => (hΨk (st'.φ x)).1) := by
        have heq : (fun x : ↥(RealC st'.T) => (hΨk (st'.φ x)).1) =
            fun x a => ∑ u : Fin st'.N, x.1 u * st'.ψ u a := by
          funext x a; exact st'.hΨ_eq x a
        rw [heq]
        exact continuous_pi fun a => continuous_finset_sum _ fun u _ =>
          ((continuous_apply u).comp continuous_subtype_val).mul continuous_const
      exact Continuous.subtype_mk hcont_val _⟩
  have hΨ'eq : ∀ x a, (hΨ' x).1 a = ∑ u, x.1 u * st'.ψ u a := st'.hΨ_eq
  have hΨ'bij : Bijective hΨ' := hΨkbij.comp st'.hφ_bij
  -- Step 3: For each active vertex u (∃ σ ∈ st'.T, u ∈ σ), st'.ψ u ∈ simpB n
  have hψ_mem : ∀ u : Fin st'.N, (∃ σ ∈ st'.T, u ∈ σ) → st'.ψ u ∈ simpB n := by
    rintro u ⟨σ, hσ, hu⟩
    let eu : ↥(RealC st'.T) := ⟨fun w => if w = u then 1 else 0, vert_mem_realC st'.hT hσ hu⟩
    have heq : (hΨ' eu).1 = st'.ψ u := by
      funext a; rw [hΨ'eq eu a]; simp [eu]
    rw [← heq]; exact (hΨ' eu).2
  -- Step 4: Construct G_l : Fin st'.N → U for 0 ≤ l ≤ L
  let tPt : ℕ → unitInterval := fun l =>
    ⟨min 1 ((l : ℝ) / (L : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg l) (le_of_lt hLpos)),
      min_le_left _ _⟩
  have htPt_eq : ∀ l, l ≤ L → (tPt l : ℝ) = (l : ℝ) / (L : ℝ) := fun l hl => by
    change min (1 : ℝ) ((l : ℝ) / (L : ℝ)) = (l : ℝ) / (L : ℝ)
    exact min_eq_right ((div_le_one hLpos).mpr (by exact_mod_cast hl))
  have htPt_zero : tPt 0 = 0 := Subtype.ext (by rw [htPt_eq 0 (Nat.zero_le L)]; simp)
  have htPt_L : tPt L = 1 := Subtype.ext (by rw [htPt_eq L le_rfl, div_self (ne_of_gt hLpos)]; rfl)
  -- For l ≥ 1 and active vertex u, choose z such that ball (tPt l, ψ u) δ ⊆ cov z
  let chooseG : ℕ → Fin st'.N → U := fun l u =>
    if hact : ∃ σ ∈ st'.T, u ∈ σ then
      Classical.choose (hLeb (tPt l, ⟨st'.ψ u, hψ_mem u hact⟩) (Set.mem_univ _))
    else inl none
  have hchooseG : ∀ l u (hact : ∃ σ ∈ st'.T, u ∈ σ),
      Metric.ball (tPt l, (⟨st'.ψ u, hψ_mem u hact⟩ : ↥(simpB n))) δ ⊆ cov (chooseG l u) := by
    intro l u hact
    dsimp only [chooseG]; rw [dif_pos hact]
    exact Classical.choose_spec (hLeb (tPt l, ⟨st'.ψ u, hψ_mem u hact⟩) (Set.mem_univ _))
  let Gl : ℕ → Fin st'.N → U := fun l => if l = 0 then inl ∘ st'.f else chooseG l
  -- Key ball lemma: for any σ ∈ st'.T, u ∈ σ, x ∈ |σ|, and 1 ≤ l ≤ L,
  -- both (tPt (l - 1), hΨ' x) and (tPt l, hΨ' x) lie in cov (Gl l u)
  have hball_same : ∀ l (hl1 : 1 ≤ l) (hlL : l ≤ L) (σ : Finset (Fin st'.N)) (hσ : σ ∈ st'.T)
      (u : Fin st'.N) (hu : u ∈ σ) (x : ↥(RealC st'.T)) (hxσ : ∀ w, 0 < x.1 w → w ∈ σ),
      0 < (H (tPt l, hΨ' x)).1 (Gl l u) := by
    intro l hl1 _ σ hσ u hu x hxσ
    have hact : ∃ σ ∈ st'.T, u ∈ σ := ⟨σ, hσ, hu⟩
    have hlne : l ≠ 0 := by omega
    have hGl_eq : Gl l u = chooseG l u := by simp [Gl, hlne]
    rw [hGl_eq]
    refine hchooseG l u hact ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by rw [dist_self]; exact hδpos, ?_⟩
    change dist (hΨ' x).1 (st'.ψ u) < δ
    have heq : (hΨ' x).1 = fun a => ∑ w : Fin st'.N, x.1 w * st'.ψ w a := funext (hΨ'eq x)
    rw [heq]
    exact lt_of_le_of_lt (dist_simplex_vert_le_mesh hD' hσ hxσ hu) hmesh_lt
  have hball_prev : ∀ l (hl1 : 1 ≤ l) (hlL : l ≤ L) (σ : Finset (Fin st'.N)) (hσ : σ ∈ st'.T)
      (u : Fin st'.N) (hu : u ∈ σ) (x : ↥(RealC st'.T)) (hxσ : ∀ w, 0 < x.1 w → w ∈ σ),
      0 < (H (tPt (l - 1), hΨ' x)).1 (Gl l u) := by
    intro l hl1 hlL σ hσ u hu x hxσ
    have hact : ∃ σ ∈ st'.T, u ∈ σ := ⟨σ, hσ, hu⟩
    have hlne : l ≠ 0 := by omega
    have hGl_eq : Gl l u = chooseG l u := by simp [Gl, hlne]
    rw [hGl_eq]
    refine hchooseG l u hact ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · change dist (tPt (l - 1) : ℝ) (tPt l : ℝ) < δ
      rw [Real.dist_eq, htPt_eq (l - 1) (by omega), htPt_eq l hlL]
      have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1, Nat.cast_one]
      rw [hcast]
      have hsub : ((l : ℝ) - 1) / (L : ℝ) - (l : ℝ) / (L : ℝ) = -(1 / (L : ℝ)) := by ring
      rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr hLpos)]
      exact hL_inv
    · change dist (hΨ' x).1 (st'.ψ u) < δ
      have heq : (hΨ' x).1 = fun a => ∑ w : Fin st'.N, x.1 w * st'.ψ w a := funext (hΨ'eq x)
      rw [heq]
      exact lt_of_le_of_lt (dist_simplex_vert_le_mesh hD' hσ hxσ hu) hmesh_lt
  -- Step 5: Contiguity for every 0 ≤ l < L
  have hcontig_l : ∀ l, l < L → ∀ σ ∈ st'.T, σ.image (Gl l) ∪ σ.image (Gl (l + 1)) ∈ coneLj Sj fj := by
    intro l hl σ hσ
    let xσ : ↥(RealC st'.T) := ⟨fun w => if w ∈ σ then 1 / (#σ : ℝ) else 0, barycenter_mem_realC st'.hT hσ⟩
    have hxσ : ∀ w, 0 < xσ.1 w → w ∈ σ := fun w hw => by
      dsimp only [xσ] at hw; by_contra h; rw [if_neg h] at hw; linarith
    obtain ⟨s, hsLj, hsCarry⟩ := (H (tPt l, hΨ' xσ)).2.2
    refine coneLj_down hsLj ?_ (Finset.Nonempty.mono Finset.subset_union_left ((st'.hT σ hσ).1.image _))
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
      by_cases hl0 : l = 0
      · subst hl0
        have hpos_x : 0 < xσ.1 u := by
          dsimp only [xσ]; rw [if_pos hu]
          exact one_div_pos.mpr (Nat.cast_pos.mpr (st'.hT σ hσ).1.card_pos)
        obtain ⟨uk, huk_pos, hfk_eq⟩ := st'.hsupp xσ u hpos_x
        refine hsCarry (Gl 0 u) ?_
        have hGl0 : Gl 0 u = inl (st'.f u) := by simp [Gl]
        rw [hGl0, htPt_zero]
        change 0 < (H (0, hΨk (st'.φ xσ))).1 (inl (st'.f u))
        rw [hH0 (st'.φ xσ)]
        dsimp only
        have hle : (st'.φ xσ).1 uk ≤ ∑ v with fk v = st'.f u, (st'.φ xσ).1 v :=
          Finset.single_le_sum (fun v _ => (st'.φ xσ).2.1.1 v) (Finset.mem_filter.mpr ⟨mem_univ uk, hfk_eq⟩)
        linarith
      · refine hsCarry (Gl l u) (hball_same l (by omega) (le_of_lt hl) σ hσ u hu xσ hxσ)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz2
      have hprev := hball_prev (l + 1) (by omega) (by omega) σ hσ u hu xσ hxσ
      simpa using hsCarry (Gl (l + 1) u) hprev
  -- Step 6: Extract f' : Fin st'.N → BaseV n r from Gl L
  have hGL_inl : ∀ u : Fin st'.N, (∃ σ ∈ st'.T, u ∈ σ) → ∃ v : BaseV n r, Gl L u = inl v := by
    intro u ⟨σ, hσ, hu⟩
    let eu : ↥(RealC st'.T) := ⟨fun w => if w = u then 1 else 0, vert_mem_realC st'.hT hσ hu⟩
    have heu : ∀ w, 0 < eu.1 w → w ∈ σ := fun w hw => by
      dsimp only [eu] at hw; split_ifs at hw with h; exact h ▸ hu; linarith
    have hpos := hball_same L (le_max_right L0 1) le_rfl σ hσ u hu eu heu
    rw [htPt_L, hH1] at hpos
    cases h : Gl L u with
    | inl v => exact ⟨v, rfl⟩
    | inr w => rw [h] at hpos; dsimp only at hpos; linarith
  let f' : Fin st'.N → BaseV n r := fun u =>
    match Gl L u with
    | inl v => v
    | inr _ => none
  have hf'_eq_GL : ∀ σ ∈ st'.T, ∀ u ∈ σ, inl (f' u) = Gl L u := by
    intro σ hσ u hu
    obtain ⟨v, hv⟩ := hGL_inl u ⟨σ, hσ, hu⟩
    simp [f', hv]
  have hf'W : ∀ σ ∈ st'.T, σ.image f' ∈ wedgeW n r := by
    intro σ hσ
    let xσ : ↥(RealC st'.T) := ⟨fun w => if w ∈ σ then 1 / (#σ : ℝ) else 0, barycenter_mem_realC st'.hT hσ⟩
    have hxσ : ∀ w, 0 < xσ.1 w → w ∈ σ := fun w hw => by
      dsimp only [xσ] at hw; by_contra h; rw [if_neg h] at hw; linarith
    obtain ⟨s, hsW, hsCarry⟩ := (g' (hΨ' xσ)).2.2
    refine wedgeW_down hsW ?_ ((st'.hT σ hσ).1.image f')
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hpos := hball_same L (le_max_right L0 1) le_rfl σ hσ u hu xσ hxσ
    rw [htPt_L, hH1, ← hf'_eq_GL σ hσ u hu] at hpos
    exact hsCarry (f' u) hpos
  -- Build hf' : C(RealC st'.T, realW n r)
  let hf' : C(↥(RealC st'.T), ↥(realW n r)) :=
    ⟨fun x => ⟨fun v => ∑ u with f' u = v, x.1 u, by
      obtain ⟨σ, hσ, hxσ⟩ := x.2.2
      refine ⟨⟨fun v => Finset.sum_nonneg fun u _ => x.2.1.1 u, ?_⟩, σ.image f', hf'W σ hσ, fun v hv => ?_⟩
      · have hpart := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin st'.N)))
          (t := (univ : Finset (BaseV n r))) (g := f') (f := x.1) (fun _ _ => mem_univ _)
        simpa [hpart] using x.2.1.2
      · by_contra hnot
        have hle : ∑ u with f' u = v, x.1 u ≤ 0 := Finset.sum_nonpos fun u hu => by
          have hfu : f' u = v := (Finset.mem_filter.mp hu).2
          by_contra hpos; push Not at hpos
          exact hnot (Finset.mem_image.mpr ⟨u, hxσ u hpos, hfu⟩)
        linarith⟩, by
      refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
      exact continuous_finset_sum _ fun u _ => (continuous_apply u).comp continuous_subtype_val⟩
  -- Step 7: Straight-line homotopy hf' ~ g'.comp hΨ' inside realW n r
  have hhom : ContinuousMap.Homotopic hf' (g'.comp hΨ') := by
    refine ⟨{
      toFun := fun p => ⟨fun v => (1 - (p.1 : ℝ)) * (hf' p.2).1 v + (p.1 : ℝ) * (g' (hΨ' p.2)).1 v, by
        obtain ⟨s, hsW, hsCarry⟩ := (g' (hΨ' p.2)).2.2
        refine ⟨⟨fun v => add_nonneg (mul_nonneg (by linarith [p.1.2.2]) ((hf' p.2).2.1.1 v))
            (mul_nonneg p.1.2.1 ((g' (hΨ' p.2)).2.1.1 v)), ?_⟩, s, hsW, fun v hv => ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            (hf' p.2).2.1.2, (g' (hΨ' p.2)).2.1.2]; ring
        · by_contra hvs
          have hgv0 : (g' (hΨ' p.2)).1 v = 0 :=
            le_antisymm (not_lt.mp fun h => hvs (hsCarry v h)) ((g' (hΨ' p.2)).2.1.1 v)
          have hfv0 : (hf' p.2).1 v = 0 := by
            by_contra hne
            have hfv_pos : 0 < (hf' p.2).1 v := lt_of_le_of_ne ((hf' p.2).2.1.1 v) (Ne.symm hne)
            obtain ⟨σ, hσ, hxσ⟩ := p.2.2.2
            have hex : ∃ u ∈ univ.filter (fun u => f' u = v), 0 < p.2.1 u := by
              by_contra hall; push Not at hall
              have hle : ∑ u with f' u = v, p.2.1 u ≤ 0 := Finset.sum_nonpos hall
              change 0 < ∑ u with f' u = v, p.2.1 u at hfv_pos
              linarith
            obtain ⟨u, hu, hupos⟩ := hex
            have hfu : f' u = v := (Finset.mem_filter.mp hu).2
            have huσ : u ∈ σ := hxσ u hupos
            have hpos := hball_same L (le_max_right L0 1) le_rfl σ hσ u huσ p.2 hxσ
            rw [htPt_L, hH1, ← hf'_eq_GL σ hσ u huσ, hfu] at hpos
            exact hvs (hsCarry v hpos)
          dsimp only at hv; rw [hfv0, hgv0] at hv; linarith⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply v).comp (continuous_subtype_val.comp (hf'.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_apply v).comp (continuous_subtype_val.comp ((g'.comp hΨ').continuous.comp continuous_snd))))
      map_zero_left := fun x => by apply Subtype.ext; funext v; simp
      map_one_left := fun x => by apply Subtype.ext; funext v; simp }⟩
  -- Step 8: Assemble witness and Q-invariance chain
  refine ⟨st'.N, st'.T, f',
    fun σ hσ => ⟨(st'.hT σ hσ).1, (st'.hT σ hσ).2, hf'W σ hσ⟩,
    ⟨st'.ψ, hΨ', hf', st'.hψ0, hΨ'eq, hΨ'bij, fun _ _ => rfl, hhom⟩,
    fun Q hQ1 hQ2 hQstart => ?_⟩
  have hQ_step : ∀ l, l ≤ L → (Q st'.N st'.T (Gl 0) ↔ Q st'.N st'.T (Gl l)) := by
    intro l
    induction l with
    | zero => intro _; exact Iff.rfl
    | succ l ih =>
      intro hl
      exact (ih (by omega)).trans (contiguity_Q Q hQ1 hQ2 st'.T (Gl l) (Gl (l + 1)) st'.hT (hcontig_l l (by omega)))
  have hQ_end : Q st'.N st'.T (inl ∘ f') ↔ Q st'.N st'.T (Gl L) := by
    refine contiguity_Q Q hQ1 hQ2 st'.T (inl ∘ f') (Gl L) st'.hT fun σ hσ => ?_
    have heq : σ.image (inl ∘ f') = σ.image (Gl L) :=
      Finset.image_congr fun u hu => hf'_eq_GL σ hσ u hu
    rw [heq, Finset.union_idempotent]
    have hprev := hcontig_l (L - 1) (by have : 1 ≤ L := le_max_right L0 1; omega) σ hσ
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel (le_max_right L0 1)
    rw [hL1] at hprev
    exact coneLj_down hprev Finset.subset_union_right ((st'.hT σ hσ).1.image _)
  have hQ0_eq : Gl 0 = inl ∘ st'.f := by funext u; simp [Gl]
  have hQ_sub := st'.hQ Sj fj Q hQ1 hQ2
  have h1 : Q st'.N st'.T (Gl L) := hQ_end.mp hQstart
  have h2 : Q st'.N st'.T (Gl 0) := (hQ_step L le_rfl).mpr h1
  rw [hQ0_eq] at h2
  exact hQ_sub.mp h2

end OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepH1

end SectionH1

section SectionH2

-- Credit: @bigdegenenergy

section StdSimplexHelpers

open scoped BigOperators

namespace stdSimplex

@[simp] private theorem weights_nonneg {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    0 ≤ x.val i := x.2.1 i

@[simp] private theorem total_of_fintype {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) :
    ∑ i, x.val i = 1 := x.2.2

private noncomputable abbrev single {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype X] [DecidableEq X] (x : X) : stdSimplex R X := vertex (S := R) x

@[simp] private theorem weights_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (single (R := ℝ) x).val = Pi.single x 1 := rfl

private theorem map_single {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (f : X → Y) : map f (single (R := ℝ) x) = single (R := ℝ) (f x) := map_vertex f x

@[simp] private theorem weights_barycenter_apply {M : Type*} [Fintype M] [Nonempty M] (i : M) :
    (barycenter : stdSimplex ℝ M).val i = (Fintype.card M : ℝ)⁻¹ := rfl

end stdSimplex

end StdSimplexHelpers

namespace OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepH2

noncomputable section

section
open Topology CategoryTheory AlgebraicTopology

/-- Ordinary singular homology with integer coefficients. -/
def integralSingularHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)

theorem integralSingularHomology_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (integralSingularHomology n).map f = (integralSingularHomology n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

/-- A constant map induces zero in every positive homological degree. -/
theorem integralSingularHomology_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {n : ℕ} (hn : n ≠ 0) :
    (integralSingularHomology n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let f : TopCat.of X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have he : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [he, Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hn
  have hf : (integralSingularHomology n).map f = 0 := hz.eq_of_tgt _ _
  rw [hf, Limits.zero_comp]


end

section
open CategoryTheory Limits AlgebraicTopology

/-- The same integral singular chains underlying `integralSingularHomology`. -/
def integralSingularChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)


/-- Inclusion of an arbitrary subspace with its inherited topology. -/
def subspaceInclusion {X : Type} [TopologicalSpace X] (U : Set X) :
    TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance {X : Type} [TopologicalSpace X] (U : Set X) : Mono (subspaceInclusion U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

end


section
open CategoryTheory Limits ContinuousMap

/-- An actual homotopy equivalence induces an integral homology isomorphism. -/
def integralHomologyHomotopyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of Y) where
  hom := (integralSingularHomology n).map (TopCat.ofHom e.toFun)
  inv := (integralSingularHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.left_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.right_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)

theorem integralSingularHomology_isZero_contractible (X : Type)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralSingularHomology n).obj (TopCat.of X)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  rw [IsZero.iff_id_eq_zero]
  have h := integralSingularHomology_homotopy
    (f := TopCat.ofHom (ContinuousMap.id X))
    (g := TopCat.ofHom (ContinuousMap.const X x)) H n
  change (integralSingularHomology n).map (𝟙 (TopCat.of X)) = _ at h
  rw [CategoryTheory.Functor.map_id, integralSingularHomology_const x hn] at h
  exact h


end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Integral simplicial chains, using the same free-chain construction as
the preserved integral singular chain complex. -/
def integralSimplicialChains : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

instance integralSimplicialChains_preservesColimitsOfShape
    (J : Type) [SmallCategory J] : PreservesColimitsOfShape J integralSimplicialChains := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape J
    ((evaluation _ (Type 0)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj (ModuleCat.of ℤ ℤ))
  infer_instance

instance integralSimplicialChains_preservesMonomorphisms :
    integralSimplicialChains.PreservesMonomorphisms where
  preserves f _ := by
    unfold integralSimplicialChains
    dsimp [SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    change ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type 0) (ModuleCat ℤ)).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ))).PreservesMonomorphisms
    infer_instance

variable {X : SSet.{0}} (U V : X.Subcomplex)

/-- Chains in a union of subcomplexes form the actual pushout over their
intersection. No topological excision assertion is used. -/
theorem subcomplexChains_isPushout :
    IsPushout
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  apply integralSimplicialChains.map_isPushout
  exact SSet.Subcomplex.BicartSq.isPushout { sup_eq := rfl, inf_eq := rfl }

def subcomplexChainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (subcomplexChains_isPushout U V).shortComplex

theorem subcomplexChainSequence_shortExact : (subcomplexChainSequence U V).ShortExact := by
  have hm : Mono (subcomplexChainSequence U V).f := by
    have hm₁ : Mono (integralSimplicialChains.map
        (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) :=
      integralSimplicialChains.map_mono _
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (subcomplexChainSequence U V).g :=
    (subcomplexChains_isPushout U V).epi_shortComplex_g
  exact { exact := (subcomplexChains_isPushout U V).exact_shortComplex }

/-- The chain-level relative excision map for a union of simplicial
subcomplexes. The map is an isomorphism before taking homology. -/
def subcomplexRelativeChainIso :
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) ≅
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  let sq := subcomplexChains_isPushout U V
  haveI := isIso_cokernel_map_of_isPushout sq
  exact asIso (cokernel.map _ _ _ _ sq.w)

end

variable {X : Type} [TopologicalSpace X]

def singularSimplexMap (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    C(SimplexCategory.toTop.obj n.unop, X) :=
  (show SimplexCategory.toTop.obj n.unop ⟶ TopCat.of X from σ.down).hom

/-- Singular simplices whose entire image lies in the specified subspace. -/
def singularSubset (U : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (subspaceInclusion U))

theorem mem_singularSubset_iff (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U).obj n ↔ ∀ p, singularSimplexMap n σ p ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ p
    exact (singularSimplexMap n τ p).property
  · intro h
    refine ⟨ULift.up (TopCat.ofHom ⟨fun p => ⟨singularSimplexMap n σ p, h p⟩,
      (singularSimplexMap n σ).continuous.subtype_mk _⟩), ?_⟩
    rfl

theorem singularSubset_mono {U V : Set X} (h : U ⊆ V) :
    singularSubset U ≤ singularSubset V := by
  intro n σ hσ
  rw [mem_singularSubset_iff] at hσ ⊢
  exact fun p => h (hσ p)

theorem singularSubset_inter (U V : Set X) :
    singularSubset (U ∩ V) = singularSubset U ⊓ singularSubset V := by
  ext n σ
  rw [mem_singularSubset_iff]
  change (∀ p, singularSimplexMap n σ p ∈ U ∩ V) ↔
    σ ∈ (singularSubset U).obj n ∧ σ ∈ (singularSubset V).obj n
  simp only [Set.mem_inter_iff, mem_singularSubset_iff]
  exact forall_and

theorem singularSubset_univ : singularSubset (Set.univ : Set X) = ⊤ := by
  ext n σ
  simp [mem_singularSubset_iff]

/-- Identification with singular simplices of the actual subspace,
including its inherited topology, rather than a replacement chain theory. -/
def singularSubsetIso (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (singularSubset U).toSSet := by
  have : Mono (TopCat.toSSet.map (subspaceInclusion U)) :=
    TopCat.toSSet.map_mono _
  let e := asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (subspaceInclusion U)))
  exact e

@[simp] theorem singularSubsetIso_hom_ι (U : Set X) :
    (singularSubsetIso U).hom ≫ (singularSubset U).ι =
      TopCat.toSSet.map (subspaceInclusion U) := rfl

@[simp] theorem singularSubsetIso_hom_ι_assoc : type_of% (reassoc_of% @singularSubsetIso_hom_ι) :=
  @(reassoc_of% @singularSubsetIso_hom_ι)

def singularSubsetChainsIso (U : Set X) :
    integralSingularChains.obj (TopCat.of U) ≅
      integralSimplicialChains.obj (singularSubset U).toSSet :=
  integralSimplicialChains.mapIso (singularSubsetIso U)

/-- The complex of simplices small for the two-set family. Its simplices
lie wholly in one member, which need not hold for an arbitrary singular simplex. -/
def smallSingularSet (U V : Set X) : SSet.{0} :=
  (singularSubset U ⊔ singularSubset V).toSSet

def smallSingularChains (U V : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSimplicialChains.obj (smallSingularSet U V)

def smallSingularChainInclusion (U V : Set X) :
    smallSingularChains U V ⟶ integralSingularChains.obj (TopCat.of X) :=
  integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι

instance (U V : Set X) : Mono (smallSingularChainInclusion U V) := by
  exact integralSimplicialChains.map_mono (singularSubset U ⊔ singularSubset V).ι

theorem mem_smallSingularSet_iff (U V : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U ⊔ singularSubset V).obj n ↔
      (∀ p, singularSimplexMap n σ p ∈ U) ∨
      (∀ p, singularSimplexMap n σ p ∈ V) := by
  change (σ ∈ (singularSubset U).obj n ∨ σ ∈ (singularSubset V).obj n) ↔ _
  simp only [mem_singularSubset_iff]

/-- Proven gluing sequence for actual small singular chains. A quasi-isomorphism
from small to full chains is a separate subdivision theorem. -/
def smallSingularChainSequence (U V : Set X) :=
  subcomplexChainSequence (singularSubset U) (singularSubset V)

theorem smallSingularChainSequence_shortExact (U V : Set X) :
    (smallSingularChainSequence U V).ShortExact :=
  subcomplexChainSequence_shortExact _ _

end

open CategoryTheory Topology Filter
section
variable {P X : Type} [PseudoMetricSpace P] [CompactSpace P] [TopologicalSpace X]

/-- A sufficiently small subset of the domain of one singular simplex is
carried into one member of a two-set open cover. -/
theorem continuousMap_cover_mesh (σ : C(P, X)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ a ∈ U) ∨ (∀ a ∈ s, σ a ∈ V) := by
  let c : Bool → Set P := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hc : ∀ b, IsOpen (c b) := by
    intro b
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hcover : (Set.univ : Set P) ⊆ ⋃ b, c b := by
    intro p _
    have hp : σ p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hp with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hball a (Set.mem_univ _)
    have hin : ∀ p ∈ s, p ∈ c b := fun p hp => hb (hs p hp a ha)
    cases b
    · exact Or.inr hin
    · exact Or.inl hin
  · exact Or.inl (fun a ha => (he ⟨a, ha⟩).elim)

/-- A single positive mesh works simultaneously for a finite collection
of continuous simplices, as required for a finite singular chain. -/
theorem finite_continuousMaps_cover_mesh {ι : Type} (F : Finset ι) (σ : ι → C(P, X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ i ∈ F, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨δ, hδ, hsmall⟩ := continuousMap_cover_mesh (σ i) U V hU hV hUV
    obtain ⟨ε, hε, hF⟩ := ih
    refine ⟨min δ ε, lt_min hδ hε, fun j hj s hs => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hsmall s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_left _ _))
    · exact hF j hj s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_right _ _))

/-- Geometric decay of mesh supplies one subdivision depth for an entire
finite chain. This proves the compactness/limit step; construction of a
subdivision chain operator with this bound remains separate. -/
theorem finite_continuousMaps_eventually_small {ι : Type} (F : Finset ι)
    (σ : ι → C(P, X)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (L c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i ∈ F, ∀ s : Set P,
      (∀ a ∈ s, ∀ b ∈ s, dist a b ≤ L * c ^ k) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  obtain ⟨δ, hδ, hmesh⟩ := finite_continuousMaps_cover_mesh F σ U V hU hV hUV
  have hlim : Tendsto (fun k : ℕ => L * c ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).const_mul L
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun k hk i hi s hs => hmesh i hi s
    (fun a ha b hb => (hs a ha b hb).trans_lt (hN k hk))⟩

open Simplicial
variable {X : Type} [TopologicalSpace X]

/-- The finite mesh estimate applies to the actual standard-simplex
coordinates of the library's singular simplices. -/
theorem singularSimplices_cover_mesh (n : ℕ)
    (F : Finset ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ σ ∈ F, ∀ s : Set (stdSimplex ℝ (Fin (n+1))),
      (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ U) ∨
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ V) :=
  finite_continuousMaps_cover_mesh F (TopCat.toSSetObjEquiv _ _) U V hU hV hUV

end




section
open CategoryTheory Limits AlgebraicTopology

section
variable {X : Type} [TopologicalSpace X]

/-- Inclusion between subspaces of the same ambient space. -/
def subspaceInclusionOfLE {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

instance {U V : Set X} (h : U ⊆ V) : Mono (subspaceInclusionOfLE h) := by
  apply (TopCat.mono_iff_injective _).mpr
  intro a b he
  exact Subtype.ext (congrArg (fun z : V => z.val) he)

@[simp] theorem subspaceInclusionOfLE_comp {U V : Set X} (h : U ⊆ V) :
    subspaceInclusionOfLE h ≫ subspaceInclusion V = subspaceInclusion U := rfl

@[simp] theorem subspaceInclusionOfLE_comp_assoc : type_of% (reassoc_of% @subspaceInclusionOfLE_comp) :=
  @(reassoc_of% @subspaceInclusionOfLE_comp)

theorem singularSubsetIso_naturality {U V : Set X} (h : U ⊆ V) :
    (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE (singularSubset_mono h) =
      TopCat.toSSet.map (subspaceInclusionOfLE h) ≫ (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [← Functor.map_comp, Category.assoc]

def singularIntersectionIso (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)) ≅ (singularSubset U ⊓ singularSubset V).toSSet :=
  singularSubsetIso (U ∩ V) ≪≫ SSet.Subcomplex.eqToIso (singularSubset_inter U V)

theorem singularIntersectionIso_left (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
        (singularSubsetIso U).hom := by
  apply (cancel_mono (singularSubset U).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

theorem singularIntersectionIso_right (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)) ≫
        (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

def singularIntoSmallLeft (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ smallSingularSet U V :=
  (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

def singularIntoSmallRight (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ smallSingularSet U V :=
  (singularSubsetIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

theorem smallSingularSet_isPushout (U V : Set X) :
    IsPushout
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularIntoSmallLeft U V) (singularIntoSmallRight U V) := by
  have h := SSet.Subcomplex.BicartSq.isPushout
    (X := TopCat.toSSet.obj (TopCat.of X))
    (A₁ := singularSubset U ⊓ singularSubset V)
    (A₂ := singularSubset U) (A₃ := singularSubset V)
    (A₄ := singularSubset U ⊔ singularSubset V) { sup_eq := rfl, inf_eq := rfl }
  exact h.of_iso' (singularIntersectionIso U V) (singularSubsetIso U)
    (singularSubsetIso V) (Iso.refl _) (singularIntersectionIso_left U V)
    (singularIntersectionIso_right U V) (Category.comp_id (singularIntoSmallLeft U V)).symm
    (Category.comp_id (singularIntoSmallRight U V)).symm

def singularChainsIntoSmallLeft (U V : Set X) :
    integralSingularChains.obj (TopCat.of U) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallLeft U V)

def singularChainsIntoSmallRight (U V : Set X) :
    integralSingularChains.obj (TopCat.of V) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallRight U V)

@[simp] theorem singularChainsIntoSmallLeft_inclusion (U V : Set X) :
    singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion U) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallLeft]
  rfl

@[simp] theorem singularChainsIntoSmallLeft_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallLeft_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallLeft_inclusion)

@[simp] theorem singularChainsIntoSmallRight_inclusion (U V : Set X) :
    singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion V) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallRight]
  rfl

@[simp] theorem singularChainsIntoSmallRight_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallRight_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallRight_inclusion)

theorem smallSingularChains_isPushout (U V : Set X) :
    IsPushout
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) :=
  integralSimplicialChains.map_isPushout (smallSingularSet_isPushout U V)

/-- Mayer–Vietoris chain sequence for genuine subspaces, with the complex
of small chains at the right. No open-cover comparison is assumed. -/
def smallMayerVietorisSequence (U V : Set X) :=
  (smallSingularChains_isPushout U V).shortComplex

theorem smallMayerVietorisSequence_shortExact (U V : Set X) :
    (smallMayerVietorisSequence U V).ShortExact := by
  have hm₁ : Mono (integralSingularChains.map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) := by
    unfold integralSingularChains
    infer_instance
  have hm : Mono (smallMayerVietorisSequence U V).f := by
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (smallMayerVietorisSequence U V).g :=
    (smallSingularChains_isPushout U V).epi_shortComplex_g
  exact { exact := (smallSingularChains_isPushout U V).exact_shortComplex }

def smallMayerVietorisBoundary (U V : Set X) (n : ℕ) :
    (smallSingularChains U V).homology (n+1) ⟶
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δ (n+1) n rfl

theorem smallMayerVietoris_exact (U V : Set X) (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).comp_δ (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₃ (n+1) n rfl

end


end

section
open CategoryTheory Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Exactness at the intersection term of the actual small-chain sequence. -/
theorem smallMayerVietoris_exact_at_intersection (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).δ_comp (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₁ (n+1) n rfl

/-- Exactness at the homology of the sum of the two subspace complexes. -/
theorem smallMayerVietoris_exact_at_sum (n : ℕ) :
    ((smallMayerVietorisSequence U V).map
      (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₂ n

theorem homology_biprod_isZero (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (hC : IsZero (C.homology n)) (hD : IsZero (D.homology n)) :
    IsZero ((C ⊞ D).homology n) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have hfst : F.map (biprod.fst : C ⊞ D ⟶ C) = 0 := hC.eq_of_tgt _ _
  have hsnd : F.map (biprod.snd : C ⊞ D ⟶ D) = 0 := hD.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (C ⊞ D)) = 0
  rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hfst, hsnd, zero_comp, zero_comp, add_zero]

theorem smallMayerVietoris_sum_isZero [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smallMayerVietorisSequence U V).X₂.homology n) :=
  homology_biprod_isZero _ _ n
    (integralSingularHomology_isZero_contractible U n hn)
    (integralSingularHomology_isZero_contractible V n hn)

/-- For two contractible subspaces, the actual small-chain connecting map
is an isomorphism in degrees at least two. Full singular homology still
requires the small-to-full comparison theorem. -/
def smallMayerVietorisBoundaryIso [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallSingularChains U V).homology (n+1) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δIso (n+1) n rfl
    (smallMayerVietoris_sum_isZero U V (n+1) (Nat.succ_ne_zero n))
    (smallMayerVietoris_sum_isZero U V n hn)

theorem smallMayerVietorisBoundaryIso_hom [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallMayerVietorisBoundaryIso U V n hn).hom = smallMayerVietorisBoundary U V n := rfl

end


section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Ordered tuples, with deletion and repetition of vertices. -/
def tupleSSet (E : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → E
  map f := ↾fun v => v ∘ f.unop.toOrderHom

abbrev tupleChains (E : Type) := (tupleSSet E).chainComplex (ModuleCat.of ℤ ℤ)
abbrev tupleGen {E : Type} {n : ℕ} (v : Fin (n+1) → E) :
    ModuleCat.of ℤ ℤ ⟶ (tupleChains E).X n := (tupleSSet E).ιChainComplex v

/-- Maps from tuple chains are determined by their values on tuple generators. -/
theorem tupleChains_hom_ext {E : Type} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (tupleChains E).X n ⟶ T}
    (h : ∀ v : Fin (n+1) → E, tupleGen v ≫ f = tupleGen v ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

theorem tupleGen_d {E : Type} {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ (tupleChains E).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • tupleGen (v ∘ i.succAbove) := by
  exact SSet.ιChainComplex_d (tupleSSet E) (ModuleCat.of ℤ ℤ) v

theorem tupleGen_d_assoc : type_of% (reassoc_of% @tupleGen_d) :=
  @(reassoc_of% @tupleGen_d)

/-- Prepending a fixed vertex, extended linearly on actual free chains. -/
def tupleCone {E : Type} (p : E) (n : ℕ) :
    (tupleChains E).X n ⟶ (tupleChains E).X (n+1) :=
  Sigma.desc (fun v => tupleGen (Fin.cons p v))

@[simp] theorem tupleGen_cone {E : Type} (p : E) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ tupleCone p n = tupleGen (Fin.cons p v) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_cone_assoc : type_of% (reassoc_of% @tupleGen_cone) :=
  @(reassoc_of% @tupleGen_cone)

/-- Augmentation of zero-chains. -/
def tupleAugmentation (E : Type) : (tupleChains E).X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Sigma.desc (fun _ => 𝟙 _)

@[simp] theorem tupleGen_augmentation {E : Type} (v : Fin 1 → E) :
    tupleGen v ≫ tupleAugmentation E = 𝟙 _ := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_augmentation_assoc : type_of% (reassoc_of% @tupleGen_augmentation) :=
  @(reassoc_of% @tupleGen_augmentation)

@[simp] theorem tuple_d_augmentation (E : Type) :
    (tupleChains E).d 1 0 ≫ tupleAugmentation E = 0 := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_d]
  simp [Fin.sum_univ_two]

@[simp] theorem tuple_d_augmentation_assoc : type_of% (reassoc_of% @tuple_d_augmentation) :=
  @(reassoc_of% @tuple_d_augmentation)

theorem tupleCone_d_zero {E : Type} (p : E) :
    tupleCone p 0 ≫ (tupleChains E).d 1 0 =
      𝟙 _ - tupleAugmentation E ≫ tupleGen (fun _ : Fin 1 => p) := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  have hzero : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by ext i; simp
  have hone : Fin.cons p v ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => p) := by
    ext i
    fin_cases i
    rfl
  change (∑ i : Fin 2, (-1 : ℤ)^i.val • tupleGen (Fin.cons p v ∘ i.succAbove)) = tupleGen v ≫ _
  simp only [Fin.sum_univ_two, hzero, hone, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, Category.comp_id,
    tupleGen_augmentation_assoc, sub_eq_add_neg, Preadditive.comp_add, Preadditive.comp_neg]

theorem tupleCone_d_zero_assoc : type_of% (reassoc_of% @tupleCone_d_zero) :=
  @(reassoc_of% @tupleCone_d_zero)

/-- The cone boundary identity in positive degree. -/
theorem tupleCone_d {E : Type} (p : E) (n : ℕ) :
    tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - (tupleChains E).d (n+1) n ≫ tupleCone p n := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, tupleGen_d]
  rw [Fin.sum_univ_succ]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, tupleGen_cone,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  have hzero : Fin.cons p v ∘ (0 : Fin (n+3)).succAbove = v := by
    ext i
    simp
  have hsucc (i : Fin (n+2)) :
      Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
    ext j
    cases j using Fin.cases <;> simp [Function.comp_def]
  simp only [hzero, hsucc, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem tupleCone_d_assoc : type_of% (reassoc_of% @tupleCone_d) :=
  @(reassoc_of% @tupleCone_d)

variable {E : Type}

/-- A center is chosen for each positive-dimensional tuple. The chain
identity does not require a metric; barycenters will supply mesh control. -/
def tupleSubdivisionMap (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X n := fun n => match n with
  | 0 => 𝟙 _
  | n+1 => Sigma.desc (fun v => tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n)

@[simp]
theorem tupleSubdivisionMap_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionMap b 0 = 𝟙 _ := rfl

@[simp] theorem tupleGen_subdivision_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionMap b (n+1) =
      tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_subdivision_succ_assoc : type_of% (reassoc_of% @tupleGen_subdivision_succ) :=
  @(reassoc_of% @tupleGen_subdivision_succ)

/-- Subdivision commutes with the actual alternating boundary. -/
theorem tupleSubdivisionMap_d (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionMap b (n+1) ≫ (tupleChains E).d (n+1) n =
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionMap b n := by
  induction n with
  | zero =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [tupleSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [tupleCone_d_zero]
    simp [Preadditive.comp_sub, ← Category.assoc]
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_d, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionMap b (n+1)), ih]
    simp [← Category.assoc]

theorem tupleSubdivisionMap_d_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_d) :=
  @(reassoc_of% @tupleSubdivisionMap_d)

/-- A constructed chain endomorphism, for any supplied centers. -/
def tupleSubdivision (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleChains E ⟶ tupleChains E :=
  ChainComplex.ofHom (tupleSubdivisionMap b) (tupleSubdivisionMap_d b)

/-- The prism is filled by a cone after subtracting its prescribed boundary.
This recursion constructs the homotopy; it is not a homotopy premise. -/
def tupleSubdivisionPrism (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X (n+1) := fun n => match n with
  | 0 => 0
  | n+1 => Sigma.desc (fun v =>
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1))

@[simp]
theorem tupleSubdivisionPrism_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionPrism b 0 = 0 := rfl

@[simp] theorem tupleGen_prism_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionPrism b (n+1) =
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_prism_succ_assoc : type_of% (reassoc_of% @tupleGen_prism_succ) :=
  @(reassoc_of% @tupleGen_prism_succ)

/-- A cone fills every positive-dimensional cycle in tuple chains. -/
theorem tupleCone_cycle (p : E) (n : ℕ) {A : ModuleCat.{0} ℤ}
    (z : A ⟶ (tupleChains E).X (n+1))
    (hz : z ≫ (tupleChains E).d (n+1) n = 0) :
    z ≫ tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) = z := by
  rw [tupleCone_d, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz]
  simp only [zero_comp, sub_zero]

/-- The full positive-degree chain-homotopy equation. -/
theorem tupleSubdivisionPrism_equation (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionPrism b (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - tupleSubdivisionMap b (n+1) -
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n := by
  induction n with
  | zero =>
    have hcycle : (𝟙 _ - tupleSubdivisionMap b 1 -
        (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫
        (tupleChains E).d 1 0 = 0 := by
      rw [tupleSubdivisionPrism_zero, comp_zero, sub_zero, Preadditive.sub_comp,
        Category.id_comp, tupleSubdivisionMap_d, tupleSubdivisionMap_zero, Category.comp_id]
      exact sub_self _
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    change (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
      tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫ _ = _
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
        tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0 =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b 1 -
          (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ 0 _ (by rw [Category.assoc, hcycle, comp_zero])
  | succ n ih =>
    have hcycle :
        (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) ≫
          (tupleChains E).d (n+2) (n+1) = 0 := by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        tupleSubdivisionMap_d, ih, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.d_comp_d_assoc, zero_comp]
      abel
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+2) -
        tupleGen v ≫ (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1) =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ (n+1) _ (by rw [Category.assoc, hcycle, comp_zero])

def chainHomotopyOfComponents {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f g : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n+1))
    (hzero : f.f 0 = h 0 ≫ Q.d 1 0 + g.f 0)
    (hsucc : ∀ n, f.f (n+1) = P.d (n+1) n ≫ h n +
      h (n+1) ≫ Q.d (n+2) (n+1) + g.f (n+1)) : Homotopy f g where
  hom i j := if e : i+1 = j then h i ≫ eqToHom (congrArg Q.X e) else 0
  zero i j h' := by simp_all [ComplexShape.down_Rel]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id, zero_add] using hzero
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id] using hsucc n

/-- Subdivision is chain homotopic to the identity. -/
def tupleSubdivisionHomotopy (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    Homotopy (𝟙 (tupleChains E)) (tupleSubdivision b) :=
  chainHomotopyOfComponents _ _ (tupleSubdivisionPrism b)
    (by simp [tupleSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + tupleSubdivisionMap b (n+1)
      rw [tupleSubdivisionPrism_equation]
      abel)

end

variable {E F : Type}

/-- Applying a function to each vertex defines a simplicial map. -/
def tupleSSetMap (f : E → F) : tupleSSet E ⟶ tupleSSet F where
  app _ := ↾fun v => f ∘ v

abbrev tupleChainMap (f : E → F) : tupleChains E ⟶ tupleChains F :=
  SSet.chainComplexMap (tupleSSetMap f) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_map (f : E → F) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ (tupleChainMap f).f n = tupleGen (f ∘ v) := by
  exact SSet.ι_chainComplexMap_f (X := tupleSSet E) (Y := tupleSSet F)
    (f := tupleSSetMap f) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_map_assoc : type_of% (reassoc_of% @tupleGen_map) :=
  @(reassoc_of% @tupleGen_map)

theorem tupleCone_map (f : E → F) (p : E) (n : ℕ) :
    tupleCone p n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleCone (f p) n := by
  apply tupleChains_hom_ext
  intro v
  simp only [← Category.assoc, tupleGen_cone, tupleGen_map, Fin.comp_cons]

theorem tupleCone_map_assoc : type_of% (reassoc_of% @tupleCone_map) :=
  @(reassoc_of% @tupleCone_map)

/-- Naturality of subdivision for center-preserving vertex maps. -/
theorem tupleSubdivisionMap_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionMap b n ≫ (tupleChainMap f).f n =
      (tupleChainMap f).f n ≫ tupleSubdivisionMap c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc (tupleSubdivisionMap b n), ih]
    simp only [Category.assoc, ← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ]

theorem tupleSubdivisionMap_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_naturality) :=
  @(reassoc_of% @tupleSubdivisionMap_naturality)

/-- The explicit subdivision homotopy has the same naturality. -/
theorem tupleSubdivisionPrism_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionPrism b n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleSubdivisionPrism c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc]
    simp only [Preadditive.sub_comp, Category.assoc,
      tupleSubdivisionMap_naturality b c f hb, ih]
    simp only [← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ, tupleGen_subdivision_succ_assoc, Category.assoc, tupleGen_prism_succ,
      Preadditive.sub_comp, Category.assoc]

theorem tupleSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionPrism_naturality) :=
  @(reassoc_of% @tupleSubdivisionPrism_naturality)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section
variable {E F : Type}

/-- Integral chains spanned by tuples satisfying a specified support condition. -/
def tupleChainSpan {n : ℕ} (P : (Fin (n+1) → E) → Prop) :
    Submodule ℤ ((tupleChains E).X n) :=
  Submodule.span ℤ {c | ∃ v, P v ∧ c = tupleGen v (1 : ℤ)}

theorem tupleGen_mem_span {n : ℕ} {P : (Fin (n+1) → E) → Prop}
    (v : Fin (n+1) → E) (hv : P v) : tupleGen v (1 : ℤ) ∈ tupleChainSpan P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- To control a linear operator on supported chains, it suffices to control
each supported generator. -/
theorem tupleChainSpan_map {n m : ℕ} {P : (Fin (n+1) → E) → Prop}
    {Q : (Fin (m+1) → F) → Prop}
    (L : (tupleChains E).X n ⟶ (tupleChains F).X m)
    (hL : ∀ v, P v → L (tupleGen v (1 : ℤ)) ∈ tupleChainSpan Q)
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) : L c ∈ tupleChainSpan Q := by
  have h : tupleChainSpan P ≤ (tupleChainSpan Q).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro c ⟨v, hv, rfl⟩
    exact hL v hv
  exact h hc

theorem tupleChainSpan_mono {n : ℕ} {P Q : (Fin (n+1) → E) → Prop}
    (h : ∀ v, P v → Q v) : tupleChainSpan P ≤ tupleChainSpan Q := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  exact tupleGen_mem_span v (h v hv)

/-- Coning preserves the support condition exactly when prepending its
vertex preserves the generator condition. -/
theorem tupleCone_mem_span {n : ℕ} (p : E)
    {P : (Fin (n+1) → E) → Prop} {Q : (Fin (n+2) → E) → Prop}
    (h : ∀ v, P v → Q (Fin.cons p v))
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) :
    tupleCone p n c ∈ tupleChainSpan Q := by
  apply tupleChainSpan_map (tupleCone p n) (fun v hv => ?_) hc
  change (tupleGen v ≫ tupleCone p n) (1 : ℤ) ∈ _
  rw [tupleGen_cone]
  exact tupleGen_mem_span _ (h v hv)

/-- The recursive subdivision formula evaluated as an actual chain. -/
theorem tupleSubdivision_gen_value (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleSubdivisionMap b (n+1) (tupleGen v (1 : ℤ)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        tupleCone (b n v) n (tupleSubdivisionMap b n (tupleGen (v ∘ i.succAbove) (1 : ℤ))) := by
  change (tupleGen v ≫ tupleSubdivisionMap b (n+1)) (1 : ℤ) = _
  rw [tupleGen_subdivision_succ, ← Category.assoc, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  change ((∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (tupleGen (v ∘ i.succAbove) ≫ tupleSubdivisionMap b n ≫ tupleCone (b n v) n)).hom) (1 : ℤ) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    ModuleCat.hom_comp]

  apply Finset.sum_congr rfl
  intro i hi
  rfl

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

/-- Affine interpolation of vertices in an actual standard simplex. -/
def simplexCombination {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) : stdSimplex ℝ κ :=
  ⟨∑ i, t.val i • (v i).val,
    (convex_stdSimplex ℝ κ).sum_mem (fun i _ => t.2.1 i)
      t.2.2 (fun i _ => (v i).property)⟩

@[simp]
theorem simplexCombination_coe {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    (simplexCombination v t).val = ∑ index, t.val index • (v index).val := rfl

/-- Interpolation is continuous in the barycentric coordinates. -/
def simplexCombinationMap {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) : C(stdSimplex ℝ ι, stdSimplex ℝ κ) :=
  ⟨simplexCombination v, by
    apply (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff).mpr
    change Continuous (fun point => (simplexCombination v point).val)
    simp only [simplexCombination_coe]
    apply continuous_finsetSum
    intro index _
    exact ((continuous_apply index).comp continuous_subtype_val).smul continuous_const⟩

@[simp]
theorem simplexCombination_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → stdSimplex ℝ κ) (i : ι) :
    simplexCombination v (stdSimplex.single i) = v i := by
  apply Subtype.ext
  simp only [simplexCombination_coe, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

@[simp]
theorem simplexCombination_vertices {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : stdSimplex ℝ ι) : simplexCombination stdSimplex.single t = t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- Interpolation intertwines vertex reindexing with the genuine
standard-simplex map, including all cofaces. -/
theorem simplexCombination_reindex {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : κ → stdSimplex ℝ μ) (f : ι → κ) (t : stdSimplex ℝ ι) :
    simplexCombination (v ∘ f) t = simplexCombination v (stdSimplex.map f t) := by
  classical
  apply Subtype.ext
  rw [simplexCombination_coe, simplexCombination_coe]
  change (∑ i, t.val i • (v (f i)).val) =
    ∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • (v j).val
  simp only [FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_smul]
  trans ∑ j, ∑ i ∈ Finset.univ.filter (fun i' => f i' = j), t.val i • (v (f i)).val
  · exact (Finset.sum_fiberwise Finset.univ f _).symm
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

/-- Affine maps of the target simplex commute with interpolation. -/
theorem simplexCombination_map {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : ι → stdSimplex ℝ κ) (f : κ → μ) (t : stdSimplex ℝ ι) :
    stdSimplex.map f (simplexCombination v t) =
      simplexCombination (stdSimplex.map f ∘ v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (simplexCombination v t).val =
    (simplexCombination (stdSimplex.map f ∘ v) t).val
  rw [simplexCombination_coe, simplexCombination_coe, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (FunOnFinite.linearMap ℝ ℝ f) _ _

/-- Barycenter of a tuple in the ambient standard simplex. -/
def simplexTupleCenter {κ : Type} [Fintype κ] (n : ℕ)
    (v : Fin (n+2) → stdSimplex ℝ κ) : stdSimplex ℝ κ :=
  simplexCombination v stdSimplex.barycenter

@[simp]
theorem simplexTupleCenter_map {κ μ : Type} [Fintype κ] [Fintype μ]
    (f : κ → μ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) :
    stdSimplex.map f (simplexTupleCenter n v) =
      simplexTupleCenter n (stdSimplex.map f ∘ v) :=
  simplexCombination_map v f _

/-- A convex combination stays within any common distance bound from a point. -/
theorem simplexCombination_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) (p : stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i, dist (v i) p ≤ D) :
    dist (simplexCombination v t) p ≤ D := by
  have he : (simplexCombination v t).val - p.val =
      ∑ i, t.val i • ((v i).val - p.val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul,
      simplexCombination_coe]
  change ‖(simplexCombination v t).val - p.val‖ ≤ D
  rw [he]
  calc
    ‖∑ i, t.val i • ((v i).val - p.val)‖ ≤
      ∑ i, ‖t.val i • ((v i).val - p.val)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (v i) p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 i)]
      rfl
    _ ≤ ∑ i, t.val i * D :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (t.2.1 i))
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Affine interpolation cannot increase a bound on pairwise vertex distances. -/
theorem simplexCombination_pair_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (s t : stdSimplex ℝ ι)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexCombination v s) (simplexCombination v t) ≤ D := by
  apply simplexCombination_dist_le
  intro i
  rw [dist_comm]
  exact simplexCombination_dist_le v t (v i) D (fun j => hv j i)

/-- Averaging N vertices has distance at most (N-1)/N times the original
mesh from every vertex. This includes repeated vertices. -/
theorem simplexTupleCenter_vertex_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (D : ℝ)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (n+2)) :
    dist (simplexTupleCenter n v) (v j) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have he : (simplexTupleCenter n v).val - (v j).val =
      (n+2 : ℝ)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    simp only [simplexTupleCenter, simplexCombination_coe, stdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_univ]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [ne_of_gt hn]
  change ‖(simplexTupleCenter n v).val - (v j).val‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hsum : ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+1 : ℝ) * D := by
    calc
      ‖∑ i, ((v i).val - (v j).val)‖ ≤
        ∑ i, ‖(v i).val - (v j).val‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n+2), if i = j then 0 else D := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : i = j
        · subst i; simp
        · have distance_bound : ‖(v i).val - (v j).val‖ ≤ D := hv i j
          simpa [h] using distance_bound
      _ = (n+1 : ℝ) * D := by
        have hh (i : Fin (n+2)) : (if i = j then 0 else D) = D - (if i = j then D else 0) := by
          split_ifs <;> simp
        simp_rw [hh]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        ring
  calc
    (n+2 : ℝ)⁻¹ * ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+2 : ℝ)⁻¹ * ((n+1) * D) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = _ := by ring

/-- Every point of the old affine simplex is close to its barycenter with
the strict dimension-dependent contraction factor. -/
theorem simplexTupleCenter_combination_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (t : stdSimplex ℝ (Fin (n+2)))
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexTupleCenter n v) (simplexCombination v t) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  rw [dist_comm]
  exact simplexCombination_dist_le v t _ _ (fun i => by
    rw [dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i)

abbrev standardSimplexSpace (k : ℕ) : TopCat.{0} :=
  TopCat.of (stdSimplex ℝ (Fin (k+1)))

/-- A continuous simplex as an element of the library singular set. -/
def singularSimplexOfMap {X : TopCat.{0}} {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n+1)), X)) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv X _).symm f

abbrev singularGen {X : TopCat.{0}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (integralSingularChains.obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ

/-- Maps from singular chains are determined by their values on singular simplices. -/
theorem singularChains_hom_ext {X : TopCat.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (integralSingularChains.obj X).X n ⟶ T}
    (h : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ ≫ f = singularGen σ ≫ g) :
    f = g := SSet.chainComplex_hom_ext h

/-- Interpolation into actual singular simplices, in every degree. -/
def simplexAffineSSet (k : ℕ) :
    tupleSSet (stdSimplex ℝ (Fin (k+1))) ⟶ TopCat.toSSet.obj (standardSimplexSpace k) where
  app n := ↾fun v => singularSimplexOfMap (simplexCombinationMap v)
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply (TopCat.toSSetObjEquiv _ b).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (v ∘ f.unop.toOrderHom) t =
      simplexCombination v (stdSimplex.map f.unop.toOrderHom t)
    exact simplexCombination_reindex v f.unop.toOrderHom t

abbrev simplexAffineChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  SSet.chainComplexMap (simplexAffineSSet k) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_affine {k n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (k+1))) :
    tupleGen v ≫ (simplexAffineChains k).f n =
      singularGen (singularSimplexOfMap (simplexCombinationMap v)) :=
  SSet.ι_chainComplexMap_f (X := tupleSSet _) (Y := TopCat.toSSet.obj _)
    (f := simplexAffineSSet k) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_affine_assoc : type_of% (reassoc_of% @tupleGen_affine) :=
  @(reassoc_of% @tupleGen_affine)

def standardSimplexMap {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    standardSimplexSpace k ⟶ standardSimplexSpace l :=
  TopCat.ofHom ⟨stdSimplex.map f, stdSimplex.continuous_map (S := ℝ) f⟩

/-- Interpolation is natural in affine maps of ambient simplex coordinates. -/
theorem simplexAffineSSet_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleSSetMap (stdSimplex.map f) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (standardSimplexMap f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  apply (TopCat.toSSetObjEquiv _ n).injective
  apply ContinuousMap.ext
  intro t
  change simplexCombination (stdSimplex.map f ∘ v) t =
    stdSimplex.map f (simplexCombination v t)
  exact (simplexCombination_map v f t).symm

theorem simplexAffineChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, simplexAffineSSet_naturality]

theorem simplexAffineChains_naturality_assoc : type_of% (reassoc_of% @simplexAffineChains_naturality) :=
  @(reassoc_of% @simplexAffineChains_naturality)

/-- The identity simplex is the interpolation of its actual vertices. -/
@[simp] theorem tupleGen_vertices_affine (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) ≫ (simplexAffineChains n).f n =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  rw [tupleGen_affine]
  congr 2
  apply ContinuousMap.ext
  intro t
  exact simplexCombination_vertices t

@[simp] theorem tupleGen_vertices_affine_assoc : type_of% (reassoc_of% @tupleGen_vertices_affine) :=
  @(reassoc_of% @tupleGen_vertices_affine)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Barycentric subdivision followed by actual affine singular interpolation. -/
def simplexSubdivisionChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k

/-- The corresponding interpolated chain homotopy components. -/
def simplexSubdivisionPrism (k n : ℕ) :
    (tupleChains (stdSimplex ℝ (Fin (k+1)))).X n ⟶
      (integralSingularChains.obj (standardSimplexSpace k)).X (n+1) :=
  tupleSubdivisionPrism simplexTupleCenter n ≫ (simplexAffineChains k).f (n+1)

theorem simplexSubdivisionChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexSubdivisionChains l =
      simplexSubdivisionChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (tupleChainMap (stdSimplex.map f)).f n ≫
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains l).f n =
    (tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n) ≫ _
  rw [← Category.assoc, ← tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f n) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionChains_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionChains_naturality) :=
  @(reassoc_of% @simplexSubdivisionChains_naturality)

theorem simplexSubdivisionPrism_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) (n : ℕ) :
    (tupleChainMap (stdSimplex.map f)).f n ≫ simplexSubdivisionPrism l n =
      simplexSubdivisionPrism k n ≫ (integralSingularChains.map (standardSimplexMap f)).f (n+1) := by
  unfold simplexSubdivisionPrism
  rw [← Category.assoc, ← tupleSubdivisionPrism_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f (n+1)) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionPrism_naturality) :=
  @(reassoc_of% @simplexSubdivisionPrism_naturality)

/-- The subdivided universal identity simplex, as a chain in that same simplex. -/
def universalSubdivision (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X n :=
  tupleGen stdSimplex.single ≫ (simplexSubdivisionChains n).f n

def universalSubdivisionPrism (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X (n+1) :=
  tupleGen stdSimplex.single ≫ simplexSubdivisionPrism n n

theorem universalSubdivision_boundary (n : ℕ) :
    universalSubdivision (n+1) ≫ (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivision n ≫ (integralSingularChains.map (standardSimplexMap i.succAbove)).f n) := by
  unfold universalSubdivision
  rw [Category.assoc, (simplexSubdivisionChains (n+1)).comm, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrArg (fun g => g.f n) (simplexSubdivisionChains_naturality i.succAbove)
  change _ ≫ _ = _ ≫ _ at h
  rw [← h, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

theorem universalSubdivision_boundary_assoc : type_of% (reassoc_of% @universalSubdivision_boundary) :=
  @(reassoc_of% @universalSubdivision_boundary)

@[simp]
theorem universalSubdivision_zero :
    universalSubdivision 0 = singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  change tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter 0 ≫ _ = _
  rw [tupleSubdivisionMap_zero, Category.id_comp, tupleGen_vertices_affine]

@[simp]
theorem universalSubdivisionPrism_zero : universalSubdivisionPrism 0 = 0 := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  rw [tupleSubdivisionPrism_zero, zero_comp, comp_zero]

/-- The boundary of the universal prism includes the lower-dimensional prisms
on every oriented face. -/
theorem universalSubdivisionPrism_boundary (n : ℕ) :
    universalSubdivisionPrism (n+1) ≫
      (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+2) (n+1) =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) - universalSubdivision (n+1) -
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivisionPrism n ≫
          (integralSingularChains.map (standardSimplexMap i.succAbove)).f (n+1)) := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  simp only [Category.assoc]
  rw [(simplexAffineChains (n+1)).comm, ← Category.assoc (tupleSubdivisionPrism _ _),
    tupleSubdivisionPrism_equation]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    tupleGen_vertices_affine]
  change _ - universalSubdivision (n+1) - _ = _
  congr 1
  rw [← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change tupleGen _ ≫ simplexSubdivisionPrism (n+1) n =
    tupleGen _ ≫ simplexSubdivisionPrism n n ≫ _
  rw [← simplexSubdivisionPrism_naturality, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {κ : Type} [Fintype κ]

/-- The ambient convex hull of a tuple's vertices. -/
def simplexTupleHull {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) : Set (κ → ℝ) :=
  convexHull ℝ (Set.range (fun index => (v index).val))

theorem simplexTupleHull_vertex {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (i : Fin (n+1)) :
    (v i).val ∈ simplexTupleHull v := subset_convexHull ℝ _ (Set.mem_range_self i)

theorem simplexTupleHull_face {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) (i : Fin (n+2)) :
    simplexTupleHull (v ∘ i.succAbove) ⊆ simplexTupleHull v := by
  apply convexHull_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

theorem simplexTupleCenter_mem_hull {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) :
    (simplexTupleCenter n v).val ∈ simplexTupleHull v := by
  simp only [simplexTupleCenter, simplexCombination_coe]
  apply (convex_convexHull ℝ _).sum_mem
  · intro index _
    exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.1 index)
  · exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.2)
  · intro index _
    exact simplexTupleHull_vertex v index

/-- The barycenter contraction estimate holds on the entire old convex hull. -/
theorem simplexTupleCenter_hull_dist_le {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x : stdSimplex ℝ κ) (hx : x.val ∈ simplexTupleHull v) :
    dist (simplexTupleCenter n v) x ≤ ((n+1 : ℝ)/(n+2))*D := by
  have hs : simplexTupleHull v ⊆
      Metric.closedBall (simplexTupleCenter n v).val (((n+1 : ℝ)/(n+2))*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i
  exact (dist_comm _ _).le.trans (hs hx)

/-- Support condition recording both the original hull and the new mesh. -/
def tupleHullMesh {n m : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (D : ℝ)
    (w : Fin (m+1) → stdSimplex ℝ κ) : Prop :=
  (∀ i, (w i).val ∈ simplexTupleHull v) ∧ ∀ i j, dist (w i) (w j) ≤ D

/-- Every simplex in one barycentric subdivision has mesh at most n/(n+1)
times the old vertex mesh. Support is expressed in the actual free chain group. -/
theorem tupleSubdivision_mesh (n : ℕ) (v : Fin (n+1) → stdSimplex ℝ κ)
    (D : ℝ) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    tupleSubdivisionMap simplexTupleCenter n (tupleGen v (1 : ℤ)) ∈
      tupleChainSpan (tupleHullMesh v (((n : ℝ)/(n+1))*D)) := by
  induction n with
  | zero =>
    rw [tupleSubdivisionMap_zero]
    apply tupleGen_mem_span
    constructor
    · exact simplexTupleHull_vertex v
    · intro i j
      have he : i = j := Fin.ext (by omega)
      simp [he]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    rw [tupleSubdivision_gen_value]
    apply Submodule.sum_mem
    intro i hi
    refine (tupleChainSpan (tupleHullMesh v (((n+1 : ℝ)/(n+2))*D))).toAddSubgroup.zsmul_mem ?_ ((-1 : ℤ)^i.val)
    apply tupleCone_mem_span (simplexTupleCenter n v) (P := tupleHullMesh (v ∘ i.succAbove) (((n : ℝ)/(n+1))*D))
      (fun w hw => ?_) (ih (v ∘ i.succAbove) (fun a b => hv _ _))
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact simplexTupleCenter_mem_hull v
      | succ j => exact simplexTupleHull_face v i (hw.1 j)
    · have hfactor : ((n : ℝ)/(n+1))*D ≤ ((n+1 : ℝ)/(n+2))*D := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      intro a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp only [dist_self]; positivity
        | succ b =>
          exact simplexTupleCenter_hull_dist_le v D hv (w b) (simplexTupleHull_face v i (hw.1 b))
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          rw [dist_comm]
          exact simplexTupleCenter_hull_dist_le v D hv (w a) (simplexTupleHull_face v i (hw.1 a))
        | succ b => exact (hw.2 a b).trans hfactor

end

section

/-- The actual map represented by a singular simplex, with unlifted domain. -/
def singularSimplexTopMap {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : standardSimplexSpace n ⟶ X :=
  TopCat.ofHom (TopCat.toSSetObjEquiv X _ σ)

@[simp] theorem singularGen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ (integralSingularChains.map f).f n =
      singularGen ((TopCat.toSSet.map f).app _ σ) :=
  SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
    (f := TopCat.toSSet.map f) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem singularGen_map_assoc : type_of% (reassoc_of% @singularGen_map) :=
  @(reassoc_of% @singularGen_map)

theorem singularGen_boundary {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) :
    singularGen σ ≫ (integralSingularChains.obj X).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • singularGen ((TopCat.toSSet.obj X).δ i σ) :=
  SSet.ιChainComplex_d (X := TopCat.toSSet.obj X) (R := ModuleCat.of ℤ ℤ) (x := σ)

theorem singularGen_boundary_assoc : type_of% (reassoc_of% @singularGen_boundary) :=
  @(reassoc_of% @singularGen_boundary)

@[simp]
theorem singularSimplexTopMap_face {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    singularSimplexTopMap ((TopCat.toSSet.obj X).δ i σ) =
      standardSimplexMap i.succAbove ≫ singularSimplexTopMap σ := rfl

@[simp]
theorem singularSimplexTopMap_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexTopMap ((TopCat.toSSet.map f).app _ σ) = singularSimplexTopMap σ ≫ f := rfl

@[simp] theorem singularGen_identity_map {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen (singularSimplexOfMap (ContinuousMap.id _)) ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ := by
  rw [singularGen_map]
  congr 1

@[simp] theorem singularGen_identity_map_assoc : type_of% (reassoc_of% @singularGen_identity_map) :=
  @(reassoc_of% @singularGen_identity_map)

/-- Barycentric subdivision on the existing integral singular chains. -/
def singularSubdivisionMap (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f n)

@[simp] theorem singularGen_subdivision {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionMap X n = universalSubdivision n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_subdivision_assoc : type_of% (reassoc_of% @singularGen_subdivision) :=
  @(reassoc_of% @singularGen_subdivision)

theorem singularSubdivisionMap_d (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionMap X (n+1) ≫ (integralSingularChains.obj X).d (n+1) n =
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionMap X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_subdivision, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivision_boundary]
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_subdivision,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

theorem singularSubdivisionMap_d_assoc : type_of% (reassoc_of% @singularSubdivisionMap_d) :=
  @(reassoc_of% @singularSubdivisionMap_d)

/-- Constructed chain endomorphism, with no subdivision or excision hypothesis. -/
def singularSubdivision (X : TopCat.{0}) :
    integralSingularChains.obj X ⟶ integralSingularChains.obj X :=
  ChainComplex.ofHom (singularSubdivisionMap X) (singularSubdivisionMap_d X)

theorem singularSubdivision_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralSingularChains.map f ≫ singularSubdivision Y =
      singularSubdivision X ≫ integralSingularChains.map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply singularChains_hom_ext
  intro σ
  change singularGen σ ≫ (integralSingularChains.map f).f n ≫ singularSubdivisionMap Y n =
    singularGen σ ≫ singularSubdivisionMap X n ≫ (integralSingularChains.map f).f n
  simp only [singularGen_map_assoc, singularGen_subdivision, singularGen_subdivision_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivision_naturality_assoc : type_of% (reassoc_of% @singularSubdivision_naturality) :=
  @(reassoc_of% @singularSubdivision_naturality)

/-- The universal prism transported along each actual singular simplex. -/
def singularSubdivisionPrism (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1))

@[simp] theorem singularGen_prism {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionPrism X n = universalSubdivisionPrism n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_prism_assoc : type_of% (reassoc_of% @singularGen_prism) :=
  @(reassoc_of% @singularGen_prism)

@[simp]
theorem singularSubdivisionPrism_zero (X : TopCat.{0}) : singularSubdivisionPrism X 0 = 0 := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_prism, universalSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

@[simp]
theorem singularSubdivisionMap_zero (X : TopCat.{0}) : singularSubdivisionMap X 0 = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_subdivision, universalSubdivision_zero, singularGen_identity_map]
  exact (Category.comp_id _).symm

/-- The chain homotopy equation on actual singular chains in all positive degrees. -/
theorem singularSubdivisionPrism_equation (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionPrism X (n+1) ≫ (integralSingularChains.obj X).d (n+2) (n+1) =
      𝟙 _ - singularSubdivisionMap X (n+1) -
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionPrism X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_prism, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivisionPrism_boundary]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub,
    singularGen_identity_map, singularGen_subdivision]
  congr 1
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_prism,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

/-- An explicit homotopy between the identity and barycentric subdivision. -/
def singularSubdivisionHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (integralSingularChains.obj X)) (singularSubdivision X) :=
  chainHomotopyOfComponents _ _ (singularSubdivisionPrism X)
    (by simp [singularSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + singularSubdivisionMap X (n+1)
      rw [singularSubdivisionPrism_equation]
      abel)

theorem singularSubdivisionPrism_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (integralSingularChains.map f).f n ≫ singularSubdivisionPrism Y n =
      singularSubdivisionPrism X n ≫ (integralSingularChains.map f).f (n+1) := by
  apply singularChains_hom_ext
  intro σ
  simp only [singularGen_map_assoc, singularGen_prism, singularGen_prism_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @singularSubdivisionPrism_naturality) :=
  @(reassoc_of% @singularSubdivisionPrism_naturality)

/-- Subdivision acts as the identity on actual integral singular homology. -/
theorem singularSubdivision_homologyMap (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (singularSubdivision X) n = 𝟙 _ := by
  rw [← (singularSubdivisionHomotopy X).homologyMap_eq, HomologicalComplex.homologyMap_id]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every singular simplex inside the image of a small simplex remains small.
The statement uses the entire simplex image, so it also controls the prism. -/
theorem smallSimplex_carrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    SSet.Subcomplex.range (TopCat.toSSet.map (singularSimplexTopMap σ.val)) ≤
      singularSubset U ⊔ singularSubset V := by
  intro m τ hτ
  obtain ⟨η, rfl⟩ := hτ
  have hσ := (mem_smallSingularSet_iff U V _ σ.val).mp σ.property
  rw [mem_smallSingularSet_iff]
  rcases hσ with hσ | hσ
  · left
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))
  · right
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))

def smallSimplexCarrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    TopCat.toSSet.obj (standardSimplexSpace n) ⟶ smallSingularSet U V :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (singularSimplexTopMap σ.val))
    (smallSimplex_carrier U V σ)

def smallSimplexChains {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    integralSingularChains.obj (standardSimplexSpace n) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (smallSimplexCarrier U V σ)

@[simp] theorem smallSimplexChains_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSimplexChains U V σ ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (singularSimplexTopMap σ.val) := by
  erw [smallSimplexChains, smallSingularChainInclusion, ← Functor.map_comp]
  rfl

@[simp] theorem smallSimplexChains_inclusion_assoc : type_of% (reassoc_of% @smallSimplexChains_inclusion) :=
  @(reassoc_of% @smallSimplexChains_inclusion)

abbrev smallSingularGen {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChains U V).X n :=
  (smallSingularSet U V).ιChainComplex σ

/-- Maps from small chains are determined by their values on small singular simplices. -/
theorem smallSingularChains_hom_ext {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (smallSingularChains U V).X n ⟶ T}
    (h : ∀ σ : (smallSingularSet U V) _⦋n⦌,
      smallSingularGen U V σ ≫ f = smallSingularGen U V σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

@[simp] theorem smallSingularGen_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ (smallSingularChainInclusion U V).f n = singularGen σ.val :=
  SSet.ι_chainComplexMap_f (X := smallSingularSet U V) (Y := TopCat.toSSet.obj _)
    (f := (singularSubset U ⊔ singularSubset V).ι) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem smallSingularGen_inclusion_assoc : type_of% (reassoc_of% @smallSingularGen_inclusion) :=
  @(reassoc_of% @smallSingularGen_inclusion)

/-- Subdivision restricted to the actual small chain groups. -/
def smallSubdivisionMap (n : ℕ) : (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫ (smallSimplexChains U V σ).f n)

/-- The prism restricted to the same small chain groups. -/
def smallSubdivisionPrism (n : ℕ) :
    (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1))

@[simp] theorem smallGen_subdivision {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionMap U V n =
      universalSubdivision n ≫ (smallSimplexChains U V σ).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_subdivision_assoc : type_of% (reassoc_of% @smallGen_subdivision) :=
  @(reassoc_of% @smallGen_subdivision)

@[simp] theorem smallGen_prism {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionPrism U V n =
      universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_prism_assoc : type_of% (reassoc_of% @smallGen_prism) :=
  @(reassoc_of% @smallGen_prism)

theorem smallSubdivisionMap_inclusion (n : ℕ) :
    smallSubdivisionMap U V n ≫ (smallSingularChainInclusion U V).f n =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionMap (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_subdivision, Category.assoc]
  have h := congrArg (fun f => f.f n) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_subdivision]

theorem smallSubdivisionMap_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionMap_inclusion) :=
  @(reassoc_of% @smallSubdivisionMap_inclusion)

theorem smallSubdivisionPrism_inclusion (n : ℕ) :
    smallSubdivisionPrism U V n ≫ (smallSingularChainInclusion U V).f (n+1) =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionPrism (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_prism, Category.assoc]
  have h := congrArg (fun f => f.f (n+1)) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_prism]

theorem smallSubdivisionPrism_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionPrism_inclusion) :=
  @(reassoc_of% @smallSubdivisionPrism_inclusion)

/-- The restriction remains a chain map, proved by injectivity of inclusion. -/
theorem smallSubdivisionMap_d (n : ℕ) :
    smallSubdivisionMap U V (n+1) ≫ (smallSingularChains U V).d (n+1) n =
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionMap U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f n)).mp
  simp only [Category.assoc, ← (smallSingularChainInclusion U V).comm_assoc,
    ← (smallSingularChainInclusion U V).comm, smallSubdivisionMap_inclusion,
    smallSubdivisionMap_inclusion_assoc, singularSubdivisionMap_d]

def smallSubdivision : smallSingularChains U V ⟶ smallSingularChains U V :=
  ChainComplex.ofHom (smallSubdivisionMap U V) (smallSubdivisionMap_d U V)

end

section

/-- Composition of affine interpolations is affine interpolation of the images. -/
theorem simplexCombination_assoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : κ → stdSimplex ℝ μ) (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    simplexCombination w (simplexCombination v t) =
      simplexCombination (simplexCombination w ∘ v) t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

@[simp]
theorem simplexTupleCenter_combination {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → stdSimplex ℝ κ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ ι) :
    simplexCombination w (simplexTupleCenter n v) =
      simplexTupleCenter n (simplexCombination w ∘ v) :=
  simplexCombination_assoc w v _

/-- Naturality of interpolation for all affine simplex maps, not only cofaces. -/
theorem simplexAffineChains_combination {k l : ℕ}
    (v : Fin (k+1) → stdSimplex ℝ (Fin (l+1))) :
    tupleChainMap (simplexCombination v) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v)) := by
  have hs : tupleSSetMap (simplexCombination v) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (TopCat.ofHom (simplexCombinationMap v)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro w
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (simplexCombination v ∘ w) t = simplexCombination v (simplexCombination w t)
    exact (simplexCombination_assoc v w t).symm
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, hs]

/-- Interpolation intertwines tuple subdivision with singular subdivision.
This is needed for iterating the geometric mesh estimate. -/
theorem simplexAffineChains_subdivision (k : ℕ) :
    simplexAffineChains k ≫ singularSubdivision (standardSimplexSpace k) =
      tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply tupleChains_hom_ext
  intro v
  change tupleGen v ≫ (simplexAffineChains k).f n ≫ singularSubdivisionMap _ n =
    tupleGen v ≫ tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n
  rw [tupleGen_affine_assoc, singularGen_subdivision]
  change universalSubdivision n ≫
    (integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v))).f n = _
  unfold universalSubdivision simplexSubdivisionChains
  change (tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter n ≫
    (simplexAffineChains n).f n) ≫ _ = _
  have ha := congrArg (fun f => f.f n) (simplexAffineChains_combination v)
  change _ ≫ _ = _ ≫ _ at ha
  simp only [Category.assoc]
  rw [← ha, ← Category.assoc (tupleSubdivisionMap simplexTupleCenter n),
    tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_combination v)]
  simp only [Category.assoc, tupleGen_map_assoc]
  have hv : simplexCombination v ∘ stdSimplex.single = v := by
    funext i
    exact simplexCombination_vertex v i
  rw [hv]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

@[simp]
theorem smallSubdivisionMap_zero : smallSubdivisionMap U V 0 = 𝟙 _ := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 0)).mp
  rw [smallSubdivisionMap_inclusion, singularSubdivisionMap_zero]
  simp only [Category.comp_id, Category.id_comp]

@[simp]
theorem smallSubdivisionPrism_zero : smallSubdivisionPrism U V 0 = 0 := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 1)).mp
  rw [smallSubdivisionPrism_inclusion, singularSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

/-- The homotopy equation also holds before inclusion into full chains. -/
theorem smallSubdivisionPrism_equation (n : ℕ) :
    smallSubdivisionPrism U V (n+1) ≫ (smallSingularChains U V).d (n+2) (n+1) =
      𝟙 _ - smallSubdivisionMap U V (n+1) -
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionPrism U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f (n+1))).mp
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
    ← (smallSingularChainInclusion U V).comm,
    smallSubdivisionPrism_inclusion_assoc, smallSubdivisionMap_inclusion,
    smallSubdivisionPrism_inclusion, singularSubdivisionPrism_equation,
    Preadditive.comp_sub, Category.comp_id]
  rw [(smallSingularChainInclusion U V).comm_assoc]

def smallSubdivisionHomotopy : Homotopy (𝟙 (smallSingularChains U V)) (smallSubdivision U V) :=
  chainHomotopyOfComponents _ _ (smallSubdivisionPrism U V)
    (by simp [smallSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + smallSubdivisionMap U V (n+1)
      rw [smallSubdivisionPrism_equation]
      abel)

/-- Small-chain subdivision induces the identity on homology, without any
cover hypothesis. Comparison to full homology still needs eventual smallness. -/
theorem smallSubdivision_homologyMap (n : ℕ) :
    HomologicalComplex.homologyMap (smallSubdivision U V) n = 𝟙 _ := by
  rw [← (smallSubdivisionHomotopy U V).homologyMap_eq, HomologicalComplex.homologyMap_id]

theorem smallSubdivision_inclusion :
    smallSubdivision U V ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U V ≫ singularSubdivision (TopCat.of X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact smallSubdivisionMap_inclusion U V n

theorem smallSubdivision_inclusion_assoc : type_of% (reassoc_of% @smallSubdivision_inclusion) :=
  @(reassoc_of% @smallSubdivision_inclusion)

end

variable {κ : Type} [Fintype κ]

def tupleMeshSpan (n : ℕ) (D : ℝ) :
    Submodule ℤ ((tupleChains (stdSimplex ℝ κ)).X n) :=
  tupleChainSpan (fun v => ∀ i j, dist (v i) (v j) ≤ D)

/-- Subdivision contracts the mesh of an arbitrary supported affine chain. -/
theorem tupleSubdivision_mem_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) :
    tupleSubdivisionMap simplexTupleCenter n c ∈ tupleMeshSpan n (((n : ℝ)/(n+1))*D) := by
  refine tupleChainSpan_map (tupleSubdivisionMap simplexTupleCenter n) (fun v hv => ?_) hc
  exact tupleChainSpan_mono (fun w hw => hw.2) (tupleSubdivision_mesh n v D hD hv)

/-- Actual geometric decay for every iterated barycentric subdivision,
including repeated or degenerate vertices and the degree-zero case. -/
theorem tupleSubdivision_iterate_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) (k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k] c ∈
      tupleMeshSpan n (D * ((n : ℝ)/(n+1))^k) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := tupleSubdivision_mem_mesh (D * ((n : ℝ)/(n+1))^k) (by positivity) ih
    convert h using 1
    ring_nf

/-- The universal vertex tuple starts with mesh at most one in the actual
sup metric of the library's standard simplex. -/
theorem simplexVertices_mem_mesh (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ) ∈
      tupleMeshSpan n 1 := by
  apply tupleGen_mem_span
  intro i j
  change dist ((stdSimplex.single (R := ℝ) i).val)
    ((stdSimplex.single (R := ℝ) j).val) ≤ 1
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro index
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- Geometric mesh estimate for the universal subdivided simplex. -/
theorem universalTupleSubdivision_mesh (n k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k]
      (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)) ∈
      tupleMeshSpan n (((n : ℝ)/(n+1))^k) := by
  simpa only [one_mul] using tupleSubdivision_iterate_mesh 1 (by norm_num) (simplexVertices_mem_mesh n) k

/-- The mesh factor is strictly less than one in every fixed degree. -/
theorem simplexMeshFactor_lt_one (n : ℕ) : (n : ℝ)/(n+1) < 1 := by
  apply (div_lt_one (by positivity)).mpr
  linarith

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Iteration on an actual singular simplex agrees with the constructed
iterated affine subdivision inside its domain. -/
theorem singularSubdivision_iterate_gen {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) :
    (singularSubdivisionMap X n)^[k] (singularGen σ (1 : ℤ)) =
      (integralSingularChains.map (singularSimplexTopMap σ)).f n
        ((simplexAffineChains n).f n
          ((tupleSubdivisionMap simplexTupleCenter n)^[k]
            (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)))) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h := tupleGen_vertices_affine n
    have h' := singularGen_identity_map σ
    exact (ConcreteCategory.congr_hom (by
      rw [← Category.assoc, h]
      exact h' : tupleGen stdSimplex.single ≫ (simplexAffineChains n).f n ≫
        (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ) (1 : ℤ)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h := congrArg (fun f => f.f n) (simplexAffineChains_subdivision n)
    have h' := congrArg (fun f => f.f n) (singularSubdivision_naturality (singularSimplexTopMap σ))
    change (simplexAffineChains n).f n ≫ singularSubdivisionMap _ n =
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains n).f n at h
    change (integralSingularChains.map (singularSimplexTopMap σ)).f n ≫ singularSubdivisionMap X n =
      singularSubdivisionMap _ n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n at h'
    rw [← ModuleCat.comp_apply, h', ModuleCat.comp_apply,
      ← ModuleCat.comp_apply ((simplexAffineChains n).f n), h, ModuleCat.comp_apply]

/-- A singular generator that is small belongs to the actual image of the
small-chain inclusion. -/
theorem small_singularGen_mem_range {X : Type} [TopologicalSpace X] (U V : Set X)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : σ ∈ (singularSubset U ⊔ singularSubset V).obj (Opposite.op ⦋n⦌)) :
    singularGen σ (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  refine ⟨smallSingularGen U V ⟨σ, hσ⟩ (1 : ℤ), ?_⟩
  exact ConcreteCategory.congr_hom (smallSingularGen_inclusion U V ⟨σ, hσ⟩) (1 : ℤ)

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every actual singular simplex becomes a chain of small simplices after
sufficiently many applications of the constructed subdivision operator. -/
theorem singularGen_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k]
      (singularGen σ (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  let c : ℝ := (n : ℝ)/(n+1)
  obtain ⟨N, hN⟩ := finite_continuousMaps_eventually_small ({()} : Finset Unit)
    (fun _ : Unit => TopCat.toSSetObjEquiv (TopCat.of X) _ σ)
    U V hU hV hUV 1 c (by positivity) (simplexMeshFactor_lt_one n)
  refine ⟨N, fun k hk => ?_⟩
  rw [singularSubdivision_iterate_gen]
  let L := (simplexAffineChains n).f n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n
  have hspan : tupleMeshSpan n (c^k) ≤
      (LinearMap.range ((smallSingularChainInclusion U V).f n).hom).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro a ⟨v, hv, rfl⟩
    change L.hom (tupleGen v (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    dsimp only [L]
    change (tupleGen v ≫ (simplexAffineChains n).f n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n) (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    rw [tupleGen_affine_assoc, singularGen_map]
    apply small_singularGen_mem_range
    rw [mem_smallSingularSet_iff]
    have hmesh : ∀ a ∈ Set.range (simplexCombination v), ∀ b ∈ Set.range (simplexCombination v),
        dist a b ≤ 1 * c^k := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      simpa only [one_mul] using simplexCombination_pair_dist_le v s t (c^k) hv
    have h := hN k hk () (Finset.mem_singleton_self ()) _ hmesh
    rcases h with h | h
    · left
      intro p
      exact h _ ⟨p.down, rfl⟩
    · right
      intro p
      exact h _ ⟨p.down, rfl⟩
  exact hspan (universalTupleSubdivision_mesh n k)

end

/-- Every singular chain is generated by finitely many integral simplex generators.
This uses the actual coproduct universal property, with no support premise. -/
theorem singularChain_submodule_eq_top {X : TopCat.{0}} (n : ℕ)
    (S : Submodule ℤ ((integralSingularChains.obj X).X n))
    (hS : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ (1 : ℤ) ∈ S) : S = ⊤ := by
  let : Module ℤ (((integralSingularChains.obj X).X n) ⧸ S) := Submodule.Quotient.module S
  let q : (integralSingularChains.obj X).X n ⟶ ModuleCat.of ℤ (((integralSingularChains.obj X).X n) ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change S.mkQ (singularGen σ (1 : ℤ)) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hS σ)
  apply top_unique
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact ConcreteCategory.congr_hom hq a

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Chains whose iterated subdivisions eventually lie in the actual image
of the small-chain inclusion. -/
def eventuallySmallChains (n : ℕ) : Submodule ℤ ((integralSingularChains.obj (TopCat.of X)).X n) where
  carrier := {a | ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
    LinearMap.range ((smallSingularChainInclusion U V).f n).hom}
  zero_mem' := by
    refine ⟨0, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_add]
    simp only [Module.End.pow_apply]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk)) (hM k ((le_max_right N M).trans hk))
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [((singularSubdivisionMap (TopCat.of X) n).hom ^ k).map_smul]
    simp only [Module.End.pow_apply]
    exact Submodule.smul_mem _ r (hN k hk)

/-- The actual open-cover smallness theorem for every finite singular chain. -/
theorem singularChain_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℕ)
    (a : (integralSingularChains.obj (TopCat.of X)).X n) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
      LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  have h : eventuallySmallChains U V n = ⊤ :=
    singularChain_submodule_eq_top n _ (fun σ => singularGen_eventually_small U V hU hV hUV σ)
  change a ∈ eventuallySmallChains U V n
  rw [h]
  trivial

end

section
open CategoryTheory Limits HomologicalComplex

theorem chainNext_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n <;> simp only [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ, Nat.zero_sub, Nat.add_sub_cancel]

/-- An actual cycle represented by its underlying chain. -/
def chainCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

@[simp]
theorem chainCycle_i (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) :
    K.iCycles n (chainCycle K n a ha) = a := by
  exact (K.sc n).moduleCatCyclesIso_inv_iCycles_apply ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

theorem chain_cycle_boundary_zero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.d n (n-1) (K.iCycles n z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) z

/-- A homology class is zero exactly when its representative cycle is a boundary. -/
theorem chain_homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n+1), K.d (n+1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

@[simp]
theorem chain_cyclesMap_i {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    Q.iCycles n (cyclesMap f n z) = f.f n (P.iCycles n z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) z

@[simp]
theorem chain_homologyMap_π {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    homologyMap f n (P.homologyπ n z) = Q.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z

/-- Iterates of an actual chain endomorphism. -/
def chainIterate {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K) (k : ℕ) : K ⟶ K :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => chainIterate s k ≫ s

@[simp]
theorem chainIterate_f_apply {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (k n : ℕ) (a : K.X n) : (chainIterate s k).f n a = (s.f n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.f n ((chainIterate s k).f n a) = _
    rw [ih, Function.iterate_succ_apply']

theorem chainIterate_homologyMap {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (k n : ℕ) :
    homologyMap (chainIterate s k) n = 𝟙 _ := by
  induction k with
  | zero => exact homologyMap_id K n
  | succ k ih => rw [chainIterate, homologyMap_comp, ih, hs, Category.id_comp]

theorem chainIterate_commute {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : P ⟶ Q) (s : P ⟶ P) (t : Q ⟶ Q) (h : s ≫ f = f ≫ t) (k : ℕ) :
    chainIterate s k ≫ f = f ≫ chainIterate t k := by
  induction k with
  | zero => simp only [chainIterate, Category.id_comp, Category.comp_id]
  | succ k ih => rw [chainIterate, chainIterate, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

end

open CategoryTheory Limits HomologicalComplex
section

/-- A monomorphic chain comparison is a quasi-isomorphism if compatible
endomorphisms induce the identity on homology and eventually carry every
chain into its image. All premises are discharged by subdivision below. -/
theorem quasiIso_of_eventual_image
    {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q) [Mono f]
    (s : P ⟶ P) (t : Q ⟶ Q) (hcomm : s ≫ f = f ≫ t)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (ht : ∀ n, homologyMap t n = 𝟙 _)
    (hevent : ∀ n (a : Q.X n), ∃ k, (chainIterate t k).f n a ∈ LinearMap.range (f.f n).hom) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ n)).mp inferInstance y
    rw [chain_homologyMap_π] at hy
    obtain ⟨b, hb⟩ := (chain_homologyπ_eq_zero_iff Q n (cyclesMap f n z)).mp hy
    rw [chain_cyclesMap_i] at hb
    obtain ⟨k, w, hw⟩ := hevent (n+1) b
    have ha : P.d (n+1) n w = (chainIterate s k).f n (P.iCycles n z) := by
      apply (ModuleCat.mono_iff_injective (f.f n)).mp inferInstance
      have hc := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
        (chainIterate_commute f s t hcomm k)) (P.iCycles n z)
      change f.f n ((chainIterate s k).f n (P.iCycles n z)) =
        (chainIterate t k).f n (f.f n (P.iCycles n z)) at hc
      rw [hc, ← hb]
      rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hw,
        ← ModuleCat.comp_apply, (chainIterate t k).comm, ModuleCat.comp_apply]
    have hz : P.homologyπ n (cyclesMap (chainIterate s k) n z) = 0 :=
      (chain_homologyπ_eq_zero_iff P n _).mpr ⟨w, by simpa using ha⟩
    rw [← chain_homologyMap_π, chainIterate_homologyMap s hs] at hz
    exact hz
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance y
    obtain ⟨k, a, ha⟩ := hevent n (Q.iCycles n z)
    have hda : P.d n (n-1) a = 0 := by
      apply (ModuleCat.mono_iff_injective (f.f (n-1))).mp inferInstance
      rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, ha]
      rw [← chain_cyclesMap_i]
      exact chain_cycle_boundary_zero Q n _
    let w := chainCycle P n a hda
    have hw : cyclesMap f n w = cyclesMap (chainIterate t k) n z := by
      apply (ModuleCat.mono_iff_injective (Q.iCycles n)).mp inferInstance
      rw [chain_cyclesMap_i, chain_cyclesMap_i, chainCycle_i, ha]
    refine ⟨P.homologyπ n w, ?_⟩
    rw [chain_homologyMap_π, hw, ← chain_homologyMap_π, chainIterate_homologyMap t ht]
    rfl

/-- The two-set open-cover theorem for the actual integral singular chain
complex: the inclusion of small chains is a quasi-isomorphism. -/
theorem smallSingularChainInclusion_quasiIso {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (smallSingularChainInclusion U V) := by
  apply quasiIso_of_eventual_image (smallSingularChainInclusion U V)
    (smallSubdivision U V) (singularSubdivision (TopCat.of X))
    (smallSubdivision_inclusion U V) (smallSubdivision_homologyMap U V)
    (singularSubdivision_homologyMap (TopCat.of X))
  intro n a
  obtain ⟨N, hN⟩ := singularChain_eventually_small U V hU hV hUV n a
  refine ⟨N, ?_⟩
  rw [chainIterate_f_apply]
  exact hN N le_rfl

end



open CategoryTheory Set in
private def openCoverSmallHomologyIso {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (smallSingularChains U V).homology n ≅ (integralSingularHomology n).obj (TopCat.of X) := by
  letI : IsIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((smallSingularChainInclusion_quasiIso U V hU hV hUV).quasiIsoAt n)
  let e := asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n)
  exact e


end -- closes noncomputable section (and open Simplicial) from prefix

noncomputable section PinchSumHomology

open CategoryTheory Limits HomologicalComplex AlgebraicTopology ContinuousMap Finset Function
open OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1

open Classical

/-! ### Part A: Joint epicity on H_n(Y) for open cover with contractible intersection -/

private lemma openCover_hom_eq_of_comp_eq {Y : Type} [TopologicalSpace Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V)] {n : ℕ} (hn : 2 ≤ n)
    {M : ModuleCat.{0} ℤ}
    {φ ψ : (integralSingularHomology n).obj (TopCat.of Y) ⟶ M}
    (hφU : (integralSingularHomology n).map (subspaceInclusion U) ≫ φ =
           (integralSingularHomology n).map (subspaceInclusion U) ≫ ψ)
    (hφV : (integralSingularHomology n).map (subspaceInclusion V) ≫ φ =
           (integralSingularHomology n).map (subspaceInclusion V) ≫ ψ) :
    φ = ψ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : k ≠ 0 := by omega
  let e := openCoverSmallHomologyIso U V hU hV hUV (k + 1)
  suffices hsmall : e.hom ≫ φ = e.hom ≫ ψ by
    have := congrArg (e.inv ≫ ·) hsmall
    simpa [e] using this
  have hδ0 : smallMayerVietorisBoundary U V k = 0 :=
    (integralSingularHomology_isZero_contractible ↥(U ∩ V) k hk).eq_of_tgt _ _
  have hex := smallMayerVietoris_exact U V k
  have : Epi (HomologicalComplex.homologyMap (smallMayerVietorisSequence U V).g (k + 1)) :=
    hex.epi_f hδ0
  refine (cancel_epi (HomologicalComplex.homologyMap (smallMayerVietorisSequence U V).g (k + 1))).mp ?_
  let C_U := integralSingularChains.obj (TopCat.of ↥U)
  let C_V := integralSingularChains.obj (TopCat.of ↥V)
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (k + 1)
  let ehom : F.obj (smallSingularChains U V) ⟶ (integralSingularHomology (k + 1)).obj (TopCat.of Y) := e.hom
  have htot : 𝟙 (F.obj (C_U ⊞ C_V)) =
      F.map (biprod.fst : C_U ⊞ C_V ⟶ C_U) ≫ F.map (biprod.inl : C_U ⟶ C_U ⊞ C_V) +
      F.map (biprod.snd : C_U ⊞ C_V ⟶ C_V) ≫ F.map (biprod.inr : C_V ⟶ C_U ⊞ C_V) := by
    rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp]
  let gUV : C_U ⊞ C_V ⟶ smallSingularChains U V := (smallMayerVietorisSequence U V).g
  have hinl : F.map (biprod.inl : C_U ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom =
      (integralSingularHomology (k + 1)).map (subspaceInclusion U) := by
    change F.map biprod.inl ≫ F.map gUV ≫ F.map (smallSingularChainInclusion U V) = _
    rw [← Category.assoc, ← F.map_comp, ← F.map_comp]
    have h1 : (biprod.inl : C_U ⟶ C_U ⊞ C_V) ≫ gUV = singularChainsIntoSmallLeft U V :=
      biprod.inl_desc _ _
    rw [h1, singularChainsIntoSmallLeft_inclusion U V]
    rfl
  have hinr : F.map (biprod.inr : C_V ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom =
      (integralSingularHomology (k + 1)).map (subspaceInclusion V) := by
    change F.map biprod.inr ≫ F.map gUV ≫ F.map (smallSingularChainInclusion U V) = _
    rw [← Category.assoc, ← F.map_comp, ← F.map_comp]
    have h1 : (biprod.inr : C_V ⟶ C_U ⊞ C_V) ≫ gUV = singularChainsIntoSmallRight U V :=
      biprod.inr_desc _ _
    rw [h1, singularChainsIntoSmallRight_inclusion U V]
    rfl
  have hside : ∀ m : (integralSingularHomology (k + 1)).obj (TopCat.of Y) ⟶ M,
      F.map gUV ≫ ehom ≫ m =
      F.map (biprod.fst : C_U ⊞ C_V ⟶ C_U) ≫ (F.map (biprod.inl : C_U ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom) ≫ m +
      F.map (biprod.snd : C_U ⊞ C_V ⟶ C_V) ≫ (F.map (biprod.inr : C_V ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom) ≫ m := by
    intro m
    calc F.map gUV ≫ ehom ≫ m
        = 𝟙 (F.obj (C_U ⊞ C_V)) ≫ F.map gUV ≫ ehom ≫ m := by rw [Category.id_comp]
      _ = (F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr) ≫
          F.map gUV ≫ ehom ≫ m := by rw [htot]
      _ = F.map biprod.fst ≫ (F.map biprod.inl ≫ F.map gUV ≫ ehom) ≫ m +
          F.map biprod.snd ≫ (F.map biprod.inr ≫ F.map gUV ≫ ehom) ≫ m := by
          simp only [Preadditive.add_comp, Category.assoc]
  change F.map gUV ≫ ehom ≫ φ = F.map gUV ≫ ehom ≫ ψ
  rw [hside φ, hside ψ]
  have hUeq : (F.map (biprod.inl : C_U ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom) ≫ φ =
      (F.map (biprod.inl : C_U ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom) ≫ ψ := by
    rw [hinl]; exact hφU
  have hVeq : (F.map (biprod.inr : C_V ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom) ≫ φ =
      (F.map (biprod.inr : C_V ⟶ C_U ⊞ C_V) ≫ F.map gUV ≫ ehom) ≫ ψ := by
    rw [hinr]; exact hφV
  rw [hUeq, hVeq]

/-! ### Part B: Helpers on B = simpB n -/

private lemma sum_option_B {n : ℕ} (f : BaseO n → ℝ) :
    ∑ a : BaseO n, f a = f none + ∑ k : Fin (n + 1), f (some k) :=
  Fintype.sum_option f

private lemma bStar_mem_B (n : ℕ) : bStar n ∈ simpB n := by
  refine ⟨⟨fun a => ?_, ?_⟩, none, rfl⟩
  · cases a <;> simp [bStar]; positivity
  · rw [sum_option_B]
    simp only [bStar, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hpos]

private lemma eNone_mem_B (n : ℕ) : eNone n ∈ simpB n := by
  refine ⟨⟨fun a => ?_, ?_⟩, some 0, rfl⟩
  · cases a <;> simp [eNone]
  · rw [sum_option_B]; simp [eNone]

private lemma continuous_radU_B (n : ℕ) : Continuous (radU n) := by
  unfold radU
  refine continuous_const.mul ?_
  have h : ∀ s : Finset (Fin (n + 1)), ∀ hs : s.Nonempty,
      Continuous (fun x : BaseO n → ℝ => s.inf' hs (fun k => x (some k))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a t ha ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun x : BaseO n → ℝ => (insert a t).inf' hs (fun k => x (some k))) =
            fun x => min (x (some a)) (t.inf' ht (fun k => x (some k))) := by
          funext x; exact Finset.inf'_insert ht (f := fun k => x (some k))
        rw [heq]; exact (continuous_apply (some a)).min (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using continuous_apply (some a)
  exact h univ univ_nonempty

private lemma radU_nonneg_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ stdSimplex ℝ (BaseO n)) :
    0 ≤ radU n x :=
  mul_nonneg (by positivity) (Finset.le_inf' _ _ fun k _ => hx.1 (some k))

private lemma radU_le_one_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ stdSimplex ℝ (BaseO n)) :
    radU n x ≤ 1 := by
  unfold radU
  have hsum : ((n : ℝ) + 1) * univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l)) ≤
      ∑ k : Fin (n + 1), x (some k) := by
    calc ((n : ℝ) + 1) * univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l))
        = ∑ _k : Fin (n + 1), univ.inf' univ_nonempty (fun l : Fin (n + 1) => x (some l)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin (n + 1), x (some k) := Finset.sum_le_sum fun k _ => Finset.inf'_le _ (mem_univ k)
  have htot := hx.2; rw [sum_option_B] at htot
  linarith [hx.1 none]

private lemma radU_le_mul_B {n : ℕ} (x : BaseO n → ℝ) (k : Fin (n + 1)) :
    radU n x ≤ ((n : ℝ) + 1) * x (some k) :=
  mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ k)) (by positivity)

private lemma exists_coord_eq_radU_B {n : ℕ} (x : BaseO n → ℝ) :
    ∃ k : Fin (n + 1), ((n : ℝ) + 1) * x (some k) = radU n x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun l : Fin (n + 1) => x (some l))
  exact ⟨k, by unfold radU; rw [hk]⟩

private lemma radU_eq_zero_of_pos_none_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n)
    (hpos : 0 < x none) : radU n x = 0 := by
  obtain ⟨a, ha⟩ := hx.2
  cases a with
  | none => linarith
  | some k =>
    have hle := radU_le_mul_B x k
    rw [ha, mul_zero] at hle
    exact le_antisymm hle (radU_nonneg_B hx.1)

private lemma none_eq_zero_of_radU_pos_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n)
    (hpos : 0 < radU n x) : x none = 0 := by
  by_contra hne
  linarith [radU_eq_zero_of_pos_none_B hx (lt_of_le_of_ne (hx.1.1 none) (Ne.symm hne))]

private lemma radU_bStar_B (n : ℕ) : radU n (bStar n) = 1 := by
  unfold radU bStar
  have hinf : univ.inf' univ_nonempty (fun _k : Fin (n + 1) => (1 : ℝ) / ((n : ℝ) + 1)) =
      1 / ((n : ℝ) + 1) :=
    le_antisymm (Finset.inf'_le _ (mem_univ 0)) (Finset.le_inf' _ _ fun _ _ => le_rfl)
  rw [hinf]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

private lemma cont_if_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} {p q : X → ℝ}
    (hf : ContinuousOn f {x | p x ≤ q x}) (hg : ContinuousOn g {x | q x ≤ p x})
    (hp : Continuous p) (hq : Continuous q)
    (heq : ∀ x, p x = q x → f x = g x) :
    Continuous (fun x => if p x ≤ q x then f x else g x) := by
  rw [← continuousOn_univ]
  have hcov : {x | p x ≤ q x} ∪ {x | q x ≤ p x} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hp hq) (isClosed_le hq hp)
  · exact hf.congr fun x hx => if_pos hx
  · refine hg.congr fun x hx => ?_
    by_cases h : p x ≤ q x
    · rw [if_pos h]; exact heq x (le_antisymm h hx)
    · rw [if_neg h]

private def phi1B (n : ℕ) (s : ℝ) (x : BaseO n → ℝ) (a : BaseO n) : ℝ :=
  let t := x none
  if t ≤ s / 2 then
    (1 - s + 2 * t) * ((x a - t * eNone n a) / (1 - t)) + (s - 2 * t) * bStar n a
  else
    (2 / (2 - s)) * x a - (s / (2 - s)) * eNone n a

private lemma phi1B_mem {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x : BaseO n → ℝ} (hx : x ∈ simpB n) : phi1B n s x ∈ simpB n := by
  have hx0 := hx.1.1; have hxsum := hx.1.2
  have htn0 : 0 ≤ x none := hx0 none
  have h2s : 0 < 2 - s := by linarith
  by_cases hle : x none ≤ s / 2
  · have h1t : 0 < 1 - x none := by linarith
    have hnum_nn : ∀ a, 0 ≤ x a - x none * eNone n a := fun a => by
      cases a <;> simp [eNone]; exact hx0 _
    have hnum_sum : ∑ a : BaseO n, (x a - x none * eNone n a) = 1 - x none := by
      rw [Finset.sum_sub_distrib, hxsum, ← Finset.mul_sum, (eNone_mem_B n).1.2, mul_one]
    refine ⟨⟨fun a => ?_, ?_⟩, none, by unfold phi1B; rw [if_pos hle]; simp [eNone, bStar]⟩
    · unfold phi1B; rw [if_pos hle]
      exact add_nonneg (mul_nonneg (by linarith) (div_nonneg (hnum_nn a) (le_of_lt h1t)))
        (mul_nonneg (by linarith) ((bStar_mem_B n).1.1 a))
    · have hsum_eq : ∑ a : BaseO n, phi1B n s x a =
          (1 - s + 2 * x none) * ((∑ a, (x a - x none * eNone n a)) / (1 - x none)) +
          (s - 2 * x none) * (∑ a, bStar n a) := by
        simp only [phi1B, if_pos hle, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum_eq, hnum_sum, div_self (ne_of_gt h1t), (bStar_mem_B n).1.2]; ring
  · push Not at hle
    have hpos_none : 0 < x none := by linarith
    obtain ⟨k, hk⟩ := exists_coord_eq_radU_B x
    have hk0 : x (some k) = 0 := by
      rw [radU_eq_zero_of_pos_none_B hx hpos_none] at hk
      exact (mul_eq_zero.mp hk).resolve_left (by positivity)
    refine ⟨⟨fun a => ?_, ?_⟩, some k, by unfold phi1B; rw [if_neg (not_le.mpr hle)]; simp [eNone, hk0]⟩
    · unfold phi1B; rw [if_neg (not_le.mpr hle)]
      cases a with
      | none =>
        simp only [eNone, mul_one]
        have : (2 / (2 - s)) * x none - s / (2 - s) = (2 * x none - s) / (2 - s) := by ring
        rw [this]; exact div_nonneg (by linarith) (le_of_lt h2s)
      | some l =>
        simp only [eNone, mul_zero, sub_zero]
        exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt h2s)) (hx0 (some l))
    · have hsum_eq : ∑ a : BaseO n, phi1B n s x a =
          (2 / (2 - s)) * (∑ a, x a) - (s / (2 - s)) * (∑ a, eNone n a) := by
        simp only [phi1B, if_neg (not_le.mpr hle), Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_eq, hxsum, (eNone_mem_B n).1.2]
      have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s
      field_simp [h2s_ne]

private lemma continuous_phi1B (n : ℕ) :
    Continuous (fun p : unitInterval × ↥(simpB n) =>
      (⟨phi1B n p.1.1 p.2.1, phi1B_mem p.1.2.1 p.1.2.2 p.2.2⟩ : ↥(simpB n))) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  have h1 : Continuous (fun p : unitInterval × ↥(simpB n) => p.2.1 none) :=
    (continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun p : unitInterval × ↥(simpB n) => (p.1 : ℝ) / 2) :=
    (continuous_subtype_val.comp continuous_fst).div_const 2
  have hA : ContinuousOn (fun p : unitInterval × ↥(simpB n) =>
      (1 - (p.1 : ℝ) + 2 * p.2.1 none) * ((p.2.1 a - p.2.1 none * eNone n a) / (1 - p.2.1 none)) +
      ((p.1 : ℝ) - 2 * p.2.1 none) * bStar n a) {p | p.2.1 none ≤ (p.1 : ℝ) / 2} := by
    intro p hp
    have h1t : 1 - p.2.1 none ≠ 0 := by linarith [p.1.2.2, show p.2.1 none ≤ (p.1 : ℝ) / 2 from hp]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
    · refine ContinuousAt.mul ?_ (ContinuousAt.div ?_ (continuousAt_const.sub h1.continuousAt) h1t)
      · exact (continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt).add
          (continuousAt_const.mul h1.continuousAt)
      · exact ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.sub
          (h1.continuousAt.mul continuousAt_const)
    · exact ((continuous_subtype_val.comp continuous_fst).continuousAt.sub
        (continuousAt_const.mul h1.continuousAt)).mul continuousAt_const
  have hB : ContinuousOn (fun p : unitInterval × ↥(simpB n) =>
      (2 / (2 - (p.1 : ℝ))) * p.2.1 a - ((p.1 : ℝ) / (2 - (p.1 : ℝ))) * eNone n a)
      {p | (p.1 : ℝ) / 2 ≤ p.2.1 none} := by
    intro p _
    have h2s : 2 - (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.2]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.sub ?_ ?_)
    · exact (continuousAt_const.div (continuousAt_const.sub
        (continuous_subtype_val.comp continuous_fst).continuousAt) h2s).mul
        ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
    · exact ((continuous_subtype_val.comp continuous_fst).continuousAt.div
        (continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt) h2s).mul
        continuousAt_const
  simpa only [phi1B] using cont_if_le hA hB h1 h2 fun p hp => by
    have h2s : 2 - (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.2]
    rw [hp]; field_simp [h2s]; ring

private lemma q2Fun_mem_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n) : q2Fun n x ∈ simpB n := by
  have hx0 := hx.1.1; have hxsum := hx.1.2
  have hu0 := radU_nonneg_B hx.1
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum_nn : ∀ a, 0 ≤ x a - radU n x * bStar n a := fun a => by
    cases a with
    | none => simp [bStar]; exact hx0 none
    | some k =>
      simp only [bStar]
      have : radU n x * (1 / ((n : ℝ) + 1)) ≤ x (some k) := by
        rw [mul_one_div, div_le_iff₀ hposn]; linarith [radU_le_mul_B x k]
      linarith
  have hnum_sum : ∑ a : BaseO n, (x a - radU n x * bStar n a) = 1 - radU n x := by
    rw [Finset.sum_sub_distrib, hxsum, ← Finset.mul_sum, (bStar_mem_B n).1.2, mul_one]
  by_cases hle : radU n x ≤ 1 / 2
  · have h1u : 0 < 1 - radU n x := by linarith
    refine ⟨⟨fun a => ?_, ?_⟩, none, ?_⟩
    · unfold q2Fun; rw [if_pos hle]
      exact add_nonneg (mul_nonneg (by linarith) (div_nonneg (hnum_nn a) (le_of_lt h1u)))
        (mul_nonneg (by linarith) ((bStar_mem_B n).1.1 a))
    · have hsum_eq : ∑ a : BaseO n, q2Fun n x a =
          (2 * radU n x) * ((∑ a, (x a - radU n x * bStar n a)) / (1 - radU n x)) +
          (1 - 2 * radU n x) * (∑ a, bStar n a) := by
        simp only [q2Fun, if_pos hle, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum_eq, hnum_sum, div_self (ne_of_gt h1u), (bStar_mem_B n).1.2]; ring
    · unfold q2Fun; rw [if_pos hle]
      by_cases hp : 0 < radU n x
      · simp [bStar, none_eq_zero_of_radU_pos_B hx hp]
      · simp [bStar, le_antisymm (not_lt.mp hp) hu0]
  · push Not at hle
    obtain ⟨k, hk⟩ := exists_coord_eq_radU_B x
    refine ⟨⟨fun a => ?_, ?_⟩, some k, ?_⟩
    · unfold q2Fun; rw [if_neg (not_le.mpr hle)]
      exact add_nonneg (mul_nonneg (by linarith) ((eNone_mem_B n).1.1 a))
        (mul_nonneg (by norm_num) (hnum_nn a))
    · have hsum_eq : ∑ a : BaseO n, q2Fun n x a =
          (2 * radU n x - 1) * (∑ a, eNone n a) + 2 * (∑ a, (x a - radU n x * bStar n a)) := by
        simp only [q2Fun, if_neg (not_le.mpr hle), Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_eq, (eNone_mem_B n).1.2, hnum_sum]; ring
    · unfold q2Fun; rw [if_neg (not_le.mpr hle)]
      simp only [eNone, bStar, mul_zero, zero_add]
      have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
      rw [← hk]; field_simp [hne]; ring

private lemma q1Fun_mem_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n) : q1Fun n x ∈ simpB n := by
  have heq : q1Fun n x = phi1B n 1 x := by
    funext a; unfold q1Fun phi1B; dsimp only; split_ifs <;> ring
  rw [heq]; exact phi1B_mem zero_le_one le_rfl hx

private def q1MapB (n : ℕ) : C(↥(simpB n), ↥(simpB n)) :=
  ⟨fun x => ⟨q1Fun n x.1, q1Fun_mem_B x.2⟩, by
    have h : (fun x : ↥(simpB n) => (⟨q1Fun n x.1, q1Fun_mem_B x.2⟩ : ↥(simpB n))) =
        (fun p : unitInterval × ↥(simpB n) => (⟨phi1B n p.1.1 p.2.1, phi1B_mem p.1.2.1 p.1.2.2 p.2.2⟩ : ↥(simpB n))) ∘
        (fun x => (1, x)) := by
      funext x; apply Subtype.ext; change q1Fun n x.1 = phi1B n (1 : unitInterval).1 x.1
      funext a; unfold q1Fun phi1B; simp only [Set.Icc.coe_one]; split_ifs <;> ring
    rw [h]; exact (continuous_phi1B n).comp (continuous_const.prodMk continuous_id)⟩

private def q2MapB (n : ℕ) : C(↥(simpB n), ↥(simpB n)) :=
  ⟨fun x => ⟨q2Fun n x.1, q2Fun_mem_B x.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have hu : Continuous (fun x : ↥(simpB n) => radU n x.1) :=
      (continuous_radU_B n).comp continuous_subtype_val
    have hA : ContinuousOn (fun x : ↥(simpB n) =>
        (2 * radU n x.1) * ((x.1 a - radU n x.1 * bStar n a) / (1 - radU n x.1)) +
        (1 - 2 * radU n x.1) * bStar n a) {x | radU n x.1 ≤ 1 / 2} := by
      intro x hx
      have h1u : 1 - radU n x.1 ≠ 0 := by linarith [show radU n x.1 ≤ 1 / 2 from hx]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
      · refine ContinuousAt.mul (continuousAt_const.mul hu.continuousAt)
          (ContinuousAt.div (((continuous_apply a).comp continuous_subtype_val).continuousAt.sub
            (hu.continuousAt.mul continuousAt_const)) (continuousAt_const.sub hu.continuousAt) h1u)
      · exact (continuousAt_const.sub (continuousAt_const.mul hu.continuousAt)).mul continuousAt_const
    have hB : ContinuousOn (fun x : ↥(simpB n) =>
        (2 * radU n x.1 - 1) * eNone n a + 2 * (x.1 a - radU n x.1 * bStar n a))
        {x | 1 / 2 ≤ radU n x.1} :=
      ((((continuous_const.mul hu).sub continuous_const).mul continuous_const).add
        (continuous_const.mul (((continuous_apply a).comp continuous_subtype_val).sub
          (hu.mul continuous_const)))).continuousOn
    simpa only [q2Fun] using cont_if_le hA hB hu continuous_const fun x hx => by rw [hx]; ring⟩

private lemma q1Fun_of_none_zero_B {n : ℕ} {x : BaseO n → ℝ} (hxn : x none = 0) :
    q1Fun n x = bStar n := by
  funext a; unfold q1Fun; rw [hxn, if_pos (by norm_num)]; ring

private lemma q2Fun_of_radU_zero_B {n : ℕ} {x : BaseO n → ℝ} (hu : radU n x = 0) :
    q2Fun n x = bStar n := by
  funext a; unfold q2Fun; rw [hu, if_pos (by norm_num)]; ring

private lemma scaleF_mem {n : ℕ} {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x : BaseO n → ℝ} (hx : x ∈ simpB n) (hxn : x none = 0) (hu : s / 2 ≤ radU n x) :
    (fun a => (2 / (2 - s)) * x a - (s / (2 - s)) * bStar n a) ∈ simpB n := by
  have h2s : 0 < 2 - s := by linarith
  have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨⟨fun a => ?_, ?_⟩, none, by simp [bStar, hxn]⟩
  · cases a with
    | none => simp [bStar, hxn]
    | some k =>
      simp only [bStar]
      have hk : s / ((n : ℝ) + 1) ≤ 2 * x (some k) := by
        rw [div_le_iff₀ hposn]; linarith [radU_le_mul_B x k]
      have h1 : (s / (2 - s)) * (1 / ((n : ℝ) + 1)) = (s / ((n : ℝ) + 1)) / (2 - s) := by ring
      have h2 : (2 / (2 - s)) * x (some k) = (2 * x (some k)) / (2 - s) := by ring
      linarith [div_le_div_of_nonneg_right hk (le_of_lt h2s)]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.1.2, (bStar_mem_B n).1.2]
    field_simp [h2s_ne]

private lemma radU_scaleF {n : ℕ} {s : ℝ} (hs1 : s ≤ 1) (x : BaseO n → ℝ) :
    radU n (fun a => (2 / (2 - s)) * x a - (s / (2 - s)) * bStar n a) =
      (2 * radU n x - s) / (2 - s) := by
  unfold radU bStar
  have h2s : 0 < 2 - s := by linarith
  have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
  have hinf : univ.inf' univ_nonempty
      (fun k : Fin (n + 1) => (2 / (2 - s)) * x (some k) - (s / (2 - s)) * (1 / ((n : ℝ) + 1))) =
      (2 / (2 - s)) * univ.inf' univ_nonempty (fun k : Fin (n + 1) => x (some k)) -
      (s / (2 - s)) * (1 / ((n : ℝ) + 1)) := by
    apply le_antisymm
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun l : Fin (n + 1) => x (some l))
      rw [hk]
      exact Finset.inf'_le
        (f := fun l : Fin (n + 1) => (2 / (2 - s)) * x (some l) - (s / (2 - s)) * (1 / ((n : ℝ) + 1)))
        (mem_univ k)
    · refine Finset.le_inf' _ _ fun k _ => ?_
      have hk := Finset.inf'_le (f := fun l : Fin (n + 1) => x (some l)) (mem_univ k)
      have hmul := mul_le_mul_of_nonneg_left hk (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt h2s))
      linarith
  rw [hinf]; field_simp [hne, h2s_ne]

private lemma innerScale_mem_B {n : ℕ} {x : BaseO n → ℝ} (hx : x ∈ simpB n)
    (hxn : x none = 0) (hu : 1 / 2 ≤ radU n x) :
    (fun a => 2 * x a - bStar n a) ∈ simpB n := by
  have h := scaleF_mem zero_le_one le_rfl hx hxn hu
  convert h using 1; funext a; ring

private lemma radU_innerScale_B {n : ℕ} (x : BaseO n → ℝ) :
    radU n (fun a => 2 * x a - bStar n a) = 2 * radU n x - 1 := by
  have h := radU_scaleF (s := 1) le_rfl x
  have heq : (fun a => (2 / (2 - (1 : ℝ))) * x a - (1 / (2 - 1)) * bStar n a) =
      fun a => 2 * x a - bStar n a := by funext a; ring
  rw [heq] at h; linarith

/-! ### Part C: Dumbbell space Y = B₁ ∪ [-1, 1] ∪ B₂ -/

private def Dumbbell (n : ℕ) : Set (ℝ × (BaseO n → ℝ)) :=
  {p | (p.1 = -1 ∧ p.2 ∈ simpB n) ∨ (p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 = bStar n) ∨ (p.1 = 1 ∧ p.2 ∈ simpB n)}

private lemma dumb_snd_mem {n : ℕ} {p : ℝ × (BaseO n → ℝ)} (hp : p ∈ Dumbbell n) :
    p.2 ∈ simpB n := by
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · rw [h]; exact bStar_mem_B n
  · exact h

private lemma dumb_fst_mem {n : ℕ} {p : ℝ × (BaseO n → ℝ)} (hp : p ∈ Dumbbell n) :
    p.1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; constructor <;> norm_num
  · exact h
  · rw [h]; constructor <;> norm_num

private lemma dumb_eq_bStar_of_gt_neg_one_lt_one {n : ℕ} {p : ℝ × (BaseO n → ℝ)}
    (hp : p ∈ Dumbbell n) (h1 : -1 < p.1) (h2 : p.1 < 1) : p.2 = bStar n := by
  rcases hp with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · exact h
  · linarith

private def dumbU (n : ℕ) : Set ↥(Dumbbell n) := {p | p.1.1 < 1 / 2}
private def dumbV (n : ℕ) : Set ↥(Dumbbell n) := {p | -1 / 2 < p.1.1}

private lemma isOpen_dumbU (n : ℕ) : IsOpen (dumbU n) :=
  isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const

private lemma isOpen_dumbV (n : ℕ) : IsOpen (dumbV n) :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

private lemma dumbU_union_V (n : ℕ) : dumbU n ∪ dumbV n = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, dumbU, dumbV]
  by_cases h : p.1.1 < 1 / 2
  · exact Or.inl h
  · exact Or.inr (by linarith)

private lemma contractible_dumbInter (n : ℕ) : ContractibleSpace ↥(dumbU n ∩ dumbV n) := by
  let mid : ↥(dumbU n ∩ dumbV n) :=
    ⟨⟨(0, bStar n), Or.inr (Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩)⟩,
      ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (-1 : ℝ) / 2 < 0; norm_num⟩⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(dumbU n ∩ dumbV n))
      (ContinuousMap.const ↥(dumbU n ∩ dumbV n) mid) := {
    toFun := fun p =>
      ⟨⟨((1 - (p.1 : ℝ)) * p.2.1.1.1, bStar n), Or.inr (Or.inl ⟨⟨by
          have h1 : -1 / 2 < p.2.1.1.1 := p.2.2.2
          have h2 : p.2.1.1.1 < 1 / 2 := p.2.2.1
          nlinarith [p.1.2.1, p.1.2.2], by
          have h1 : -1 / 2 < p.2.1.1.1 := p.2.2.2
          have h2 : p.2.1.1.1 < 1 / 2 := p.2.2.1
          nlinarith [p.1.2.1, p.1.2.2]⟩, rfl⟩)⟩,
        ⟨by
          change (1 - (p.1 : ℝ)) * p.2.1.1.1 < 1 / 2
          have h1 : -1 / 2 < p.2.1.1.1 := p.2.2.2
          have h2 : p.2.1.1.1 < 1 / 2 := p.2.2.1
          nlinarith [p.1.2.1, p.1.2.2], by
          change -1 / 2 < (1 - (p.1 : ℝ)) * p.2.1.1.1
          have h1 : -1 / 2 < p.2.1.1.1 := p.2.2.2
          have h2 : p.2.1.1.1 < 1 / 2 := p.2.2.1
          nlinarith [p.1.2.1, p.1.2.2]⟩⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        continuous_const
    map_zero_left := fun x => by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · dsimp; simp
      · exact (dumb_eq_bStar_of_gt_neg_one_lt_one x.1.2 (by linarith [show -1 / 2 < x.1.1.1 from x.2.2])
          (by linarith [show x.1.1.1 < 1 / 2 from x.2.1])).symm
    map_one_left := fun x => by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> simp [mid] }
  exact (contractible_iff_id_nullhomotopic ↥(dumbU n ∩ dumbV n)).mpr ⟨mid, ⟨H⟩⟩

private def dumbInl (n : ℕ) : C(↥(simpB n), ↥(Dumbbell n)) :=
  ⟨fun x => ⟨(-1, x.1), Or.inl ⟨rfl, x.2⟩⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _⟩

private def dumbInr (n : ℕ) : C(↥(simpB n), ↥(Dumbbell n)) :=
  ⟨fun x => ⟨(1, x.1), Or.inr (Or.inr ⟨rfl, x.2⟩)⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _⟩

private def dumbRet1 (n : ℕ) : C(↥(Dumbbell n), ↥(simpB n)) :=
  ⟨fun p => if p.1.1 ≤ 0 then ⟨p.1.2, dumb_snd_mem p.2⟩ else ⟨bStar n, bStar_mem_B n⟩,
    cont_if_le (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _).continuousOn
      continuous_const.continuousOn (continuous_fst.comp continuous_subtype_val) continuous_const
      fun p hp => Subtype.ext (dumb_eq_bStar_of_gt_neg_one_lt_one p.2 (by linarith) (by linarith))⟩

private def dumbRet2 (n : ℕ) : C(↥(Dumbbell n), ↥(simpB n)) :=
  ⟨fun p => if 0 ≤ p.1.1 then ⟨p.1.2, dumb_snd_mem p.2⟩ else ⟨bStar n, bStar_mem_B n⟩,
    cont_if_le (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _).continuousOn
      continuous_const.continuousOn continuous_const (continuous_fst.comp continuous_subtype_val)
      fun p hp => Subtype.ext (dumb_eq_bStar_of_gt_neg_one_lt_one p.2 (by linarith) (by linarith))⟩

private lemma dumb_id_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    𝟙 ((integralSingularHomology n).obj (TopCat.of ↥(Dumbbell n))) =
      (integralSingularHomology n).map (TopCat.ofHom (dumbRet1 n)) ≫
        (integralSingularHomology n).map (TopCat.ofHom (dumbInl n)) +
      (integralSingularHomology n).map (TopCat.ofHom (dumbRet2 n)) ≫
        (integralSingularHomology n).map (TopCat.ofHom (dumbInr n)) := by
  haveI : ContractibleSpace ↥(dumbU n ∩ dumbV n) := contractible_dumbInter n
  let bS : ↥(simpB n) := ⟨bStar n, bStar_mem_B n⟩
  refine openCover_hom_eq_of_comp_eq (dumbU n) (dumbV n) (isOpen_dumbU n) (isOpen_dumbV n)
    (dumbU_union_V n) hn ?_ ?_
  · -- Restriction to dumbU
    rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    have h2const : subspaceInclusion (dumbU n) ≫ TopCat.ofHom (dumbRet2 n) =
        TopCat.ofHom (ContinuousMap.const ↥(dumbU n) bS) := by
      ext p a
      change (dumbRet2 n p.1).1 a = bStar n a
      dsimp only [dumbRet2, ContinuousMap.coe_mk]
      split_ifs with h
      · have hp2 : p.1.1.1 < 1 / 2 := p.2
        exact congrFun (dumb_eq_bStar_of_gt_neg_one_lt_one p.1.2 (by linarith) (by linarith)) a
      · rfl
    have h2zero : (integralSingularHomology n).map (subspaceInclusion (dumbU n)) ≫
        (integralSingularHomology n).map (TopCat.ofHom (dumbRet2 n)) = 0 := by
      rw [← Functor.map_comp, h2const]
      exact integralSingularHomology_const bS (by omega)
    rw [h2zero, Limits.zero_comp, add_zero]
    rw [← Functor.map_comp, ← Functor.map_comp]
    let hrawU : unitInterval × ↥(dumbU n) → ℝ × (BaseO n → ℝ) :=
      fun p => ((1 - (p.1 : ℝ)) * p.2.1.1.1 + (p.1 : ℝ) * (-1), p.2.1.1.2)
    have hmemU : ∀ p : unitInterval × ↥(dumbU n), hrawU p ∈ Dumbbell n := fun p => by
      rcases p.2.1.2 with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, _⟩
      · left; exact ⟨by dsimp [hrawU]; rw [h1]; ring, h2⟩
      · right; left; exact ⟨⟨by dsimp [hrawU]; nlinarith [p.1.2.1, p.1.2.2], by dsimp [hrawU]; nlinarith [p.1.2.1, p.1.2.2]⟩, h3⟩
      · exfalso; have hp2 : p.2.1.1.1 < 1 / 2 := p.2.2; linarith
    have hcontU : Continuous hrawU :=
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    let H : TopCat.Homotopy (subspaceInclusion (dumbU n))
        (subspaceInclusion (dumbU n) ≫ TopCat.ofHom (dumbRet1 n) ≫ TopCat.ofHom (dumbInl n)) := {
      toFun := fun p => ⟨hrawU p, hmemU p⟩
      continuous_toFun := Continuous.subtype_mk hcontU hmemU
      map_zero_left := fun x => by
        apply Subtype.ext; apply Prod.ext
        · change (1 - (0 : unitInterval).1) * x.1.1.1 + (0 : unitInterval).1 * (-1) = x.1.1.1; simp
        · rfl
      map_one_left := fun x => by
        apply Subtype.ext; apply Prod.ext
        · change (1 - (1 : unitInterval).1) * x.1.1.1 + (1 : unitInterval).1 * (-1) = -1; simp
        · change x.1.1.2 = (dumbRet1 n x.1).1
          dsimp only [dumbRet1, ContinuousMap.coe_mk]
          split_ifs with h
          · rfl
          · have hx2 : x.1.1.1 < 1 / 2 := x.2
            exact dumb_eq_bStar_of_gt_neg_one_lt_one x.1.2 (by linarith) (by linarith) }
    exact integralSingularHomology_homotopy H n
  · -- Restriction to dumbV
    rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    have h1const : subspaceInclusion (dumbV n) ≫ TopCat.ofHom (dumbRet1 n) =
        TopCat.ofHom (ContinuousMap.const ↥(dumbV n) bS) := by
      ext p a
      change (dumbRet1 n p.1).1 a = bStar n a
      dsimp only [dumbRet1, ContinuousMap.coe_mk]
      split_ifs with h
      · have hp2 : -1 / 2 < p.1.1.1 := p.2
        exact congrFun (dumb_eq_bStar_of_gt_neg_one_lt_one p.1.2 (by linarith) (by linarith)) a
      · rfl
    have h1zero : (integralSingularHomology n).map (subspaceInclusion (dumbV n)) ≫
        (integralSingularHomology n).map (TopCat.ofHom (dumbRet1 n)) = 0 := by
      rw [← Functor.map_comp, h1const]
      exact integralSingularHomology_const bS (by omega)
    rw [h1zero, Limits.zero_comp, zero_add]
    rw [← Functor.map_comp, ← Functor.map_comp]
    let hrawV : unitInterval × ↥(dumbV n) → ℝ × (BaseO n → ℝ) :=
      fun p => ((1 - (p.1 : ℝ)) * p.2.1.1.1 + (p.1 : ℝ) * 1, p.2.1.1.2)
    have hmemV : ∀ p : unitInterval × ↥(dumbV n), hrawV p ∈ Dumbbell n := fun p => by
      rcases p.2.1.2 with ⟨h1, _⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
      · exfalso; have hp2 : -1 / 2 < p.2.1.1.1 := p.2.2; linarith
      · right; left; exact ⟨⟨by dsimp [hrawV]; nlinarith [p.1.2.1, p.1.2.2], by dsimp [hrawV]; nlinarith [p.1.2.1, p.1.2.2]⟩, h3⟩
      · right; right; exact ⟨by dsimp [hrawV]; rw [h1]; ring, h2⟩
    have hcontV : Continuous hrawV :=
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    let H : TopCat.Homotopy (subspaceInclusion (dumbV n))
        (subspaceInclusion (dumbV n) ≫ TopCat.ofHom (dumbRet2 n) ≫ TopCat.ofHom (dumbInr n)) := {
      toFun := fun p => ⟨hrawV p, hmemV p⟩
      continuous_toFun := Continuous.subtype_mk hcontV hmemV
      map_zero_left := fun x => by
        apply Subtype.ext; apply Prod.ext
        · change (1 - (0 : unitInterval).1) * x.1.1.1 + (0 : unitInterval).1 * 1 = x.1.1.1; simp
        · rfl
      map_one_left := fun x => by
        apply Subtype.ext; apply Prod.ext
        · change (1 - (1 : unitInterval).1) * x.1.1.1 + (1 : unitInterval).1 * 1 = 1; simp
        · change x.1.1.2 = (dumbRet2 n x.1).1
          dsimp only [dumbRet2, ContinuousMap.coe_mk]
          split_ifs with h
          · rfl
          · have hx2 : -1 / 2 < x.1.1.1 := x.2
            exact dumb_eq_bStar_of_gt_neg_one_lt_one x.1.2 (by linarith) (by linarith) }
    exact integralSingularHomology_homotopy H n

/-! ### Part D: Pinch map pinchD : B → Dumbbell and evaluation map evalD : Dumbbell → B -/

private def pinchD (n : ℕ) : C(↥(simpB n), ↥(Dumbbell n)) := by
  let fC : ↥(simpB n) → ↥(Dumbbell n) := fun x => dumbInl n (q1MapB n x)
  let fF : ↥(simpB n) → ↥(Dumbbell n) := fun x =>
    if h : radU n x.1 ≤ 1 / 2 then
      ⟨(4 * radU n x.1 - 1, bStar n), Or.inr (Or.inl ⟨⟨by linarith [radU_nonneg_B x.2.1], by linarith⟩, rfl⟩)⟩
    else
      dumbInr n (q2MapB n ⟨fun a => 2 * x.1 a - bStar n a,
        innerScale_mem_B x.2 (none_eq_zero_of_radU_pos_B x.2 (by linarith)) (le_of_not_ge h)⟩)
  have hfF_cont : ContinuousOn fF {x : ↥(simpB n) | x.1 none = 0} := by
    let g1 : ↥(simpB n) → ↥(Dumbbell n) := fun x =>
      ⟨(min 1 (4 * radU n x.1 - 1), bStar n),
        Or.inr (Or.inl ⟨⟨le_min (by norm_num) (by linarith [radU_nonneg_B x.2.1]), min_le_left _ _⟩, rfl⟩)⟩
    let S2 := {x : ↥(simpB n) | x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1}
    let g2 : ↥(simpB n) → ↥(Dumbbell n) := fun x =>
      if h : x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1 then
        dumbInr n (q2MapB n ⟨fun a => 2 * x.1 a - bStar n a, innerScale_mem_B x.2 h.1 h.2⟩)
      else dumbInr n ⟨bStar n, bStar_mem_B n⟩
    have hg1_cont : Continuous g1 := Continuous.subtype_mk
      ((continuous_const.min ((continuous_const.mul ((continuous_radU_B n).comp continuous_subtype_val)).sub continuous_const)).prodMk
        continuous_const) _
    have hg2_contOn : ContinuousOn g2 S2 := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hinner : Continuous (fun x : ↥S2 =>
          (⟨fun a => 2 * x.1.1 a - bStar n a, innerScale_mem_B x.1.2 x.2.1 x.2.2⟩ : ↥(simpB n))) :=
        Continuous.subtype_mk (continuous_pi fun a =>
          (continuous_const.mul ((continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val))).sub
            continuous_const) _
      have hres : S2.domRestrict g2 = fun x : ↥S2 =>
          dumbInr n (q2MapB n ⟨fun a => 2 * x.1.1 a - bStar n a, innerScale_mem_B x.1.2 x.2.1 x.2.2⟩) := by
        funext x; change g2 x.1 = _; dsimp only [g2]
        have hx2 : x.1.1 none = 0 ∧ 1 / 2 ≤ radU n x.1.1 := x.2
        rw [dif_pos hx2]
      exact hres ▸ ((dumbInr n).continuous.comp ((q2MapB n).continuous.comp hinner))
    have hS1 : IsClosed {x : ↥(simpB n) | x.1 none = 0 ∧ radU n x.1 ≤ 1 / 2} :=
      (isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const).inter
        (isClosed_le ((continuous_radU_B n).comp continuous_subtype_val) continuous_const)
    have hS2 : IsClosed S2 :=
      (isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const).inter
        (isClosed_le continuous_const ((continuous_radU_B n).comp continuous_subtype_val))
    have hunion : {x : ↥(simpB n) | x.1 none = 0} =
        {x : ↥(simpB n) | x.1 none = 0 ∧ radU n x.1 ≤ 1 / 2} ∪ S2 := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_union, S2]
      constructor
      · intro hx; rcases le_total (radU n x.1) (1 / 2) with h | h <;> tauto
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2
    · refine hg1_cont.continuousOn.congr fun x hx => ?_
      dsimp only [fF, g1]; rw [dif_pos hx.2]
      apply Subtype.ext; exact Prod.ext (min_eq_right (by linarith [hx.2])).symm rfl
    · refine hg2_contOn.congr fun x hx => ?_
      have hx' : x.1 none = 0 ∧ 1 / 2 ≤ radU n x.1 := hx
      dsimp only [fF, g2]; rw [dif_pos hx']
      by_cases hle : radU n x.1 ≤ 1 / 2
      · rw [dif_pos hle]
        have hu : radU n x.1 = 1 / 2 := le_antisymm hle hx'.2
        apply Subtype.ext; apply Prod.ext
        · dsimp [dumbInr]; linarith
        · dsimp only [dumbInr, q2MapB, ContinuousMap.coe_mk]
          exact (q2Fun_of_radU_zero_B (by rw [radU_innerScale_B, hu]; norm_num)).symm
      · rw [dif_neg hle]
  let C1 := {x : ↥(simpB n) | radU n x.1 = 0}
  let C2 := {x : ↥(simpB n) | x.1 none = 0}
  have hC1 : IsClosed C1 := isClosed_eq ((continuous_radU_B n).comp continuous_subtype_val) continuous_const
  have hC2 : IsClosed C2 := isClosed_eq ((continuous_apply none).comp continuous_subtype_val) continuous_const
  have hcov : C1 ∪ C2 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, C1, C2]
    by_cases hp : 0 < x.1 none
    · exact Or.inl (radU_eq_zero_of_pos_none_B x.2 hp)
    · exact Or.inr (le_antisymm (not_lt.mp hp) (x.2.1.1 none))
  let fn : ↥(simpB n) → ↥(Dumbbell n) := fun x => if radU n x.1 = 0 then fC x else fF x
  have hcont : Continuous fn := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
    · refine ((dumbInl n).continuous.comp (q1MapB n).continuous).continuousOn.congr fun x hx => ?_
      have hx' : radU n x.1 = 0 := hx
      dsimp only [fn, fC]; rw [if_pos hx']; rfl
    · refine hfF_cont.congr fun x hx => ?_
      dsimp only [fn]
      by_cases hu : radU n x.1 = 0
      · rw [if_pos hu]; dsimp only [fC, fF]; rw [dif_pos (by linarith)]
        apply Subtype.ext; apply Prod.ext
        · dsimp [dumbInl]; linarith
        · dsimp [dumbInl, q1MapB]; exact q1Fun_of_none_zero_B hx
      · rw [if_neg hu]
  exact ⟨fn, hcont⟩

private def evalD {n : ℕ} (α δ : C(↥(simpB n), ↥(simpB n))) (ρ : C(unitInterval, ↥(simpB n)))
    (hρ0 : ρ 0 = α ⟨bStar n, bStar_mem_B n⟩) (hρ1 : ρ 1 = δ ⟨bStar n, bStar_mem_B n⟩) :
    C(↥(Dumbbell n), ↥(simpB n)) := by
  let fn : ↥(Dumbbell n) → ↥(simpB n) := fun p =>
    if p.1.1 = -1 then α ⟨p.1.2, dumb_snd_mem p.2⟩
    else if p.1.1 = 1 then δ ⟨p.1.2, dumb_snd_mem p.2⟩
    else ρ ⟨(p.1.1 + 1) / 2, by linarith [(dumb_fst_mem p.2).1], by linarith [(dumb_fst_mem p.2).2]⟩
  have hcont : Continuous fn := by
    let D1 := {p : ↥(Dumbbell n) | p.1.1 = -1}
    let D2 := {p : ↥(Dumbbell n) | p.1.1 = 1}
    let D3 := {p : ↥(Dumbbell n) | p.1.2 = bStar n}
    have hD1 : IsClosed D1 := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have hD2 : IsClosed D2 := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have hD3 : IsClosed D3 := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hcov : D1 ∪ (D2 ∪ D3) = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, D1, D2, D3]
      rcases p.2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> tauto
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hD1 (hD2.union hD3)
    · refine (α.continuous.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)).continuousOn.congr
        fun p hp => by have hp' : p.1.1 = -1 := hp; dsimp only [fn]; rw [if_pos hp']; rfl
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hD2 hD3
      · refine (δ.continuous.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)).continuousOn.congr
          fun p hp => by
            have hp' : p.1.1 = 1 := hp
            dsimp only [fn]; rw [if_neg (by linarith), if_pos hp']; rfl
      · have h3 : Continuous (fun p : ↥(Dumbbell n) =>
            ρ ⟨(p.1.1 + 1) / 2, by linarith [(dumb_fst_mem p.2).1], by linarith [(dumb_fst_mem p.2).2]⟩) :=
          ρ.continuous.comp (Continuous.subtype_mk
            (((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 2) _)
        refine h3.continuousOn.congr fun p hp => ?_
        have hp' : p.1.2 = bStar n := hp
        dsimp only [fn]
        by_cases h1 : p.1.1 = -1
        · rw [if_pos h1]
          have h0 : (⟨(p.1.1 + 1) / 2, by linarith [(dumb_fst_mem p.2).1], by linarith [(dumb_fst_mem p.2).2]⟩ : unitInterval) = 0 :=
            Subtype.ext (by dsimp; rw [h1]; norm_num)
          rw [h0, hρ0]; congr 1; exact Subtype.ext hp'
        · rw [if_neg h1]
          by_cases h2 : p.1.1 = 1
          · rw [if_pos h2]
            have h1' : (⟨(p.1.1 + 1) / 2, by linarith [(dumb_fst_mem p.2).1], by linarith [(dumb_fst_mem p.2).2]⟩ : unitInterval) = 1 :=
              Subtype.ext (by dsimp; rw [h2]; norm_num)
            rw [h1', hρ1]; congr 1; exact Subtype.ext hp'
          · rw [if_neg h2]
  exact ⟨fn, hcont⟩

private lemma evalD_inl {n : ℕ} (α δ : C(↥(simpB n), ↥(simpB n))) (ρ : C(unitInterval, ↥(simpB n)))
    (hρ0 : ρ 0 = α ⟨bStar n, bStar_mem_B n⟩) (hρ1 : ρ 1 = δ ⟨bStar n, bStar_mem_B n⟩) (x : ↥(simpB n)) :
    evalD α δ ρ hρ0 hρ1 (dumbInl n x) = α x := by
  dsimp only [evalD, dumbInl, ContinuousMap.coe_mk]
  rw [if_pos rfl]

private lemma evalD_inr {n : ℕ} (α δ : C(↥(simpB n), ↥(simpB n))) (ρ : C(unitInterval, ↥(simpB n)))
    (hρ0 : ρ 0 = α ⟨bStar n, bStar_mem_B n⟩) (hρ1 : ρ 1 = δ ⟨bStar n, bStar_mem_B n⟩) (x : ↥(simpB n)) :
    evalD α δ ρ hρ0 hρ1 (dumbInr n x) = δ x := by
  dsimp only [evalD, dumbInr, ContinuousMap.coe_mk]
  rw [if_neg (by norm_num : (1 : ℝ) ≠ -1), if_pos rfl]

private lemma evalD_mid {n : ℕ} (α δ : C(↥(simpB n), ↥(simpB n))) (ρ : C(unitInterval, ↥(simpB n)))
    (hρ0 : ρ 0 = α ⟨bStar n, bStar_mem_B n⟩) (hρ1 : ρ 1 = δ ⟨bStar n, bStar_mem_B n⟩)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (s : unitInterval) (hs : (s : ℝ) = (t + 1) / 2) :
    evalD α δ ρ hρ0 hρ1 ⟨(t, bStar n), Or.inr (Or.inl ⟨ht, rfl⟩)⟩ = ρ s := by
  dsimp only [evalD, ContinuousMap.coe_mk]
  by_cases h1 : t = -1
  · rw [if_pos h1]
    have hs0 : s = 0 := Subtype.ext (by rw [hs, h1]; norm_num)
    rw [hs0, hρ0]
  · rw [if_neg h1]
    by_cases h2 : t = 1
    · rw [if_pos h2]
      have hs1 : s = 1 := Subtype.ext (by rw [hs, h2]; norm_num)
      rw [hs1, hρ1]
    · rw [if_neg h2]; congr 1; exact Subtype.ext hs.symm

private lemma pinch_factor_eq {n : ℕ} (hn : 2 ≤ n)
    (α δ : C(↥(simpB n), ↥(simpB n))) (ρ : C(unitInterval, ↥(simpB n))) (hsum : C(↥(simpB n), ↥(simpB n)))
    (hC : ∀ x : ↥(simpB n), radU n x.1 = 0 → ∀ y : ↥(simpB n), y.1 = q1Fun n x.1 → hsum x = α y)
    (hM : ∀ x : ↥(simpB n), ∀ t : unitInterval, x.1 none = 0 → radU n x.1 ≤ 1 / 2 → (t : ℝ) = 2 * radU n x.1 → hsum x = ρ t)
    (hI : ∀ x : ↥(simpB n), x.1 none = 0 → 1 / 2 ≤ radU n x.1 → ∀ y : ↥(simpB n), y.1 = q2Fun n (fun a => 2 * x.1 a - bStar n a) → hsum x = δ y) :
    (integralSingularHomology n).map (TopCat.ofHom hsum) =
      (integralSingularHomology n).map (TopCat.ofHom α) +
      (integralSingularHomology n).map (TopCat.ofHom ((dumbRet2 n).comp (pinchD n))) ≫
        (integralSingularHomology n).map (TopCat.ofHom δ) := by
  let bS : ↥(simpB n) := ⟨bStar n, bStar_mem_B n⟩
  -- Deduce ρ 0 = α bS and ρ 1 = δ bS from boundary points of F_none
  have hρ0 : ρ 0 = α bS := by
    let p0 : ↥(simpB n) := ⟨fun a => if a = some 0 then 1 else 0, ⟨⟨fun a => by
      dsimp only; split_ifs <;> norm_num, by
      simp⟩, none, by simp⟩⟩
    have hp0u : radU n p0.1 = 0 := by
      have hle := radU_le_mul_B p0.1 ⟨1, by omega⟩
      have h0 : p0.1 (some ⟨1, by omega⟩) = 0 := by
        dsimp only [p0]
        rw [if_neg]; intro h
        have hv := congrArg Fin.val (Option.some.inj h)
        simp at hv
      rw [h0, mul_zero] at hle
      exact le_antisymm hle (radU_nonneg_B p0.2.1)
    have h1 := hC p0 hp0u bS (q1Fun_of_none_zero_B (by simp [p0])).symm
    have h2 := hM p0 0 (by simp [p0]) (by linarith) (by simp [hp0u])
    exact h2.symm.trans h1
  have hρ1 : ρ 1 = δ bS := by
    let p1 : ↥(simpB n) := ⟨fun | none => 0 | some k => if k = 0 then 1 / (2 * ((n : ℝ) + 1))
        else (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 1)), by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine ⟨⟨fun a => ?_, ?_⟩, none, rfl⟩
      · cases a with
        | none => exact le_rfl
        | some k => by_cases h : k = 0 <;> simp [h] <;> positivity
      · rw [sum_option_B]; simp only [zero_add]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc1 : #(univ.filter fun k : Fin (n + 1) => k = 0) = 1 := by
          rw [Finset.filter_eq' univ (0 : Fin (n + 1)), if_pos (mem_univ _), Finset.card_singleton]
        have hc2 : #(univ.filter fun k : Fin (n + 1) => ¬ k = 0) = n := by
          have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1)))) (p := fun k => k = 0)
          rw [Finset.card_univ, Fintype.card_fin, hc1] at this; omega
        rw [hc1, hc2]; push_cast
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn0
        have hn1_ne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
        field_simp [hn_ne, hn1_ne]; ring⟩
    have hp1u : radU n p1.1 = 1 / 2 := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle_other : ∀ k : Fin (n + 1), 1 / (2 * ((n : ℝ) + 1)) ≤ p1.1 (some k) := by
        intro k
        by_cases h : k = 0
        · simp [p1, h]
        · dsimp only [p1]; rw [if_neg h]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      have hinf : univ.inf' univ_nonempty (fun k : Fin (n + 1) => p1.1 (some k)) =
          1 / (2 * ((n : ℝ) + 1)) := by
        apply le_antisymm
        · exact (Finset.inf'_le (f := fun k : Fin (n + 1) => p1.1 (some k)) (mem_univ 0)).trans_eq (by simp [p1])
        · exact Finset.le_inf' _ _ fun k _ => hle_other k
      unfold radU; rw [hinf]
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
      field_simp [hn1_ne]
    have h1 := hM p1 1 rfl (by linarith) (by simp [hp1u])
    have h2 := hI p1 rfl (by linarith) bS (q2Fun_of_radU_zero_B (by rw [radU_innerScale_B, hp1u]; norm_num)).symm
    exact h1.symm.trans h2
  let ev := evalD α δ ρ hρ0 hρ1
  have hcomp_eq : ev.comp (pinchD n) = hsum := by
    ext x a
    refine congrFun (congrArg Subtype.val ?_) a
    change ev (pinchD n x) = hsum x
    dsimp only [pinchD, ContinuousMap.coe_mk]
    by_cases hu : radU n x.1 = 0
    · rw [if_pos hu, evalD_inl]; exact (hC x hu (q1MapB n x) rfl).symm
    · rw [if_neg hu]
      have hxn : x.1 none = 0 := none_eq_zero_of_radU_pos_B x.2 (lt_of_le_of_ne (radU_nonneg_B x.2.1) (Ne.symm hu))
      by_cases hle : radU n x.1 ≤ 1 / 2
      · rw [dif_pos hle]
        let t0 : unitInterval := ⟨2 * radU n x.1, by linarith [radU_nonneg_B x.2.1], by linarith⟩
        rw [evalD_mid α δ ρ hρ0 hρ1 ⟨by linarith [radU_nonneg_B x.2.1], by linarith⟩ t0 (by dsimp [t0]; ring)]
        exact (hM x t0 hxn hle rfl).symm
      · rw [dif_neg hle, evalD_inr]
        exact (hI x hxn (le_of_not_ge hle) _ rfl).symm
  have hret1_pinch : (dumbRet1 n).comp (pinchD n) = q1MapB n := by
    ext x a
    refine congrFun (congrArg Subtype.val ?_) a
    change dumbRet1 n (pinchD n x) = q1MapB n x
    dsimp only [pinchD, ContinuousMap.coe_mk]
    by_cases hu : radU n x.1 = 0
    · rw [if_pos hu]; dsimp only [dumbRet1, dumbInl, ContinuousMap.coe_mk]; rw [if_pos (by norm_num : (-1 : ℝ) ≤ 0)]
    · rw [if_neg hu]
      have hxn : x.1 none = 0 := none_eq_zero_of_radU_pos_B x.2 (lt_of_le_of_ne (radU_nonneg_B x.2.1) (Ne.symm hu))
      by_cases hle : radU n x.1 ≤ 1 / 2
      · rw [dif_pos hle]; dsimp only [dumbRet1, ContinuousMap.coe_mk]
        split_ifs <;> exact Subtype.ext (q1Fun_of_none_zero_B hxn).symm
      · rw [dif_neg hle]; dsimp only [dumbRet1, dumbInr, ContinuousMap.coe_mk]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
        exact Subtype.ext (q1Fun_of_none_zero_B hxn).symm
  have hq1_hom : (integralSingularHomology n).map (TopCat.ofHom (q1MapB n)) =
      𝟙 ((integralSingularHomology n).obj (TopCat.of ↥(simpB n))) := by
    let Hq : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.id ↥(simpB n))) (TopCat.ofHom (q1MapB n)) := {
      toFun := fun p => ⟨phi1B n p.1.1 p.2.1, phi1B_mem p.1.2.1 p.1.2.2 p.2.2⟩
      continuous_toFun := continuous_phi1B n
      map_zero_left := fun x => by
        apply Subtype.ext; funext a; change phi1B n (0 : unitInterval).1 x.1 a = x.1 a
        unfold phi1B; simp only [Set.Icc.coe_zero]
        by_cases h0 : x.1 none ≤ 0 / 2
        · rw [if_pos h0]
          have hx0 : x.1 none = 0 := le_antisymm (by linarith) (x.2.1.1 none)
          rw [hx0]; ring
        · rw [if_neg h0]; ring
      map_one_left := fun x => by
        apply Subtype.ext; funext a; change phi1B n (1 : unitInterval).1 x.1 a = q1Fun n x.1 a
        unfold phi1B q1Fun; simp only [Set.Icc.coe_one]; split_ifs <;> ring }
    have := integralSingularHomology_homotopy Hq n
    rw [← this]; exact CategoryTheory.Functor.map_id _ _
  have hev_inl : ev.comp (dumbInl n) = α := by
    ext x a; exact congrFun (congrArg Subtype.val (evalD_inl α δ ρ hρ0 hρ1 x)) a
  have hev_inr : ev.comp (dumbInr n) = δ := by
    ext x a; exact congrFun (congrArg Subtype.val (evalD_inr α δ ρ hρ0 hρ1 x)) a
  have htop_comp : TopCat.ofHom hsum = TopCat.ofHom (pinchD n) ≫ TopCat.ofHom ev := by
    rw [← hcomp_eq]; rfl
  rw [htop_comp, CategoryTheory.Functor.map_comp]
  calc (integralSingularHomology n).map (TopCat.ofHom (pinchD n)) ≫
        (integralSingularHomology n).map (TopCat.ofHom ev)
      = (integralSingularHomology n).map (TopCat.ofHom (pinchD n)) ≫ 𝟙 _ ≫
        (integralSingularHomology n).map (TopCat.ofHom ev) := by rw [Category.id_comp]
    _ = (integralSingularHomology n).map (TopCat.ofHom (pinchD n)) ≫
        ((integralSingularHomology n).map (TopCat.ofHom (dumbRet1 n)) ≫
          (integralSingularHomology n).map (TopCat.ofHom (dumbInl n)) +
        (integralSingularHomology n).map (TopCat.ofHom (dumbRet2 n)) ≫
          (integralSingularHomology n).map (TopCat.ofHom (dumbInr n))) ≫
        (integralSingularHomology n).map (TopCat.ofHom ev) := by rw [← dumb_id_eq_sum hn]
    _ = ((integralSingularHomology n).map (TopCat.ofHom ((dumbRet1 n).comp (pinchD n))) ≫
          (integralSingularHomology n).map (TopCat.ofHom (ev.comp (dumbInl n)))) +
        ((integralSingularHomology n).map (TopCat.ofHom ((dumbRet2 n).comp (pinchD n))) ≫
          (integralSingularHomology n).map (TopCat.ofHom (ev.comp (dumbInr n)))) := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        congr 1
        · rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; rfl
        · rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; rfl
    _ = (integralSingularHomology n).map (TopCat.ofHom α) +
        (integralSingularHomology n).map (TopCat.ofHom ((dumbRet2 n).comp (pinchD n))) ≫
          (integralSingularHomology n).map (TopCat.ofHom δ) := by
        rw [hret1_pinch, hq1_hom, hev_inl, hev_inr, Category.id_comp]

/-! ### Part E: Proving (dumbRet2 ∘ pinchD)_* = -𝟙 via the fold map -/

private def foldMap (n : ℕ) : C(↥(simpB n), ↥(simpB n)) :=
  ⟨fun x => ⟨fun | none => 0 | some k => x.1 (some k) + x.1 none / ((n : ℝ) + 1), by
    have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨⟨fun a => ?_, ?_⟩, none, rfl⟩
    · cases a with
      | none => exact le_rfl
      | some k => exact add_nonneg (x.2.1.1 (some k)) (div_nonneg (x.2.1.1 none) (le_of_lt hposn))
    · rw [sum_option_B, zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have htot := x.2.1.2; rw [sum_option_B] at htot
      have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
      push_cast; field_simp [hne]; linarith⟩,
    Continuous.subtype_mk (continuous_pi fun a => by
      cases a with
      | none => exact continuous_const
      | some k =>
        exact ((continuous_apply (some k)).comp continuous_subtype_val).add
          (((continuous_apply none).comp continuous_subtype_val).div_const _)) _⟩

private lemma q2_comp_fold_eq {n : ℕ} (x : ↥(simpB n)) :
    q2MapB n (foldMap n x) = if radU n x.1 = 0 then q1MapB n x else q2MapB n x := by
  by_cases hxn : x.1 none = 0
  · have hfx : foldMap n x = x := by
      apply Subtype.ext; funext a; cases a with
      | none => exact hxn.symm
      | some k => simp [foldMap, hxn]
    rw [hfx]
    by_cases hu : radU n x.1 = 0
    · rw [if_pos hu]; apply Subtype.ext
      dsimp only [q1MapB, q2MapB, ContinuousMap.coe_mk]
      rw [q2Fun_of_radU_zero_B hu, q1Fun_of_none_zero_B hxn]
    · rw [if_neg hu]
  · have hpos : 0 < x.1 none := lt_of_le_of_ne (x.2.1.1 none) (Ne.symm hxn)
    have hu0 : radU n x.1 = 0 := radU_eq_zero_of_pos_none_B x.2 hpos
    rw [if_pos hu0]
    have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hposn
    obtain ⟨k0, hk0⟩ := exists_coord_eq_radU_B x.1
    have hk0z : x.1 (some k0) = 0 := by
      rw [hu0] at hk0; exact (mul_eq_zero.mp hk0).resolve_left hne
    have hinf_f : univ.inf' univ_nonempty (fun k : Fin (n + 1) => (foldMap n x).1 (some k)) =
        x.1 none / ((n : ℝ) + 1) := by
      apply le_antisymm
      · exact (Finset.inf'_le (f := fun k : Fin (n + 1) => (foldMap n x).1 (some k)) (mem_univ k0)).trans_eq
          (by simp [foldMap, hk0z])
      · refine Finset.le_inf' _ _ fun k _ => ?_
        dsimp only [foldMap, ContinuousMap.coe_mk]; linarith [x.2.1.1 (some k)]
    have hrad_f : radU n (foldMap n x).1 = x.1 none := by
      unfold radU; rw [hinf_f]; field_simp [hne]
    apply Subtype.ext; funext a
    dsimp only [q2MapB, q1MapB, q2Fun, q1Fun, ContinuousMap.coe_mk]
    rw [hrad_f]
    split_ifs with hle
    · cases a with
      | none => simp [foldMap, eNone, bStar]
      | some k =>
        dsimp only [foldMap, eNone, bStar, ContinuousMap.coe_mk]
        have h1t : 1 - x.1 none ≠ 0 := by linarith
        field_simp [hne, h1t]; ring
    · cases a with
      | none => dsimp only [foldMap, eNone, bStar, ContinuousMap.coe_mk]; ring
      | some k =>
        dsimp only [foldMap, eNone, bStar, ContinuousMap.coe_mk]
        field_simp [hne]; ring

private lemma ret2_pinch_hom_eq_neg_id {n : ℕ} (hn : 2 ≤ n) :
    (integralSingularHomology n).map (TopCat.ofHom ((dumbRet2 n).comp (pinchD n))) =
      - 𝟙 ((integralSingularHomology n).obj (TopCat.of ↥(simpB n))) := by
  let bS : ↥(simpB n) := ⟨bStar n, bStar_mem_B n⟩
  let evId := evalD (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.const _ bS) rfl rfl
  have hevId_inl : ∀ z, evId (dumbInl n z) = z := fun z =>
    evalD_inl (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.const _ bS) rfl rfl z
  have hevId_inr : ∀ z, evId (dumbInr n z) = z := fun z =>
    evalD_inr (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.const _ bS) rfl rfl z
  have hevId_mid : ∀ {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1),
      evId ⟨(t, bStar n), Or.inr (Or.inl ⟨ht, rfl⟩)⟩ = bS := fun {t} ht =>
    evalD_mid (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.const _ bS) rfl rfl ht
      ⟨(t + 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩ rfl
  let hsumId : C(↥(simpB n), ↥(simpB n)) := evId.comp (pinchD n)
  have hfac := pinch_factor_eq hn (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.const _ bS) hsumId
    (fun x hu y hy => by
      change evId (pinchD n x) = y
      dsimp only [pinchD, ContinuousMap.coe_mk]; rw [if_pos hu, hevId_inl]
      exact Subtype.ext hy.symm)
    (fun x _t hx0 hle _ht => by
      change evId (pinchD n x) = bS
      dsimp only [pinchD, ContinuousMap.coe_mk]
      by_cases hu : radU n x.1 = 0
      · rw [if_pos hu, hevId_inl]; exact Subtype.ext (q1Fun_of_none_zero_B hx0)
      · rw [if_neg hu, dif_pos hle]
        exact hevId_mid ⟨by linarith [radU_nonneg_B x.2.1], by linarith⟩)
    (fun x hx0 hge y hy => by
      change evId (pinchD n x) = y
      dsimp only [pinchD, ContinuousMap.coe_mk]
      have hu : radU n x.1 ≠ 0 := by linarith
      rw [if_neg hu]
      by_cases hle : radU n x.1 ≤ 1 / 2
      · rw [dif_pos hle]
        have hueq : radU n x.1 = 1 / 2 := le_antisymm hle hge
        rw [hevId_mid ⟨by linarith [radU_nonneg_B x.2.1], by linarith⟩]
        exact Subtype.ext (hy.trans (q2Fun_of_radU_zero_B (by rw [radU_innerScale_B, hueq]; norm_num))).symm
      · rw [dif_neg hle, hevId_inr]
        exact Subtype.ext hy.symm)
  -- Homotopy 1: (q2MapB n).comp (foldMap n) ~ hsumId
  let H1 : TopCat.Homotopy (TopCat.ofHom ((q2MapB n).comp (foldMap n))) (TopCat.ofHom hsumId) := by
    let fn : unitInterval × ↥(simpB n) → ↥(simpB n) := fun p =>
      if radU n p.2.1 = 0 then q1MapB n p.2
      else if h : p.2.1 none = 0 ∧ (p.1 : ℝ) / 2 ≤ radU n p.2.1 then
        q2MapB n ⟨fun a => (2 / (2 - (p.1 : ℝ))) * p.2.1 a - ((p.1 : ℝ) / (2 - (p.1 : ℝ))) * bStar n a,
          scaleF_mem p.1.2.1 p.1.2.2 p.2.2 h.1 h.2⟩
      else bS
    have hcont : Continuous fn := by
      let E1 := {p : unitInterval × ↥(simpB n) | radU n p.2.1 = 0}
      let E2 := {p : unitInterval × ↥(simpB n) | p.2.1 none = 0 ∧ radU n p.2.1 ≤ (p.1 : ℝ) / 2}
      let E3 := {p : unitInterval × ↥(simpB n) | p.2.1 none = 0 ∧ (p.1 : ℝ) / 2 ≤ radU n p.2.1}
      have hE1 : IsClosed E1 := isClosed_eq ((continuous_radU_B n).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
      have hE2 : IsClosed E2 :=
        (isClosed_eq ((continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
          (isClosed_le ((continuous_radU_B n).comp (continuous_subtype_val.comp continuous_snd))
            ((continuous_subtype_val.comp continuous_fst).div_const 2))
      have hE3 : IsClosed E3 :=
        (isClosed_eq ((continuous_apply none).comp (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
          (isClosed_le ((continuous_subtype_val.comp continuous_fst).div_const 2)
            ((continuous_radU_B n).comp (continuous_subtype_val.comp continuous_snd)))
      have hcov : E1 ∪ (E2 ∪ E3) = Set.univ := by
        ext p; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, E1, E2, E3]
        by_cases hp : 0 < p.2.1 none
        · exact Or.inl (radU_eq_zero_of_pos_none_B p.2.2 hp)
        · have hx0 : p.2.1 none = 0 := le_antisymm (not_lt.mp hp) (p.2.2.1.1 none)
          rcases le_total (radU n p.2.1) ((p.1 : ℝ) / 2) with h | h
          · exact Or.inr (Or.inl ⟨hx0, h⟩)
          · exact Or.inr (Or.inr ⟨hx0, h⟩)
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hE1 (hE2.union hE3)
      · refine ((q1MapB n).continuous.comp continuous_snd).continuousOn.congr fun p hp => by
          have hp' : radU n p.2.1 = 0 := hp; dsimp only [fn]; rw [if_pos hp']; rfl
      · refine ContinuousOn.union_of_isClosed ?_ ?_ hE2 hE3
        · refine (continuous_const (y := bS)).continuousOn.congr fun p hp => ?_
          dsimp only [fn]
          by_cases hu : radU n p.2.1 = 0
          · rw [if_pos hu]; exact Subtype.ext (q1Fun_of_none_zero_B hp.1)
          · rw [if_neg hu]
            by_cases hd : p.2.1 none = 0 ∧ (p.1 : ℝ) / 2 ≤ radU n p.2.1
            · rw [dif_pos hd]
              have hueq : radU n p.2.1 = (p.1 : ℝ) / 2 := le_antisymm hp.2 hd.2
              apply Subtype.ext; dsimp only [q2MapB, ContinuousMap.coe_mk, bS]
              refine q2Fun_of_radU_zero_B ?_
              rw [radU_scaleF p.1.2.2, hueq]; ring
            · rw [dif_neg hd]
        · rw [continuousOn_iff_continuous_domRestrict]
          have h2s : ∀ q : ↥E3, 2 - (q.1.1 : ℝ) ≠ 0 := fun q => by linarith [q.1.1.2.2]
          have hsc : Continuous (fun q : ↥E3 =>
              (⟨fun a => (2 / (2 - (q.1.1 : ℝ))) * q.1.2.1 a - ((q.1.1 : ℝ) / (2 - (q.1.1 : ℝ))) * bStar n a,
                scaleF_mem q.1.1.2.1 q.1.1.2.2 q.1.2.2 q.2.1 q.2.2⟩ : ↥(simpB n))) := by
            refine Continuous.subtype_mk (continuous_pi fun a => Continuous.sub ?_ ?_) _
            · exact (continuous_const.div (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) h2s).mul
                ((continuous_apply a).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            · exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).div
                (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) h2s).mul
                continuous_const
          have hres : E3.domRestrict fn = fun q : ↥E3 => q2MapB n ⟨fun a =>
              (2 / (2 - (q.1.1 : ℝ))) * q.1.2.1 a - ((q.1.1 : ℝ) / (2 - (q.1.1 : ℝ))) * bStar n a,
              scaleF_mem q.1.1.2.1 q.1.1.2.2 q.1.2.2 q.2.1 q.2.2⟩ := by
            funext q; change fn q.1 = _; dsimp only [fn]
            have hq2 : q.1.2.1 none = 0 ∧ (q.1.1 : ℝ) / 2 ≤ radU n q.1.2.1 := q.2
            by_cases hu : radU n q.1.2.1 = 0
            · rw [if_pos hu]
              have hs0 : (q.1.1 : ℝ) = 0 := by linarith [q.1.1.2.1, hq2.2]
              apply Subtype.ext; dsimp only [q1MapB, q2MapB, ContinuousMap.coe_mk]
              rw [q1Fun_of_none_zero_B hq2.1]
              exact (q2Fun_of_radU_zero_B (by rw [radU_scaleF q.1.1.2.2, hu, hs0]; norm_num)).symm
            · rw [if_neg hu, dif_pos hq2]
          exact hres ▸ ((q2MapB n).continuous.comp hsc)
    exact {
      toFun := fn
      continuous_toFun := hcont
      map_zero_left := fun x => by
        change fn (0, x) = q2MapB n (foldMap n x)
        dsimp only [fn]
        rw [q2_comp_fold_eq x]
        by_cases hu : radU n x.1 = 0
        · rw [if_pos hu, if_pos hu]
        · rw [if_neg hu, if_neg hu]
          have hxn : x.1 none = 0 := none_eq_zero_of_radU_pos_B x.2 (lt_of_le_of_ne (radU_nonneg_B x.2.1) (Ne.symm hu))
          rw [dif_pos ⟨hxn, by simp; exact radU_nonneg_B x.2.1⟩]
          congr 1; apply Subtype.ext; funext a; simp
      map_one_left := fun x => by
        change fn (1, x) = evId (pinchD n x)
        dsimp only [fn, pinchD, ContinuousMap.coe_mk]
        by_cases hu : radU n x.1 = 0
        · rw [if_pos hu, if_pos hu, hevId_inl]
        · rw [if_neg hu, if_neg hu]
          have hxn : x.1 none = 0 := none_eq_zero_of_radU_pos_B x.2 (lt_of_le_of_ne (radU_nonneg_B x.2.1) (Ne.symm hu))
          by_cases hle : radU n x.1 ≤ 1 / 2
          · rw [dif_pos hle, hevId_mid ⟨by linarith [radU_nonneg_B x.2.1], by linarith⟩]
            by_cases hge : 1 / 2 ≤ radU n x.1
            · rw [dif_pos ⟨hxn, by simp only [Set.Icc.coe_one]; exact hge⟩]
              have hueq : radU n x.1 = 1 / 2 := le_antisymm hle hge
              apply Subtype.ext; dsimp only [q2MapB, ContinuousMap.coe_mk]
              refine q2Fun_of_radU_zero_B ?_
              simp only [Set.Icc.coe_one]
              rw [radU_scaleF le_rfl, hueq]; norm_num
            · rw [dif_neg (fun h => hge (by simpa only [Set.Icc.coe_one] using h.2))]
          · rw [dif_neg hle, hevId_inr, dif_pos ⟨hxn, by simp only [Set.Icc.coe_one]; exact le_of_not_ge hle⟩]
            congr 1; apply Subtype.ext; funext a; simp only [Set.Icc.coe_one]; ring }
  -- Homotopy 2: (q2MapB n).comp (foldMap n) ~ const (q2MapB n bS) inside F_none
  let H2 : TopCat.Homotopy (TopCat.ofHom ((q2MapB n).comp (foldMap n)))
      (TopCat.ofHom (ContinuousMap.const ↥(simpB n) (q2MapB n bS))) := {
    toFun := fun p => q2MapB n ⟨fun a => (1 - (p.1 : ℝ)) * (foldMap n p.2).1 a + (p.1 : ℝ) * bStar n a, by
      refine ⟨⟨fun a => add_nonneg (mul_nonneg (by linarith [p.1.2.2]) ((foldMap n p.2).2.1.1 a))
          (mul_nonneg p.1.2.1 ((bStar_mem_B n).1.1 a)), ?_⟩, none, by simp [foldMap, bStar]⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (foldMap n p.2).2.1.2, (bStar_mem_B n).1.2]; ring⟩
    continuous_toFun := by
      refine (q2MapB n).continuous.comp (Continuous.subtype_mk (continuous_pi fun a => ?_) _)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply a).comp (continuous_subtype_val.comp ((foldMap n).continuous.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    map_zero_left := fun x => by
      change q2MapB n _ = q2MapB n (foldMap n x)
      congr 1; apply Subtype.ext; funext a; simp
    map_one_left := fun x => by
      change q2MapB n _ = q2MapB n bS
      congr 1; apply Subtype.ext; funext a; simp [bS] }
  have hhsum0 : (integralSingularHomology n).map (TopCat.ofHom hsumId) = 0 := by
    rw [← integralSingularHomology_homotopy H1 n, integralSingularHomology_homotopy H2 n]
    exact integralSingularHomology_const (q2MapB n bS) (by omega)
  rw [hhsum0, show TopCat.ofHom (ContinuousMap.id ↥(simpB n)) = 𝟙 (TopCat.of ↥(simpB n)) from rfl,
    CategoryTheory.Functor.map_id, Category.comp_id] at hfac
  exact eq_neg_of_add_eq_zero_right hfac.symm

theorem pinchSum_homology : OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1.H2 := by
  intro n hn2
  dsimp only
  intro α δ ρ hsum hC hM hI
  change (integralSingularHomology n).map (TopCat.ofHom hsum) =
    (integralSingularHomology n).map (TopCat.ofHom α) -
    (integralSingularHomology n).map (TopCat.ofHom δ)
  rw [pinch_factor_eq hn2 α δ ρ hsum hC hM hI, ret2_pinch_hom_eq_neg_id hn2,
    Preadditive.neg_comp, Category.id_comp, sub_eq_add_neg]

end PinchSumHomology

end OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepH2

end SectionH2

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H2_R1.H2 :=
  OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepR1.main
    OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepH1.simp_approx_H1
    OMA.P_mo_361723_R1_H4_R1_H2_R1_H2.StepH2.pinchSum_homology
