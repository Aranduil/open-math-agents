import OMAReductions.R_wp_skolem_problem_R2_H1_R1
import Mathlib

/-!
用 Cramer 法则对递推数列的幂和表达式清分母。递推代数部分移植自 Alpöge 等人证明的
Luke Sernau 改写版，适配 Lean 4.33。
https://github.com/lsernau/abc-lean/blob/main/src/Theorems/Skolem.lean
Copyright 2026 Anthropic, PBC. Apache-2.0.
-/

open OMA.S_wp_skolem_problem

noncomputable section
section
namespace Growth
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tower k x
end Growth
end
section
namespace Growth
theorem eq_tower {f : ℕ → ℕ → ℕ} (zero : ∀ x, f 0 x = x)
    (succ : ∀ k x, f (k + 1) x = 2 ^ f k x) : f = tower := by
  ext k x
  induction k with
  | zero => exact zero x
  | succ k ih => rw [succ, ih, tower]
theorem tower_eq_iterate (k x : ℕ) : tower k x = (2 ^ ·)^[k] x := by
  rw [← eq_tower (fun _ => rfl) (Function.iterate_succ_apply' _)]
theorem tower_strictMono (k : ℕ) : StrictMono (tower k) :=
  funext (tower_eq_iterate k) ▸ (pow_right_strictMono₀ one_lt_two).iterate k
theorem tower_mono {k l x y : ℕ} (hkl : k ≤ l) (hxy : x ≤ y) : tower k x ≤ tower l y :=
  calc tower k x ≤ tower k y := (tower_strictMono k).monotone hxy
    _ ≤ tower l y :=
      monotone_nat_of_le_succ (f := (tower · y)) (fun _ => Nat.lt_two_pow_self.le) hkl
end Growth
end
section
open Polynomial
noncomputable section
namespace Recurrence
def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k
def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m
end Recurrence
end
end
section
variable {K V A ι κ : Type*} [Ring K] [AddCommGroup V] [Module K V] [DecidableEq A] [Fintype ι]
  [Fintype κ] {W : A → Submodule K V} {s : ι → A} {t : κ → A} {v : ι → V} {w : κ → V}
theorem iSupIndep.sum_filter_eq (independent : iSupIndep W) (hv : ∀ i, v i ∈ W (s i))
    (hw : ∀ j, w j ∈ W (t j)) (eq : ∑ i, v i = ∑ j, w j) (a : A) :
    ∑ i with s i = a, v i = ∑ j with t j = a, w j := by
  have embeds : Function.Injective (DirectSum.coeLinearMap W) := independent.dfinsupp_lsum_injective
  have direct : ∑ i, DirectSum.of (W ·) (s i) ⟨v i, hv i⟩ =
      ∑ j, DirectSum.of (W ·) (t j) ⟨w j, hw j⟩ := embeds (by simpa using eq)
  simpa [Finset.sum_filter, DirectSum.coe_of_apply, apply_ite Subtype.val] using
    congr(($direct a : V))
end
section
open Polynomial
namespace Recurrence
variable {s d : ℕ} {g : ℂ[X]} {w : ℕ → ℂ}
variable {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {μ : Fin s → ℕ}
theorem _root_.Finset.exists_eq_map_univ {α : Type*} (T : Finset α) :
    ∃ (d : ℕ) (e : Fin d ↪ α), T = .map e .univ :=
  ⟨_, (Function.Embedding.exists_of_card_eq_finset (Fintype.card_fin _)).imp fun _ ↦ .symm⟩
abbrev leftShift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ
theorem leftShift_pow_apply (u : ℕ → ℂ) (k n : ℕ) : (leftShift ^ k) u n = u (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [pow_succ', ih, add_assoc, add_comm 1]
theorem shift_comp (a b : Module.End ℂ (ℕ → ℂ)) (x : ℕ → ℂ) : (a*b) x = a (b x) := rfl
theorem aeval_shift_eval_mul_pow_eq_zero (α : ℂ) {P : ℂ[X]} (degree_lt : P.degree < d) :
    aeval leftShift ((X - C α) ^ d) (fun n : ℕ ↦ P.eval (n : ℂ) * α ^ n) = 0 := by
  have iterate (d : ℕ) (f : ℂ → ℂ) :
      aeval leftShift ((X - C α) ^ d) (fun n : ℕ ↦ f n * α ^ n) =
        fun n : ℕ ↦ (fwdDiff 1)^[d] f n * α ^ (n + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      ext n
      rw [pow_succ', map_mul, shift_comp, ih, Function.iterate_succ_apply']
      simp [fwdDiff]
      ring
  obtain rfl | hP := eq_or_ne P 0
  · simp [← Pi.zero_def]
  have natDegree_lt : P.natDegree < d := (natDegree_lt_iff_degree_lt hP).2 degree_lt
  simp [iterate d P.eval, fwdDiff_iter_eq_zero_of_degree_lt natDegree_lt, ← Pi.zero_def, -map_pow]
theorem aeval_shift_expPolySum_eq_zero (degree_lt : ∀ j, (Q j).degree < μ j) :
    aeval leftShift (∏ j, (X - C (β j)) ^ μ j) (expPolySum β Q) = 0 := by
  unfold expPolySum
  rw [← Finset.sum_fn, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← Finset.prod_erase_mul _ _ hj, map_mul, shift_comp,
    aeval_shift_eval_mul_pow_eq_zero _ (degree_lt j), map_zero]
theorem monic_prod_X_sub_C_pow : (∏ j, (X - C (β j)) ^ μ j).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _
theorem natDegree_prod_X_sub_C_pow : (∏ j, (X - C (β j)) ^ μ j).natDegree = ∑ j, μ j := by
  simp [natDegree_prod, X_sub_C_ne_zero]
theorem apply_add_natDegree (monic : g.Monic) (solves : aeval leftShift g w = 0) (n : ℕ) :
    w (n + g.natDegree) = -∑ i ∈ .range g.natDegree, g.coeff i * w (n + i) := by
  simpa [aeval_eq_sum_range, Finset.sum_range_succ_comm, leftShift_pow_apply, monic.leadingCoeff,
    add_eq_zero_iff_eq_neg] using congrFun solves n
theorem eq_zero_of_consecutive (monic : g.Monic) (solves : aeval leftShift g w = 0) {r n : ℕ}
    (initial : ∀ n, r ≤ n → n < g.natDegree + r → w n = 0) (hn : r ≤ n) : w n = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain early | late := lt_or_ge n (g.natDegree + r)
  · exact initial n hn early
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_left late)
  rw [apply_add_natDegree monic solves, neg_eq_zero]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [ih _ (by simpa using hi) (by omega), mul_zero]
variable (β μ) in
def confluentVandermonde : Matrix (Fin (∑ j, μ j)) (Σ j, Fin (μ j)) ℂ :=
  .of fun n x ↦ n ^ (x.2 : ℕ) * β x.1 ^ (n : ℕ)
theorem confluentVandermonde_mulVec (c : (Σ j, Fin (μ j)) → ℂ) (n) :
    (confluentVandermonde β μ).mulVec c n = expPolySum β (fun j ↦ ofFn _ (c ⟨j, ·⟩)) n := by
  simp [confluentVandermonde, expPolySum, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    ofFn_eq_sum_monomial, eval_finsetSum, Finset.sum_mul, mul_assoc, mul_comm _ (c _)]
theorem eq_expPolySum_of_mulVec_eq {c : (Σ j, Fin (μ j)) → ℂ}
    (solves : aeval leftShift (∏ j, (X - C (β j)) ^ μ j) w = 0)
    (starts : (confluentVandermonde β μ).mulVec c = fun n ↦ w n.1) :
    w = expPolySum β fun j ↦ ofFn _ (c ⟨j, ·⟩) := by
  refine sub_eq_zero.1 <| funext fun n ↦
    eq_zero_of_consecutive (monic_prod_X_sub_C_pow (β := β) (μ := μ)) ?_ (fun n _ hn ↦ ?_) n.zero_le
  · rw [map_sub, solves, aeval_shift_expPolySum_eq_zero fun _ ↦ ofFn_degree_lt _, sub_zero]
  · rw [natDegree_prod_X_sub_C_pow] at hn
    exact sub_eq_zero.2 ((congrFun starts ⟨n, hn⟩).symm.trans (confluentVandermonde_mulVec ..))
theorem eq_sum_filter (injective : Function.Injective β) (hβ : ∀ j, β j ≠ 0) {s' : ℕ}
    {α : Fin s' → ℂ} {P : Fin s' → ℂ[X]} (sum_eq : ∀ n, expPolySum β Q n = expPolySum α P n)
    (j : Fin s) : Q j = ∑ i with α i = β j, P i := by
  let term (b : ℂ) (R : ℂ[X]) (n : ℕ) : ℂ := R.eval (n : ℂ) * b ^ n
  have mem (b R) : term b R ∈ leftShift.maxGenEigenspace b := by
    refine (Module.End.mem_maxGenEigenspace ..).2 ⟨R.natDegree + 1, ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using aeval_shift_eval_mul_pow_eq_zero b
      (degree_le_natDegree.trans_lt (Nat.cast_lt.2 R.natDegree.lt_succ_self))
  have part : ∑ i with β i = β j, term (β i) (Q i) = ∑ i with α i = β j, term (α i) (P i) :=
    leftShift.independent_maxGenEigenspace.sum_filter_eq (fun _ ↦ mem _ _) (fun _ ↦ mem _ _)
      (funext fun n ↦ by simpa using! sum_eq n) _
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem Nat.cast_injective
    fun n ↦ mul_right_cancel₀ (pow_ne_zero n (hβ j)) ?_)
  rw [eval_finsetSum, Finset.sum_mul]
  simpa +contextual [term, injective.eq_iff, Finset.sum_filter] using congrFun part n
theorem confluentVandermonde_injective (injective : Function.Injective β) (hβ : ∀ j, β j ≠ 0) :
    Function.Injective (confluentVandermonde β μ).mulVecLin := by
  refine (injective_iff_map_eq_zero _).2 fun c zero ↦ funext fun ⟨j, l⟩ ↦ ?_
  let Q (j) := ofFn _ (c ⟨j, ·⟩)
  have vanishes : 0 = expPolySum β Q := eq_expPolySum_of_mulVec_eq (map_zero _) zero
  have coeff_eq_zero : Q j = 0 :=
    eq_sum_filter injective hβ (α := ![]) (P := ![]) (congrFun vanishes.symm) j
  simpa [Q] using congr(($coeff_eq_zero).coeff l)
theorem exists_eq_expPolySum (monic : g.Monic) (zero_notMem : 0 ∉ g.roots)
    (solves : aeval leftShift g w = 0) : ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      (∀ j, (Q j).natDegree < g.roots.count (β j)) ∧ w = expPolySum β Q := by
  obtain ⟨s, β, roots_eq⟩ := g.roots.toFinset.exists_eq_map_univ
  let μ (j) := g.roots.count (β j)
  have mem (j) : β j ∈ g.roots := Multiset.mem_toFinset.1 (by simp [roots_eq])
  have factors : g = ∏ j, (X - C (β j)) ^ μ j :=
    ((IsAlgClosed.splits g).eq_prod_roots_of_monic monic).trans <| by
      rw [Finset.prod_multiset_map_count, roots_eq, Finset.prod_map]
  have injective : Function.Injective (confluentVandermonde β μ).mulVecLin :=
    confluentVandermonde_injective β.injective fun j ↦ ne_of_mem_of_not_mem (mem j) zero_notMem
  obtain ⟨c, starts⟩ : ∃ c, (confluentVandermonde β μ).mulVec c = fun n ↦ w n.1 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 injective _
  exact ⟨s, β, fun j ↦ ofFn _ (c ⟨j, ·⟩), fun j ↦
    ofFn_natDegree_lt (Multiset.count_pos.2 (mem j)) _,
    eq_expPolySum_of_mulVec_eq (factors ▸ solves) starts⟩
end Recurrence
end
section
open NumberField Module Polynomial
namespace Recurrence
variable {H L r s t : ℕ} {E : LinearRecurrence ℤ} {u : ℕ → ℤ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem charPoly_eq (E : LinearRecurrence ℤ) :
    E.charPoly = X ^ E.order - ∑ i, C (E.coeffs i) * X ^ (i : ℕ) := by
  simp only [LinearRecurrence.charPoly, ← C_mul_X_pow_eq_monomial, map_one, one_mul]
theorem natDegree_charPoly (E : LinearRecurrence ℤ) : E.charPoly.natDegree = E.order :=
  natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
noncomputable abbrev charRoots (E : LinearRecurrence ℤ) : Multiset ℂ := E.charPoly.aroots ℂ
section Root
variable {α α' : ℂ} (hα : α ∈ charRoots E)
include hα
theorem isIntegral_of_mem_charRoots : IsIntegral ℤ α :=
  ⟨E.charPoly, E.charPoly_monic, (mem_aroots.1 hα).2⟩
end Root
theorem zero_notMem_charRoots (coeff_ne : E.charPoly.coeff 0 ≠ 0) : 0 ∉ charRoots E :=
  fun mem => coeff_ne (by simpa [← coeff_zero_eq_aeval_zero'] using (mem_aroots.1 mem).2)
section Class
variable (hu : E.IsSolution u) (coeff_ne : E.charPoly.coeff 0 ≠ 0)
include hu coeff_ne
variable (L r) in
theorem exists_eq_expPolySum_charRoots : ∃ (s : ℕ) (α : Fin s → ℂ) (P : Fin s → ℂ[X]),
    (∀ i, (P i).natDegree < (charRoots E).count (α i)) ∧
      ∀ m, u (L * m + r) = expPolySum (α ^ L) P m := by
  have solves : aeval leftShift (E.charPoly.map (algebraMap ℤ ℂ)) (fun n => u n) = 0 := by
    ext n
    simp [charPoly_eq, Polynomial.map_sum, leftShift_pow_apply, hu n]
  obtain ⟨s, α, P, degree_lt, eq_sum⟩ :=
    exists_eq_expPolySum (E.charPoly_monic.map _) (zero_notMem_charRoots coeff_ne) solves
  let P' (i) := α i ^ r • (P i).comp (C (L : ℂ) * X + C (r : ℂ))
  have degree_le (i) : (P' i).natDegree ≤ (P i).natDegree := by
    grw [natDegree_smul_le, natDegree_comp, natDegree_linear_le, mul_one]
  refine ⟨s, α, P', fun i => (degree_le i).trans_lt (degree_lt i), fun m => ?_⟩
  refine (congrFun eq_sum _).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [P']
  ring
variable (form : IsClassForm u L r β Q)
include form
theorem exists_charRoot_pow_eq_natDegree_lt_count (j : Fin s) : ∃ α ∈ charRoots E,
    α ^ L = β j ∧ (Q j).natDegree < (charRoots E).count α := by
  obtain ⟨injective, hβ, hQ, form_eq⟩ := form
  obtain ⟨_, α, P, degree_lt, eq_sum⟩ := exists_eq_expPolySum_charRoots L r hu coeff_ne
  have collected : Q j = ∑ i with α i ^ L = β j, P i :=
    eq_sum_filter injective hβ (fun m => (form_eq m).symm.trans (eq_sum m)) j
  obtain ⟨i, mem, le : (Q j).degree ≤ (P i).degree⟩ :=
    (Finset.le_sup_iff (degree_ne_bot.2 (hQ j)).bot_lt).1
      ((congrArg degree collected).trans_le (degree_sum_le ..))
  exact ⟨α i, Multiset.count_pos.1 (degree_lt i).pos, (Finset.mem_filter.1 mem).2,
    (natDegree_le_natDegree le).trans_lt (degree_lt i)⟩
theorem sum_natDegree_add_one_le : ∑ i, ((Q i).natDegree + 1) ≤ E.order := by
  choose α mem pow_eq degree_lt using exists_charRoot_pow_eq_natDegree_lt_count hu coeff_ne form
  calc _ ≤ ∑ b ∈ (charRoots E).toFinset, (charRoots E).count b :=
        calc _ ≤ ∑ i, (charRoots E).count (α i) := Finset.sum_le_sum fun i _ => degree_lt i
          _ = ∑ b ∈ Finset.univ.image α, (charRoots E).count b :=
            (Finset.sum_image (f := fun b => (charRoots E).count b) (g := α) (s := Finset.univ) (fun i _ j _ eq => form.1 (by rw [← pow_eq, eq, pow_eq]))).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset (by simp [Finset.image_subset_iff, mem])
    _ = E.order := by
        rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_aroots_eq_natDegree,
          natDegree_charPoly]
end Class
structure IsBoundedSolution (E : LinearRecurrence ℤ) (H : ℕ) (u : ℕ → ℤ) : Prop where
  isSolution : E.IsSolution u
  coeff_ne_zero : E.charPoly.coeff 0 ≠ 0
  coeffs_le : ∀ i, |E.coeffs i| ≤ H
  initial_le : ∀ i < E.order, |u i| ≤ H
variable (hu : IsBoundedSolution E H u)
include hu
theorem natAbs_apply_le {n N : ℕ} (lt : n < N) : (u n).natAbs ≤ (H + 1) ^ N := by
  obtain ⟨k, a⟩ := E
  obtain ⟨recurrence, -, coeff_le, init_le⟩ := hu
  induction n using Nat.strong_induction_on generalizing N with | _ n ih
  obtain early | late := lt_or_ge n k
  · exact (Nat.le_self_pow lt.ne_bot _).trans' (by grind [init_le n early])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' late
  have le (i : Fin k) : (a i * u (n + i)).natAbs ≤ (H + 1) ^ (n + 1) * ((H + 1) ^ i.1 * H) := by
    grw [Int.natAbs_mul, show (a i).natAbs ≤ H by grind [coeff_le i], ih _ (by simp) (lt_add_one _)]
    exact le_of_eq (by ring)
  calc (u (n + k)).natAbs ≤ (H + 1) ^ (n + 1) * ((∑ i ∈ .range k, (H + 1) ^ i) * H + 1) := by
        grw [recurrence n, Int.natAbs_sum_le, le, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_range, Nat.le_succ (_ * H)]
    _ ≤ (H + 1) ^ N := by
        rw [geom_sum_mul_add, ← pow_add]
        exact Nat.pow_le_pow_right H.succ_pos (by omega)
end Recurrence
end


open Polynomial IntermediateField Module Matrix Recurrence

namespace SkolemIntegral

theorem rootNorm {E : LinearRecurrence ℤ} {H : ℕ} (coeff : ∀ i, |E.coeffs i| ≤ H)
    {z : ℂ} (hz : z ∈ charRoots E) (φ : ℂ →+* ℂ) : ‖φ z‖ ≤ H + 1 := by
  have h : z ^ E.order = ∑ i, (E.coeffs i : ℂ) * z ^ (i : ℕ) := by
    simpa [Recurrence.charPoly_eq, sub_eq_zero] using
      (Polynomial.mem_aroots.1 hz).2
  replace h := congrArg φ h
  simp only [map_pow, map_sum, map_mul, map_intCast] at h
  by_contra! gt
  have bad := calc
    ‖φ z‖ ^ E.order = ‖φ z ^ E.order‖ := (norm_pow ..).symm
    _ ≤ ∑ i : Fin E.order, ‖(E.coeffs i : ℂ) * φ z ^ (i : ℕ)‖ := by
      rw [h]; apply norm_sum_le
    _ ≤ ∑ i : Fin E.order, ‖φ z‖ ^ (i : ℕ) * (‖φ z‖ - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow, mul_comm, Complex.norm_intCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp : |(E.coeffs i : ℝ)| ≤ H := by exact_mod_cast coeff i
      linarith
    _ = ‖φ z‖ ^ E.order - 1 := by
      rw [← Finset.sum_mul, ← Finset.sum_range, geom_sum_mul]
  linarith

theorem rootDegree {E : LinearRecurrence ℤ} {z : ℂ} (hz : z ∈ charRoots E) (L : ℕ) :
    finrank ℚ ℚ⟮z ^ L⟯ ≤ E.order := by
  have integral : IsIntegral ℚ z := (isIntegral_of_mem_charRoots hz).tower_top
  have := adjoin.finiteDimensional integral
  refine (finrank_le_of_le_right (adjoin_simple_le_iff.mpr
    (show z ^ L ∈ ℚ⟮z⟯ from pow_mem (mem_adjoin_simple_self _ _) _))).trans ?_
  rw [adjoin.finrank integral, ← natDegree_charPoly E,
    ← E.charPoly_monic.natDegree_map (algebraMap ℤ ℚ)]
  exact natDegree_le_natDegree (minpoly.min ℚ z (E.charPoly_monic.map _)
    ((aeval_map_algebraMap ..).trans (mem_aroots.1 hz).2))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Subalgebra ℤ ℂ}
theorem detMem (A : Matrix ι ι ℂ) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [det_apply]
  refine S.sum_mem fun σ _ => ?_
  have ok := S.prod_mem (t := Finset.univ) (fun i _ => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with pos | neg
  · simpa [pos] using ok
  · simpa [neg, Units.smul_def] using S.neg_mem ok

theorem detBound (A : Matrix ι ι ℂ) (φ : ℂ →+* ℂ) {B : ℝ}
    (h : ∀ i j, ‖φ (A i j)‖ ≤ B) :
    ‖φ A.det‖ ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  classical
  rw [det_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have le (σ : Equiv.Perm ι) : ‖φ (Equiv.Perm.sign σ • ∏ i, A (σ i) i)‖ ≤ B ^ Fintype.card ι := by
    have hp : (∏ i, ‖φ (A (σ i) i)‖) ≤ B ^ Fintype.card ι := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _)
        (fun i _ => h (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with pos | neg
    · simpa [pos, map_prod, norm_prod] using hp
    · simpa [neg, Units.smul_def, map_prod, norm_prod] using hp
  simpa [Fintype.card_perm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => le σ)

theorem column {v c : ι → ℂ} (A : Matrix ι ι ℂ) (sol : A *ᵥ c = v) (i : ι) :
    A.det * c i = (A.updateCol i v).det := by
  rw [← cramer_apply, ← sol, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
    smul_mulVec, one_mulVec]
  rfl


theorem cramerBounds {N m : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (card : Fintype.card ι ≤ N)
    {A : Matrix ι ι ℂ} {v c : ι → ℂ} (sol : A *ᵥ c = v)
    (ma : ∀ i j, A i j ∈ S) (mv : ∀ i, v i ∈ S)
    (ha : ∀ (φ : ℂ →+* ℂ) i j, ‖φ (A i j)‖ ≤ (m : ℝ) ^ N * m ^ N)
    (hv : ∀ (φ : ℂ →+* ℂ) i, ‖φ (v i)‖ ≤ (m : ℝ)) (j : ι) :
    A.det * c j ∈ S ∧ ∀ φ : ℂ →+* ℂ,
      ‖φ (A.det * c j)‖ ≤ N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N := by
  rw [column A sol j]
  constructor
  · refine detMem _ fun i k => ?_
    by_cases e : k = j
    · simpa [e] using mv i
    · rw [updateCol_ne e]; exact ma i k
  intro φ
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have bound (i k) : ‖φ ((A.updateCol j v) i k)‖ ≤ (m : ℝ) ^ N * m ^ N := by
    by_cases e : k = j
    · rw [e, updateCol_self]
      exact (hv φ i).trans ((le_self_pow₀ one (Nat.ne_of_gt hN)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)))
    · rw [updateCol_ne e]; exact ha φ i k
  exact (detBound _ φ bound).trans (mul_le_mul
    (Nat.cast_le.mpr (Nat.factorial_le card))
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_pow₀ one)) card)
    (by positivity) (by positivity))

theorem ofFnBounds {N m l : ℕ} {c : Fin l → ℂ} {D : ℂ} {B : ℝ}
    (hm : 1 ≤ m) (hl : l ≤ N) (pos : 0 ≤ B)
    (h : ∀ j, D * c j ∈ S ∧ ∀ φ : ℂ →+* ℂ, ‖φ (D * c j)‖ ≤ B) :
    D * (ofFn l c).eval (m : ℂ) ∈ S ∧
      ∀ φ : ℂ →+* ℂ, ‖φ (D * (ofFn l c).eval (m : ℂ))‖ ≤ N * (B * (m : ℝ) ^ N) := by
  simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial, Finset.mul_sum, ← mul_assoc]
  constructor
  · exact S.sum_mem fun j _ => mul_mem (h j).1 (pow_mem (S.natCast_mem _) _)
  intro φ
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  have bound (j : Fin l) : ‖φ (D * c j * (m : ℂ) ^ (j : ℕ))‖ ≤ B * (m : ℝ) ^ N := by
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul ((h j).2 φ)
      (pow_le_pow_right₀ (by exact_mod_cast hm) (j.isLt.le.trans hl)) (by positivity) pos
  have le := Finset.sum_le_sum (s := Finset.univ) fun j _ => bound j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at le
  rw [mul_assoc (N : ℝ) B]; apply le.trans; gcongr
end SkolemIntegral

open Polynomial IntermediateField Module Matrix Recurrence SkolemIntegral

namespace SkolemIntegral

theorem clearDenominators {s N m : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {v : ℕ → ℤ} (pos : 1 ≤ N) (large : N ≤ m)
    (hinj : Function.Injective β) (hne : ∀ j, β j ≠ 0)
    (ord : ∑ i, ((Q i).natDegree + 1) ≤ N)
    (start : ∀ j < N, (v j).natAbs ≤ m)
    (conj : ∀ (φ : ℂ →+* ℂ) j, ‖φ (β j)‖ ≤ m)
    (form : ∀ j, (v j : ℂ) = expPolySum β Q j) :
    ∃ D : ℂ, D ≠ 0 ∧ ∀ i, D * (Q i).eval (m : ℂ) ∈ Algebra.adjoin ℤ (Set.range β) ∧
      ∀ φ : ℂ →+* ℂ, ‖φ (D * (Q i).eval (m : ℂ))‖ ≤
        N * (N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N * m ^ N) := by
  classical
  let S := Algebra.adjoin ℤ (Set.range β)
  let μ (i) := (Q i).natDegree + 1
  let I := Σ i, Fin (μ i)
  let d := ∑ i, μ i
  have card : Fintype.card I = d := by simp [I, d]
  let e : I ≃ Fin d := Fintype.equivFinOfCardEq card
  have le (i) : μ i ≤ N :=
    (Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ord
  let A : Matrix I I ℂ := Matrix.of fun i j => confluentVandermonde β μ (e i) j
  have inj : Function.Injective A.mulVec := by
    intro x y he
    apply confluentVandermonde_injective (μ := μ) hinj hne
    ext1 j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun he i
  have det : A.det ≠ 0 :=
    (A.isUnit_iff_isUnit_det.mp (mulVec_injective_iff_isUnit.mp inj)).ne_zero
  let c : I → ℂ := fun j => toFn (μ j.1) (Q j.1) j.2
  let w : I → ℂ := fun i => v (e i).val
  have poly (i) : ofFn (μ i) (fun j => c ⟨i,j⟩) = Q i :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _)
  have solves : A *ᵥ c = w := by
    funext i
    change (confluentVandermonde β μ *ᵥ c) (e i) = (v (e i).val : ℂ)
    rw [confluentVandermonde_mulVec, form]
    simp_rw [poly]
  have ma (i j : I) : A i j ∈ S := by
    exact mul_mem (pow_mem (S.natCast_mem _) _)
      (pow_mem (Algebra.subset_adjoin (Set.mem_range_self j.1)) _)
  have mv (i : I) : w i ∈ S := S.intCast_mem _
  have one : (1 : ℝ) ≤ m := by exact_mod_cast pos.trans large
  have ha (φ : ℂ →+* ℂ) (i j : I) : ‖φ (A i j)‖ ≤ (m : ℝ) ^ N * m ^ N := by
    have li : (e i).val < N := (e i).isLt.trans_le ord
    have lj : j.2.val < N := j.2.isLt.trans_le (le _)
    change ‖φ (((e i).val : ℂ) ^ j.2.val * β j.1 ^ (e i).val)‖ ≤ _
    rw [map_mul, map_pow, map_natCast, map_pow, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (li.le.trans large)) _).trans (pow_le_pow_right₀ one lj.le))
      ((pow_le_pow_left₀ (norm_nonneg _) (conj φ _) _).trans (pow_le_pow_right₀ one li.le)) (by positivity) (by positivity)
  have hv (φ : ℂ →+* ℂ) (i : I) : ‖φ (w i)‖ ≤ (m : ℝ) := by
    simp only [w, map_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast start (e i).val ((e i).isLt.trans_le ord)
  refine ⟨_, det, fun i => ?_⟩
  rw [← poly i]
  exact ofFnBounds (pos.trans large) (le i) (by positivity)
    (fun j => cramerBounds (pos.trans large) pos (card.trans_le ord) solves ma mv ha hv ⟨i,j⟩)
end SkolemIntegral

theorem OMA.solution : OMA.R_wp_skolem_problem_R2_H1_R1.H2 := by
  intro independent E u N H r m s β Q L sol hn hc hi hk hr inj nz qnz form nd late zero i
  have hu : IsBoundedSolution E H u := ⟨sol, hn, hc, hi⟩
  have fq : IsClassForm u L r β Q := ⟨inj, nz, qnz, form⟩
  have ord := (sum_natDegree_add_one_le sol hn fq).trans hk
  have cs : s ≤ N := calc
    s = ∑ _ : Fin s, 1 := by simp
    _ ≤ _ := (Finset.sum_le_sum (fun j _ => Nat.le_add_left 1 (Q j).natDegree)).trans ord
  have pos : 1 ≤ N := i.val.zero_le.trans_lt i.isLt |>.trans_le cs
  have t : Growth.tower 4 (N + 119) ≤ m :=
    le_of_mul_le_of_one_le_left late (Nat.one_le_pow _ _ H.succ_pos)
  have nm : N ≤ m := (Growth.tower_mono (Nat.zero_le 4) (Nat.le_add_right N 119)).trans t
  have bound : (H + 1) ^ (2 * N * L) ≤ m := le_of_mul_le_of_one_le_right late Nat.one_le_two_pow
  have rootData (j) : (IsIntegral ℤ (β j) ∧ finrank ℚ ℚ⟮β j⟯ ≤ N) ∧
      ∀ φ : ℂ →+* ℂ, ‖φ (β j)‖ ≤ m := by
    obtain ⟨z, mem, h, _⟩ := exists_charRoot_pow_eq_natDegree_lt_count sol hn fq j
    rw [← h]
    refine ⟨⟨(isIntegral_of_mem_charRoots mem).pow _, (rootDegree mem _).trans hk⟩, fun φ => ?_⟩
    rw [map_pow, norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (rootNorm hc mem φ) L).trans
    have le : L ≤ 2 * N * L := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (Nat.pow_le_pow_right H.succ_pos le).trans bound
  have start (j) (lt : j < N) : (u (L * j + r)).natAbs ≤ m :=
    (natAbs_apply_le hu (show L * j + r < 2 * N * L by nlinarith)).trans bound
  obtain ⟨D, hD, hb⟩ := clearDenominators (v := fun j => u (L * j + r)) (Q := Q)
    pos nm inj nz ord start (fun φ j => (rootData j).2 φ) form
  let a (j) := D * (Q j).eval (m : ℂ)
  have eq : ∑ j, a j * β j ^ m = 0 := by
    simp only [a, mul_assoc, ← Finset.mul_sum, ← form m, zero, Int.cast_zero, mul_zero]
  have vanish := independent N m s β a cs t nz nd (fun j => (rootData j).1)
    (fun j => (hb j).1) (fun φ j => ⟨(rootData j).2 φ, (hb j).2 φ⟩) eq
  exact (mul_eq_zero.mp (vanish i)).resolve_left hD
