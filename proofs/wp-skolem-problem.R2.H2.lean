import OMAReductions.R_wp_skolem_problem_R2
import Mathlib

/-!
将首次零点的显式上界和有界搜索分开。递推和幂和部分移植自 Alpöge 等人证明的
Luke Sernau 改写版，重新选取有限搜索的界并适配 Lean 4.33。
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
structure GrowthScale where
  dim : ℕ → ℕ
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)
namespace GrowthScale
instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩
variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}
theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)
theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)
theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)
theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)
theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)
theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone
theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)
theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst
theorem factorial_le (ha : a ≤ σ.dim s) : a.factorial ≤ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_size_succ_of_le_dim (le_size_of_le_dim ha le_rfl) ha)
section Real
variable {x y : ℝ}
end Real
end GrowthScale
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
theorem two_pow_mul_tower_le (k n x : ℕ) : 2 ^ n * tower (k + 1) x ≤ tower (k + 1) (x + n) := by
  rw [tower, tower, ← pow_add, add_comm x]
  exact Nat.pow_le_pow_right two_pos ((tower_strictMono k).add_le_nat n x)
end Growth
namespace GrowthScale
open Growth
def fixedTower (h : ℕ) : GrowthScale where
  dim := tower (h + 2)
  size := tower (h + 3)
  two_le_dim _ := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  dim_le_size _ := tower_mono (by omega) le_rfl
  two_mul_dim_le := two_pow_mul_tower_le (h + 1) 1
  size_pow_dim_le s :=
    calc tower (h + 3) s ^ tower (h + 2) s = 2 ^ 2 ^ (2 ^ 1 * tower (h + 1) s) := by
          simp only [tower, pow_one, two_mul, pow_add, pow_mul]
      _ ≤ 2 ^ 2 ^ tower (h + 1) (s + 1) := by grw [two_pow_mul_tower_le] <;> norm_num
variable {σ : GrowthScale} {m n s a : ℕ}
end GrowthScale
namespace Size
end Size
end
section
open Module Function Real IsDedekindDomain IntermediateField Height
namespace NumberField
instance {K : Type*} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional ℚ F] :
    NumberField F where
end NumberField
end
section
open Module Real
theorem Nat.le_totient_two_mul_sq (n : ℕ) : n ≤ (2 * n).totient ^ 2 := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    rw [mul_left_comm]
    by_cases dvd : p ∣ 2 * n
    · rw [totient_mul_of_prime_of_dvd hp dvd, mul_pow]
      exact Nat.mul_le_mul (Nat.le_self_pow two_ne_zero p) ih
    · have three_le : 3 ≤ p := hp.two_le.lt_of_ne fun two ↦ dvd (by simp [← two])
      have prime_le : p ≤ (p - 1) ^ 2 := by nlinarith [Nat.sub_add_cancel hp.one_le]
      rw [totient_mul_of_prime_of_not_dvd hp dvd, mul_pow]
      exact Nat.mul_le_mul prime_le ih
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem orderOf_le_two_mul_finrank_sq (ζ : K) : orderOf ζ ≤ 2 * finrank ℚ K ^ 2 := by
  obtain zero | pos := (orderOf ζ).eq_zero_or_pos
  · simp [zero]
  obtain ⟨m, even⟩ : 2 ∣ (orderOf ζ).lcm 2 := Nat.dvd_lcm_right ..
  have totient_le : ((orderOf ζ).lcm 2).totient ≤ finrank ℚ K :=
    (IsPrimitiveRoot.orderOf ζ).lcm_totient_le_finrank (.neg_one 0 two_ne_zero.symm)
      (Polynomial.cyclotomic.irreducible_rat (by positivity))
  calc orderOf ζ ≤ 2 * m := even ▸ Nat.le_lcm_left _ two_pos
    _ ≤ 2 * (2 * m).totient ^ 2 := by grw [← m.le_totient_two_mul_sq]
    _ ≤ 2 * finrank ℚ K ^ 2 := by grw [← even, totient_le]
end NumberField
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
def IsNondegenerate {s : ℕ} (β : Fin s → ℂ) : Prop :=
  ∀ i j, IsOfFinOrder (β i / β j) → i = j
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
theorem sub_dvd_factorial_mul {v : ℕ → ℤ} {m n : ℕ} (monic : g.Monic)
    (coefficient : ∀ i, IsIntegral ℤ (g.coeff i)) (solves : aeval leftShift g w = 0)
    (v_eq : ∀ n, v n = (n - m) * w n) (le : g.natDegree ≤ n) (ne : n ≠ m) :
    (n - m : ℤ) ∣ g.natDegree.factorial * v n := by
  set d := g.natDegree
  obtain ⟨r, n_eq⟩ := Nat.exists_eq_add_of_le' le
  let c : ℤ := ∏ i ∈ .range d, (m - (r + i) : ℤ)
  have integral : IsIntegral ℤ (c * w n) := by
    rw [n_eq, apply_add_natDegree monic solves, mul_neg, Finset.mul_sum]
    refine .neg (.sum _ fun i hi ↦ ?_)
    obtain ⟨q, hq⟩ : (m - (r + i) : ℤ) ∣ c := Finset.dvd_prod_of_mem _ hi
    convert (coefficient i).mul (isIntegral_intCast (-q * v (r + i))) using 1
    push_cast [hq, v_eq]
    ring
  obtain ⟨z, hz⟩ : ∃ z : ℤ, c * w n = z :=
    integral.exists_int_iff_exists_rat.1 ⟨c * (v n / (n - m)), by simp [v_eq, sub_eq_zero, ne]⟩
  have dvd : (n - m : ℤ) ∣ c * v n :=
    ⟨z, Int.cast_injective (α := ℂ) (by simp [← hz, v_eq, mul_left_comm])⟩
  have congruent : c ≡ ∏ i ∈ .range d, (d - i : ℤ) [ZMOD n - m] :=
    .prod fun i _ ↦ Int.modEq_iff_dvd.2 (dvd_of_eq (by omega))
  rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    at congruent
  exact (congruent.mul_right _).dvd_iff.1 dvd
theorem powerSum_eq_zero_of_large_common_root {k m B n : ℕ} {v : ℕ → ℤ}
    (order_le : ∑ j, ((Q j).natDegree + 1) ≤ k) (integral : ∀ j, IsIntegral ℤ (β j))
    (eq_sum : ∀ n, v n = expPolySum β Q n) (root : ∀ j, (Q j).IsRoot m)
    (bound : ∀ n < 2 * k, (v n).natAbs ≤ B) (large : k.factorial * B + 2 * k ≤ m)
    (hn : k ≤ n) : v n = 0 := by
  let P (j) := Q j /ₘ (X - C (m : ℂ))
  have hP (j) : (X - C (m : ℂ)) * P j = Q j := mul_divByMonic_eq_iff_isRoot.2 (root j)
  let w := expPolySum β P
  have v_eq (n : ℕ) : v n = (n - m) * w n := by
    simp [w, eq_sum, expPolySum, ← hP, Finset.mul_sum, mul_assoc]
  let g := ∏ j, (X - C (β j)) ^ ((Q j).natDegree + 1)
  have monic : g.Monic := monic_prod_X_sub_C_pow
  have degree_le : g.natDegree ≤ k := natDegree_prod_X_sub_C_pow.trans_le order_le
  have solves : aeval leftShift g w = 0 :=
    aeval_shift_expPolySum_eq_zero fun j ↦ by
      grw [degree_divByMonic_le, degree_le_natDegree]
      exact mod_cast lt_add_one _
  have coefficient : ∀ i, IsIntegral ℤ (g.coeff i) :=
    isIntegral_coeff_of_factors g (by simp [monic.leadingCoeff, isIntegral_one])
      (IsAlgClosed.splits g)
      (by simp +contextual [g, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, integral])
  have initial (n) (le : k ≤ n) (lt : n < g.natDegree + k) : w n = 0 := by
    have ne : n ≠ m := by omega
    have small : (g.natDegree.factorial * v n).natAbs ≤ k.factorial * B := by
      grw [Int.natAbs_mul, Int.natAbs_natCast, degree_le, bound n (by omega)]
    have zero : g.natDegree.factorial * v n = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (sub_dvd_factorial_mul monic coefficient solves v_eq (by omega) ne) (by omega)
    simpa [Nat.factorial_ne_zero, v_eq, sub_eq_zero, ne] using congr(($zero : ℂ))
  have zero : w n = 0 := eq_zero_of_consecutive monic solves initial hn
  simpa [zero] using v_eq n
end Recurrence
end
section
open NumberField Module Polynomial Size
open GrowthScale (fixedTower)
namespace Recurrence
variable {H L r s t : ℕ} {E : LinearRecurrence ℤ} {u : ℕ → ℤ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {τ : GrowthScale}
theorem factorial_two_mul_pow_four_le (k : ℕ) : (2 * k ^ 4).factorial ≤ fixedTower 0 (k + 4) := by
  have lt : k < 2 ^ k := k.lt_two_pow_self
  have le_dim : 2 * k ^ 4 ≤ 2 ^ 2 ^ (k + 3) :=
    calc 2 * k ^ 4 ≤ 2 * (2 ^ k) ^ 4 := by gcongr
      _ = 2 ^ (4 * k + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by grind)
  exact (fixedTower 0).factorial_le le_dim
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
open IntermediateField in
theorem div_pow_eq_one (hα' : α' ∈ charRoots E) (finite : IsOfFinOrder (α / α'))
    (dvd : (2 * E.order ^ 4).factorial ∣ L) : (α / α') ^ L = 1 := by
  refine orderOf_dvd_iff_pow_eq_one.1 ((Nat.dvd_factorial finite.orderOf_pos ?_).trans dvd)
  have integral {z} (hz : z ∈ charRoots E) : IsIntegral ℚ z :=
    (isIntegral_of_mem_charRoots hz).tower_top
  have finrank_le {z} (hz : z ∈ charRoots E) : finrank ℚ ℚ⟮z⟯ ≤ E.order := by
    rw [adjoin.finrank (integral hz), ← natDegree_charPoly E,
      ← E.charPoly_monic.natDegree_map (algebraMap ℤ ℚ)]
    exact natDegree_le_natDegree (minpoly.min ℚ z (E.charPoly_monic.map _)
      ((aeval_map_algebraMap ..).trans (mem_aroots.1 hz).2))
  have := adjoin.finiteDimensional (integral hα)
  have := adjoin.finiteDimensional (integral hα')
  let K := ℚ⟮α⟯ ⊔ ℚ⟮α'⟯
  let ζ : K := ⟨α / α', div_mem (adjoin_simple_le_iff.1 le_sup_left)
      (adjoin_simple_le_iff.1 le_sup_right)⟩
  calc orderOf (α / α') = orderOf ζ := orderOf_submonoid (H := K.toSubmonoid) ζ
    _ ≤ 2 * (E.order * E.order) ^ 2 := by
        grw [orderOf_le_two_mul_finrank_sq, finrank_sup_le, finrank_le hα, finrank_le hα']
    _ = 2 * E.order ^ 4 := by ring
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
variable (L r) in
theorem exists_isClassForm :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u L r β Q := by
  obtain ⟨_, α, P, degree_lt, eq_sum⟩ := exists_eq_expPolySum_charRoots L r hu coeff_ne
  let D : ℂ →₀ ℂ[X] := ∑ i, .single ((α ^ L) i) (P i)
  obtain ⟨s, β, support_eq⟩ := D.support.exists_eq_map_univ
  have mem (j) : β j ∈ D.support := by simp [support_eq]
  have ne_zero (i) : α i ≠ 0 :=
    ne_of_mem_of_not_mem (Multiset.count_pos.1 (degree_lt i).pos) (zero_notMem_charRoots coeff_ne)
  have zero_notMem : 0 ∉ D.support := by simp [D, ne_zero]
  have collected (m) : u (L * m + r) = expPolySum β (D <| β ·) m :=
    calc _ = D.sum fun b R => R.eval (m : ℂ) * b ^ m := by
          simp [D, eq_sum, expPolySum, ← Finsupp.sum_finsetSum_index, add_mul]
      _ = _ := by rw [Finsupp.sum, support_eq, Finset.sum_map, expPolySum]
  exact ⟨s, β, _, β.injective, fun j => ne_of_mem_of_not_mem (mem j) zero_notMem,
    fun j => Finsupp.mem_support_iff.1 (mem j), collected⟩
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
theorem isNondegenerate_of_factorial_dvd (pos : 0 < L) (dvd : (2 * E.order ^ 4).factorial ∣ L) :
    IsNondegenerate β := by
  choose α mem pow_eq _ using exists_charRoot_pow_eq_natDegree_lt_count hu coeff_ne form
  refine fun i j finite => form.1 (eq_of_div_eq_one ?_)
  rw [← pow_eq, ← pow_eq, ← div_pow] at finite ⊢
  exact div_pow_eq_one (mem i) (mem j) (finite.of_pow pos.ne') dvd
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

open Recurrence Polynomial

namespace OMA.R_wp_skolem_problem_R2

def modulus (k : ℕ) := (2 * k ^ 4).factorial

def blockBound (k H : ℕ) := (H + 1) ^ (2 * k * modulus k)

def threshold (k H : ℕ) :=
  Growth.tower 4 (k + 119) * blockBound k H + k.factorial * blockBound k H + (2 * k + 1)

def bound (k H : ℕ) := modulus k * threshold k H + k

def height (p : List ℤ × List ℤ) := ((p.1 ++ p.2).map Int.natAbs).sum

theorem boundedRegular (roots : H1) (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (N H : ℕ)
    (sol : IsBoundedSolution E H u) (le : E.order ≤ N) (zero : ∃ n, u n = 0) :
    ∃ n ≤ modulus N * threshold N H, u n = 0 := by
  obtain ⟨j, hj⟩ := zero
  let L := modulus N
  have pos : 0 < L := Nat.factorial_pos _
  by_cases early : j ≤ L * threshold N H
  · exact ⟨j, early, hj⟩
  let r := j % L
  let m := j / L
  have hr : r < L := Nat.mod_lt j pos
  have late : threshold N H ≤ m := (Nat.le_div_iff_mul_le pos).2 (by
    rw [mul_comm]
    exact (lt_of_not_ge early).le)
  have zero' : u (L * m + r) = 0 := (congrArg u (Nat.div_add_mod j L)).trans hj
  have dvd : (2 * E.order ^ 4).factorial ∣ L :=
    Nat.factorial_dvd_factorial (by gcongr)
  obtain ⟨s, β, Q, form⟩ := exists_isClassForm L r sol.isSolution sol.coeff_ne_zero
  have nd := isNondegenerate_of_factorial_dvd sol.isSolution sol.coeff_ne_zero form pos dvd
  have common := roots E u N H r m s β Q sol.isSolution sol.coeff_ne_zero sol.coeffs_le
    sol.initial_le le hr form.1 form.2.1 form.2.2.1 form.2.2.2 nd (show Growth.tower 4 (N+119) * blockBound N H ≤ m by unfold threshold at late; omega) zero'
  have integral (i) : IsIntegral ℤ (β i) := by
    obtain ⟨α, mem, eq, -⟩ :=
      exists_charRoot_pow_eq_natDegree_lt_count sol.isSolution sol.coeff_ne_zero form i
    exact eq ▸ (isIntegral_of_mem_charRoots mem).pow L
  have initial (n : ℕ) (hn : n < 2 * E.order) : (u (L * n + r)).natAbs ≤ blockBound N H := by
    apply natAbs_apply_le sol
    change L * n + r < 2 * N * L
    nlinarith
  have large : E.order.factorial * blockBound N H + 2 * E.order ≤ m := by
    have h := Nat.mul_le_mul_right (blockBound N H) (Nat.factorial_le le)
    unfold threshold at late
    omega
  have index : L * E.order + r ≤ L * threshold N H := by
    have h : E.order + 1 ≤ threshold N H := by unfold threshold; omega
    exact (show L * E.order + r ≤ L * (E.order + 1) by rw [mul_add, mul_one]; omega).trans
      (Nat.mul_le_mul_left _ h)
  exact ⟨_, index, powerSum_eq_zero_of_large_common_root (v := fun n => u (L * n + r))
    (sum_natDegree_add_one_le sol.isSolution sol.coeff_ne_zero form) integral
    form.2.2.2 common initial large le_rfl⟩

theorem cutoffAll (roots : H1) (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (N H : ℕ)
    (le : E.order ≤ N) (sol : E.IsSolution u) (coeff : ∀ i, |E.coeffs i| ≤ H)
    (init : ∀ i < E.order, |u i| ≤ H) (zero : ∃ n, u n = 0) :
    ∃ n ≤ modulus N * threshold N H + E.order, u n = 0 := by
  obtain ⟨k, a⟩ := E
  induction k generalizing u with
  | zero => exact ⟨0, Nat.zero_le _, by simpa using sol 0⟩
  | succ k ih =>
    by_cases h : a 0 = 0
    · by_cases first : u 0 = 0
      · exact ⟨0, Nat.zero_le _, first⟩
      obtain ⟨n, hn⟩ := zero
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun h => first (h ▸ hn))
      have shifted : (LinearRecurrence.mk k fun i => a i.succ).IsSolution fun m => u (m + 1) :=
        fun m => by simpa [Fin.sum_univ_succ, h, add_assoc] using sol m
      obtain ⟨j, hj, eq⟩ := ih (fun m => u (m+1)) ⟨n, hn⟩ _ (k.le_succ.trans le) shifted (fun i => coeff i.succ)
        (fun i hi => init _ (Nat.succ_lt_succ hi))
      exact ⟨j + 1, Nat.succ_le_succ hj, eq⟩
    · have ne : (LinearRecurrence.mk (k+1) a).charPoly.coeff 0 ≠ 0 := by
        simpa [charPoly_eq, Fin.sum_univ_succ, coeff_zero_eq_eval_zero, eval_finsetSum]
      obtain ⟨n, hn, eq⟩ := boundedRegular roots _ _ N H ⟨sol, ne, coeff, init⟩ le zero
      exact ⟨n, hn.trans (Nat.le_add_right _ _), eq⟩


end OMA.R_wp_skolem_problem_R2
open OMA.R_wp_skolem_problem_R2

theorem OMA.solution : OMA.R_wp_skolem_problem_R2.H2 := by
  intro cutoff p
  have est {z : ℤ} (mem : z ∈ p.1 ++ p.2) : |z| ≤ (height p : ℤ) := by
    rw [Int.abs_eq_natAbs, Nat.cast_le]
    exact List.le_sum_of_mem (List.mem_map_of_mem mem)
  apply cutoffAll cutoff (recurrenceOf p.1) (seqOf p) p.1.length (height p) le_rfl
    ((recurrenceOf p.1).is_sol_mkSol _)
  · intro i
    exact est (List.mem_append_left _ (List.get_mem p.1 i))
  · intro i hi
    have eq : seqOf p i = p.2.getD i 0 :=
      (recurrenceOf p.1).mkSol_eq_init _ ⟨i, hi⟩
    rw [eq]
    by_cases h : i < p.2.length
    · rw [List.getD_eq_getElem _ _ h]
      exact est (List.mem_append_right _ (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp

